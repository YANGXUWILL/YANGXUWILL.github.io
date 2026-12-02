(function () {
  'use strict';

  var $ = function (s, r) { return (r || document).querySelector(s); };
  var esc = function (s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  };
  /* 简介等文本：转义后仅放行 <em>/<i>/<strong> 三种行内标记 */
  var richText = function (s) {
    return esc(s)
      .replace(/&lt;(\/?)(em|i|strong)&gt;/g, '<$1$2>')
      .replace(/\n/g, '<br>');
  };
  var hl = function (text, q) {
    var t = esc(text);
    if (!q) return t;
    var parts = q.split(/\s+/).filter(Boolean).map(function (p) {
      return p.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    });
    if (!parts.length) return t;
    try {
      return t.replace(new RegExp('(' + parts.join('|') + ')', 'gi'), '<mark>$1</mark>');
    } catch (e) { return t; }
  };

  /* ---------------- 极简 Markdown ---------------- */
  function safeUrl(u) {
    u = String(u || '').trim();
    if (/^(https?:|mailto:)/i.test(u)) return u;
    if (u.charAt(0) === '/' && u.charAt(1) !== '/') return u;   // 站内绝对路径
    if (/^(uploads|media|data)\//i.test(u)) return u;            // 站内相对路径（本地化的 PDF/图片）
    return '';
  }
  function mdInline(t) {
    // t 已经是转义后的文本
    t = t.replace(/`([^`]+)`/g, function (m, c) { return '<code>' + c + '</code>'; });
    t = t.replace(/!\[([^\]]*)\]\(([^)\s]+)(?:\s+&quot;[^)]*&quot;)?\)/g, function (m, alt, url) {
      var u = safeUrl(url);
      if (!u) return esc(alt);
      return '<img src="' + u + '" alt="' + alt + '" loading="lazy">';
    });
    t = t.replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, function (m, txt, url) {
      var u = safeUrl(url);
      if (!u) return txt;
      var ext = !/^#/.test(u) && /^https?:/i.test(u);
      return '<a href="' + u + '"' + (ext ? ' target="_blank" rel="noopener"' : '') + '>' + txt + '</a>';
    });
    t = t.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    t = t.replace(/(^|[^*])\*([^*\n]+)\*/g, '$1<em>$2</em>');
    t = t.replace(/~~([^~]+)~~/g, '<s>$1</s>');
    return t;
  }
  function md(src) {
    var lines = String(src || '').replace(/\r\n?/g, '\n').split('\n');
    var out = [], buf = [], inCode = false, codeLang = '';

    function flush() {
      if (!buf.length) return;
      var para = buf.join('\n');
      out.push('<p>' + mdInline(para).replace(/\n/g, '<br>') + '</p>');
      buf = [];
    }
    function flushList(type, items) {
      if (!items.length) return;
      var tag = type === 'ol' ? 'ol' : 'ul';
      out.push('<' + tag + '>' + items.map(function (x) { return '<li>' + mdInline(x) + '</li>'; }).join('') + '</' + tag + '>');
    }

    var listType = null, listItems = [];
    function endList() { flushList(listType, listItems); listType = null; listItems = []; }

    for (var i = 0; i < lines.length; i++) {
      var ln = lines[i];
      if (/^\s*```/.test(ln)) {
        if (inCode) { out.push('<pre><code>' + esc(buf.join('\n')) + '</code></pre>'); buf = []; inCode = false; }
        else { flush(); endList(); inCode = true; }
        continue;
      }
      if (inCode) { buf.push(ln); continue; }
      if (!ln.trim()) { flush(); endList(); continue; }
      var h = ln.match(/^(#{1,6})\s+(.*)$/);
      if (h) {
        flush(); endList();
        var lv = Math.min(h[1].length, 6);
        out.push('<h' + lv + '>' + mdInline(esc(h[2])) + '</h' + lv + '>');
        continue;
      }
      if (/^\s*([-*_])\s*\1\s*\1[\s\1]*$/.test(ln)) { flush(); endList(); out.push('<hr>'); continue; }
      var q = ln.match(/^&gt;|^\s*&gt;\s?/);
      if (/^\s*>\s?/.test(ln)) {
        flush(); endList();
        out.push('<blockquote>' + mdInline(esc(ln.replace(/^\s*>\s?/, ''))) + '</blockquote>');
        continue;
      }
      void q;
      var li = ln.match(/^\s*[-*+]\s+(.*)$/);
      if (li) { flush(); if (listType !== 'ul') { endList(); listType = 'ul'; } listItems.push(esc(li[1])); continue; }
      var oi = ln.match(/^\s*\d+[.、)]\s+(.*)$/);
      if (oi) { flush(); if (listType !== 'ol') { endList(); listType = 'ol'; } listItems.push(esc(oi[1])); continue; }
      endList();
      buf.push(esc(ln));
    }
    if (inCode) out.push('<pre><code>' + esc(buf.join('\n')) + '</code></pre>');
    else flush();
    endList();
    return out.join('\n');
  }

  var DB = null;
  var PHOTOS = null;        // data/photos.json：相册清单（可能与 db 分开维护）
  var pendingRoute = false;

  // 栏目页浏览状态缓存：{ 页面sid: { scroll:Number, open:[子栏目id...] } }
  // 从"正文"条目返回时，用于还原折叠状态与滚动位置
  var SEC_STATE = {};
  // 上一个页面（用于判断从哪个页面点进条目）
  var lastRoute = null;
  // 由上一次 render 得到的待还原滚动位置（渲染后由 restoreScroll 执行）
  var pendingScroll = null;
  // 二级菜单点入分组页时，待定位的子栏目 id（渲染后滚到该分组顶部）
  var pendingKid = null;

  // 当前页面被点击的条目所属栏目 sid → 其所在页面的 sid（分组页用父级）
  // 例：科研分组页里点开 talks 的正文 → 页面是 research
  function pageSidOf(sid) {
    var s = DB && DB.sections.filter(function (x) { return x.id === sid; })[0];
    if (!s) return sid;
    return s.parent ? s.parent : sid;
  }

  function saveSecState(pageSid) {
    if (!pageSid) return;
    var open = [];
    var ds = document.querySelectorAll('#view details.grp');
    for (var i = 0; i < ds.length; i++) {
      if (ds[i].open) {
        var k = ds[i].getAttribute('data-kid');
        if (k) open.push(k);
      }
    }
    SEC_STATE[pageSid] = { scroll: window.scrollY, open: open };
  }

  /* ---------------- load ---------------- */
  function load() {
    // 相册数据与主数据并行拉取；相册缺失（404/异常）时全站其余功能照常
    var photos = fetch('data/photos.json')
      .then(function (r) { return r.ok ? r.json() : null; })
      .catch(function () { return null; });

    return Promise.all([
      fetch('data/db.json').then(function (r) { return r.json(); }),
      photos
    ]).then(function (res) {
      DB = res[0];
      // 规范化：保证每个栏目都有 items 数组（分组栏目可能没有 items 字段，
      // 缺失会让搜索页的 forEach 抛错、整页渲染中断）
      DB.sections.forEach(function (s) { if (!s.items) s.items = []; });
      PHOTOS = res[1];
      renderChrome();
      route();                                  // 若之前因数据未到被跳过，这里会补上
      restoreScroll();
    }).catch(function () {
      $('#view').innerHTML = '<div class="empty">数据加载失败，请刷新页面重试。</div>';
    });
  }

  /* ---------------- chrome ---------------- */
  function renderChrome() {
    var p = DB.profile;
    document.title = p.tabTitle || (p.name + ' 学术主页');
    $('#siteName').innerHTML = esc(p.name) + (p.nameEn ? '<span class="name-en">' + esc(p.nameEn) + '</span>' : '');

    // 顶栏单行：姓名 + 平铺导航（无悬停下拉，子栏目在栏目页顶部用锚点 pills 呈现）
    var nav = $('#nav');
    var top = DB.sections.filter(function (s) { return !s.parent; });
    var items = [{ id: 'home', name: '首页' }].concat(top.map(function (s) {
      return { id: s.id, name: s.name };
    }));
    nav.innerHTML = items.map(function (it) {
      var href = '#/' + (it.id === 'home' ? '' : 's/' + encodeURIComponent(it.id));
      return '<a href="' + href + '" data-nav="' + esc(it.id) + '">' + esc(it.name) + '</a>';
    }).join('');

    // Ctrl/Cmd + K 聚焦搜索（桌面端提示）
    if (window.innerWidth > 720) {
      var kb = $('#searchKbd');
      if (kb) kb.hidden = false;
    }

    $('#footNote').textContent = '© ' + new Date().getFullYear() + ' ' + p.name;
  }

  function markNav(id) {
    var raw = location.hash.replace(/^#/, '');
    var m = raw.match(/^\/s\/([^/?]+)/);
    var cur = m ? decodeURIComponent(m[1]) : '';
    var tm = raw.match(/[?&]to=([^&]*)/);            // 分组页里被定位的子栏目也高亮
    var to = tm ? decodeURIComponent(tm[1]) : '';
    var active = to || cur;
    var links = document.querySelectorAll('#nav a');
    for (var i = 0; i < links.length; i++) {
      var d = links[i].getAttribute('data-nav');
      var on = d === id || (active && d === active);  // 顶级栏目高亮（子栏目页高亮其父栏目）+ 当前子栏目
      links[i].classList.toggle('active', on);
    }
  }

  // 子栏目页 / 子栏目条目页归属到父导航（如 论文 → 科研）
  function navOf(sid) {
    var s = DB.sections.filter(function (x) { return x.id === sid; })[0];
    return (s && s.parent) ? s.parent : sid;
  }

  function secName(sid) {
    var s = DB.sections.filter(function (x) { return x.id === sid; })[0];
    return s ? s.name : '';
  }

  /* ---------------- item helpers ---------------- */
  function entryHtml(it, idx, q, sid) {
    var label = hl(it.title, q) || '<em style="color:var(--muted)">（无标题）</em>';
    var inner = null, tag = '';
    var lt = it.linkType || 'none';
    if (lt === 'text') {
      inner = '<a href="#/t/' + encodeURIComponent(sid) + '/' + encodeURIComponent(it.id) + '">' + label + '</a>';
      tag = '<span class="tag text">正文</span>';
    } else if ((lt === 'pdf' || lt === 'url') && it.url) {
      inner = '<a href="' + esc(it.url) + '" target="_blank" rel="noopener">' + label + '</a>';
      tag = lt === 'pdf' ? '<span class="tag pdf">PDF</span>' : '<span class="tag link">链接</span>';
    }
    return '<li class="entry">' +
      '<span class="entry-no">' + (idx + 1) + '.</span>' +
      '<span class="entry-b">' +
        '<span class="entry-t">' + (inner || label) + tag + '</span>' +
        (it.note ? '<span class="entry-n">' + hl(it.note, q) + '</span>' : '') +
      '</span>' +
      '<span class="entry-y">' + (it.year ? esc(it.year) : '') + '</span>' +
    '</li>';
  }

  /* ---------------- views ---------------- */
  function viewHome() {
    var p = DB.profile;

    // 个人名片：姓名大字 + 头衔（顶栏瘦身后移到这里）
    var headline = (p.headline && String(p.headline).trim())
      ? String(p.headline).trim()
      : [p.affiliation, p.title, p.center].filter(function (x) { return x && String(x).trim(); }).join(' · ');
    var card = '<section class="blk profile-card">' +
      '<h1 class="home-name">' + esc(p.name) +
        (p.nameEn ? '<span class="home-name-en">' + esc(p.nameEn) + '</span>' : '') + '</h1>' +
      (headline ? '<p class="home-headline">' + esc(headline) + '</p>' : '') +
    '</section>';

    var h = '';

    if (p.bio) {
      h += '<section class="blk"><h2 class="blk-h">个人简介</h2>' +
        '<p class="bio">' + richText(p.bio) + '</p></section>';
    }

    var f = (p.researchfields || []).filter(function (x) { return x && String(x).trim(); });
    if (f.length) {
      h += '<section class="blk"><h2 class="blk-h">研究方向</h2><ul class="chips">' +
        f.map(function (x) { return '<li class="chip">' + esc(x) + '</li>'; }).join('') +
        '</ul></section>';
    }

    // 教授课程（格式同研究方向）
    var cs = (p.courses || []).filter(function (x) { return x && String(x).trim(); });
    if (cs.length) {
      h += '<section class="blk"><h2 class="blk-h">教授课程</h2><ul class="chips">' +
        cs.map(function (x) { return '<li class="chip">' + esc(x) + '</li>'; }).join('') +
        '</ul></section>';
    }

    // 两个二维码并排放进同一行，缩短左栏纵向长度
    var qrCell = function (img, cap) {
      return '<span class="qr-item"><img class="qr" src="' + esc(img) + '" alt="' + esc(cap) +
        '" loading="lazy"><span class="qr-cap">' + esc(cap) + '</span></span>';
    };
    var rows = [
      ['办公地点', p.office],
      ['电子邮件', p.email ? '<a href="mailto:' + esc(p.email) + '">' + esc(p.email) + '</a>' : ''],
      ['社交媒体', qrCell('media/qrcode-modernling.jpg', '微信公众号 摩登语言学（ID：Modern_Linguistics）') +
        qrCell('media/qrcode-xiaohongshu.jpg', '小红书 摩登语言学（ID：HomoloquensLab）')]
    ];
    var ls = (p.links || []).filter(function (l) { return l && l.url && String(l.url).trim(); });
    if (ls.length) {
      rows.push(['在线主页', ls.map(function (l) {
        return '<a href="' + esc(l.url) + '" target="_blank" rel="noopener">' + esc(l.label || l.url) + '</a>';
      }).join('　·　')]);
    }
    rows = rows.filter(function (r) { return r[1] && String(r[1]).trim(); });
    if (rows.length) {
      h += '<section class="blk"><h2 class="blk-h">联系方式</h2><dl class="kv">' +
        rows.map(function (r) {
          return '<div><dt>' + esc(r[0]) + '</dt><dd>' + r[1] + '</dd></div>';
        }).join('') + '</dl></section>';
    }

    // 右栏：三本著作小卡片（封面 + 书名 + 出版信息，链到豆瓣书页）
    var books = [
      { img: 'media/book-chatgpt.jpg', href: 'https://book.douban.com/subject/36791452/',
        t: '《ChatGPT来了：语言科学如何看待ChatGPT》',
        pub: '杨旭 [美]罗仁地 主编 · 上海教育出版社' },
      { img: 'media/book-mind.jpg', href: 'https://book.douban.com/subject/34926002/',
        t: '《思维是平的》',
        pub: '[英]尼克·查特 著 杨旭 译 · 中信出版集团' },
      { img: 'media/book-3.jpg', href: 'https://book.douban.com/subject/37238649/',
        t: '《基于认知图景理论的句式研究》',
        pub: '杨旭 著 · 中国社会科学出版社' }
    ];
    var side = '<aside class="home-side">' + books.map(function (b) {
      return '<a class="book-card" href="' + esc(b.href) + '" target="_blank" rel="noopener">' +
        '<img src="' + esc(b.img) + '" alt="' + esc(b.t) + '" loading="lazy">' +
        '<span class="book-t">' + esc(b.t) + '</span>' +
        '<span class="book-p">' + esc(b.pub) + '</span></a>';
    }).join('') + '</aside>';

    // 首页双栏：左 2/3（名片/简介/研究方向/联系方式），右 1/3（著作卡片）
    return '<div class="home-grid"><div class="home-main">' + card + h + '</div>' + side + '</div>';
  }

  /* ---------------- 摄影（相册：展示框 + 全部照片网格） ---------------- */
  function photoList() {
    return (PHOTOS && PHOTOS.items) || [];
  }

  function viewPhotos() {
    var items = photoList();
    if (!items.length) return '<p class="empty">相册暂无照片。</p>';
    var cells = items.map(function (p, i) {
      return '<button class="gal-cell" type="button" data-i="' + i + '" aria-label="查看第 ' + (i + 1) + ' 张照片">' +
        '<img src="' + esc(p.thumb) + '" alt="杨旭摄影作品" loading="lazy"></button>';
    }).join('');
    return '<div class="gal">' +
      '<div class="gal-stage" id="galStage">' +
        '<a class="gal-brand" href="#/" title="返回主页">杨旭摄影</a>' +
        '<img class="gal-img gal-dim" id="galImg" src="' + esc(items[0].mid || items[0].full) + '" alt="杨旭摄影作品">' +
        '<img class="gal-ph" id="galPh" alt="">' +
        '<button class="gal-arrow gal-prev" id="galPrev" type="button" aria-label="上一张">‹</button>' +
        '<button class="gal-arrow gal-next" id="galNext" type="button" aria-label="下一张">›</button>' +
        '<button class="gal-play" id="galPlay" type="button" aria-label="暂停轮播" title="暂停/播放">⏸</button>' +
        '<button class="gal-full" id="galFull" type="button" aria-label="全屏查看" title="全屏">⛶</button>' +
      '</div>' +
      '<div class="gal-grid" id="galGrid">' + cells + '</div>' +
      '<p class="gal-foot">© ' + new Date().getFullYear() + ' 杨旭</p>' +
    '</div>';
  }

  // 当前相册运行时状态
  var GAL = null;

  function shuffleIdx(n) {
    var a = [], i, j, t;
    for (i = 0; i < n; i++) a.push(i);
    for (i = n - 1; i > 0; i--) {           // Fisher–Yates
      j = Math.floor(Math.random() * (i + 1));
      t = a[i]; a[i] = a[j]; a[j] = t;
    }
    return a;
  }

  function initGallery() {
    var items = photoList();
    var stage = $('#galStage'), img = $('#galImg'), ph = $('#galPh');
    if (!items.length || !stage || !img) return;

    var grid = $('#galGrid');
    var lb = null, lbImg = null;

    // 展示框/灯箱默认用中图（约 200KB）；真正全屏时才换高清大图
    function viewSrc(p) { return p.mid || p.full; }
    function maxSrc(p) { return p.full || p.mid; }
    function thumbSrc(p) { return p.thumb || p.mid || p.full; }

    GAL = {
      items: items,
      order: shuffleIdx(items.length),   // 随机顺序，从头到尾走完一遍才重新洗牌
      pos: 0,
      timer: null,
      playing: true,
      pre: {},               // 预加载缓存：中图（下标 -> Image）
      preFull: {},           // 预加载缓存：高清大图（灯箱/全屏时用）
      curFull: false,        // 当前是否处于高清模式（灯箱/全屏）
      interval: Math.max(3, (PHOTOS && PHOTOS.interval) || 7) * 1000
    };
    var playBtn = $('#galPlay');
    function setPlayBtn() {
      if (!playBtn) return;
      playBtn.textContent = GAL.playing ? '⏸' : '▶';
      playBtn.setAttribute('aria-label', GAL.playing ? '暂停轮播' : '播放轮播');
    }

    function curIdx() { return GAL.order[GAL.pos]; }

    // 点击/自动切换时，目标图的三级策略——
    //   1) 已在缓存 → 立即切换；2) 未到 → 主图淡出、缩略图单独占位；3) 中/大图到达后换回主图
    // 要点：占位图是「顶替」旧图，绝不允许与旧图同时可见（否则会叠影）
    var wantIdx = -1;

    function hidePh() { if (ph) ph.classList.remove('show'); }

    // 用缩略图顶替显示：主图淡出 → 同一时刻画面里只有一张图（垫片出现即骨架退场）
    function showPh(src) {
      if (!ph) return;
      ph.src = src;
      ph.classList.add('show');
      img.classList.add('gal-dim');
      if (stage) stage.classList.remove('gal-loading');
    }

    // 主图就位：新图已可显示，主图淡入、垫片淡出、骨架消失（内容是同一张照片，属于无缝替换）
    function reveal() {
      img.classList.remove('gal-dim');
      hidePh();
      if (stage) stage.classList.remove('gal-loading');
    }

    function swapIn(idx, big) {
      var p = items[idx];
      var src = big ? maxSrc(p) : viewSrc(p);
      if (lbImg) lbImg.src = src;
      if (img.getAttribute('src') === src) { reveal(); return; }
      img.onload = function () {
        // 期间用户又翻页了：这次加载已过期，交给最新一次处理
        if (img.getAttribute('src') === src) reveal();
      };
      img.src = src;
      if (img.complete && img.naturalWidth > 0) reveal();
      else if (stage) stage.classList.add('gal-loading');   // 未就绪：骨架占位，避免黑屏突兀
    }

    function makePre(idx, big) {
      var p = items[idx];
      var im = new Image();
      im.decoding = 'async';
      im.onload = function () {
        // 仍是当前这张、且模式没变时，才真正切换显示
        if (GAL && wantIdx === idx && GAL.curFull === big) swapIn(idx, big);
      };
      im.src = big ? maxSrc(p) : viewSrc(p);
      return im;
    }

    var PRE = 6;
    function preload() {
      var n = GAL.order.length, d, k, i2;
      var big = GAL.curFull;
      var pre = big ? GAL.preFull : GAL.pre;
      for (d = -PRE; d <= PRE; d++) {
        k = ((GAL.pos + d) % n + n) % n;
        i2 = GAL.order[k];
        if (!pre[i2]) pre[i2] = makePre(i2, big);
      }
      var keys = Object.keys(pre);           // 控制缓存规模
      if (keys.length > PRE * 4) {
        if (big) GAL.preFull = {}; else GAL.pre = {};
      }
    }

    // 后台把全部中图预热进浏览器缓存（3 路并行）：首访约半分钟后，翻页基本瞬时
    function warmAll() {
      var qi = GAL.order.slice(), qi2 = 0, live = 0;
      function step() {
        if (!GAL || qi2 >= qi.length || live >= 3) return;
        while (live < 3 && qi2 < qi.length) {
          var p = items[qi[qi2++]];
          var im = new Image();
          im.decoding = 'async';
          live++;
          im.onload = im.onerror = function () { live--; step(); };
          im.src = viewSrc(p);
        }
      }
      setTimeout(step, 2500);   // 等首屏与相邻图先出来
    }

    function highlight() {
      var idx = curIdx();
      var cells = grid ? grid.querySelectorAll('.gal-cell') : [];
      for (var i = 0; i < cells.length; i++) {
        cells[i].classList.toggle('active', Number(cells[i].getAttribute('data-i')) === idx);
      }
    }

    function render() {
      var idx = curIdx(), p = items[idx];
      var big = (lb && lb.classList.contains('open')) || !!document.fullscreenElement;
      GAL.curFull = big;
      wantIdx = idx;
      var pre = big ? GAL.preFull : GAL.pre;
      var c = pre[idx];

      if (c && c.complete && c.naturalWidth > 0) {
        swapIn(idx, big);                    // 已缓存 → 立即换图
      } else {
        if (!c) pre[idx] = makePre(idx, big);
        // 中图未到：用缩略图顶替（主图淡出），中/大图到了由 swapIn 换回
        var t = new Image();
        var useThumb = function () {
          if (!GAL || wantIdx !== idx) return;
          if (pre[idx] && pre[idx].complete && pre[idx].naturalWidth > 0) return;  // 中图已到，无需垫片
          showPh(thumbSrc(p));
          if (lbImg && big) lbImg.src = thumbSrc(p);
        };
        t.onload = useThumb;
        t.src = thumbSrc(p);
        if (t.complete && t.naturalWidth > 0) useThumb();   // 缩略图已在缓存
      }
      highlight();
      preload();
    }

    function next(manual) {
      GAL.pos++;
      if (GAL.pos >= GAL.order.length) {          // 一轮看完 → 重新洗牌
        GAL.order = shuffleIdx(items.length);
        GAL.pos = 0;
      }
      render();
      if (manual) restartTimer();
    }

    function prev() {
      GAL.pos = (GAL.pos - 1 + GAL.order.length) % GAL.order.length;
      render();
      restartTimer();
    }

    function goto(i) {                            // 点网格里的某张
      var p = GAL.order.indexOf(i);
      GAL.pos = p >= 0 ? p : 0;
      render();
      restartTimer();
    }

    function stopTimer() { if (GAL && GAL.timer) { clearInterval(GAL.timer); GAL.timer = null; } }
    function startTimer() {
      stopTimer();
      GAL.timer = setInterval(function () {
        if (!document.hidden && GAL.playing && !(lb && lb.classList.contains('open'))) next(false);
      }, GAL.interval);
    }
    function restartTimer() { startTimer(); }

    /* --- 全屏 --- */
    function toggleFull(el) {
      if (document.fullscreenElement) {
        if (document.exitFullscreen) document.exitFullscreen();
      } else if (el.requestFullscreen) {
        el.requestFullscreen();
      } else if (el.webkitRequestFullscreen) {
        el.webkitRequestFullscreen();
      }
    }

    // 全屏进出统一走 render：全屏用高清大图，退出回中图
    document.addEventListener('fullscreenchange', function () {
      if (!GAL) return;
      render();
    });

    /* --- 灯箱（点网格图片 → 全屏查看器） --- */
    function buildLightbox() {
      var d = document.createElement('div');
      d.className = 'lightbox';
      d.id = 'lightbox';
      d.innerHTML =
        '<button class="lb-close" type="button" aria-label="关闭">×</button>' +
        '<button class="lb-arrow lb-prev" type="button" aria-label="上一张">‹</button>' +
        '<img class="lb-img" id="lbImg" src="" alt="杨旭摄影作品">' +
        '<button class="lb-arrow lb-next" type="button" aria-label="下一张">›</button>' +
        '<button class="lb-full" type="button" aria-label="全屏查看" title="全屏">⛶</button>';
      document.body.appendChild(d);
      lb = d;
      lbImg = d.querySelector('#lbImg');

      d.querySelector('.lb-close').addEventListener('click', closeLightbox);
      d.querySelector('.lb-prev').addEventListener('click', function (e) { e.stopPropagation(); prev(); });
      d.querySelector('.lb-next').addEventListener('click', function (e) { e.stopPropagation(); next(true); });
      d.querySelector('.lb-full').addEventListener('click', function (e) { e.stopPropagation(); toggleFull(d); });
      d.addEventListener('click', function (e) { if (e.target === d) closeLightbox(); });
    }

    function openLightbox(i) {
      if (!lb) buildLightbox();
      if (typeof i === 'number') goto(i);
      lb.classList.add('open');
      document.body.classList.add('lb-open');
      stopTimer();
      render();                   // 高清模式 + 相邻大图预取（大图没到前先垫缩略图）
    }

    function closeLightbox() {
      if (lb) lb.classList.remove('open');
      document.body.classList.remove('lb-open');
      if (document.fullscreenElement && document.exitFullscreen) document.exitFullscreen();
      GAL.preFull = {};           // 释放高清缓存
      render();
      startTimer();
    }

    /* --- 事件 --- */
    $('#galPrev').addEventListener('click', prev);
    $('#galNext').addEventListener('click', function () { next(true); });
    $('#galFull').addEventListener('click', function () { toggleFull(stage); });
    if (playBtn) {
      playBtn.addEventListener('click', function () {
        GAL.playing = !GAL.playing;
        setPlayBtn();
        if (GAL.playing) startTimer(); else stopTimer();
      });
    }

    if (grid) {
      grid.addEventListener('click', function (e) {
        var btn = e.target.closest ? e.target.closest('.gal-cell') : null;
        if (btn) openLightbox(Number(btn.getAttribute('data-i')));
      });
    }

    stage.addEventListener('mouseenter', stopTimer);   // 鼠标停在展示框上时暂停自动换片
    stage.addEventListener('mouseleave', function () { if (GAL.playing) startTimer(); });

    setPlayBtn();

    GAL.onKey = function (e) {
      if (e.key === 'Escape') { closeLightbox(); return; }
      if (e.key === 'ArrowLeft') { prev(); }
      if (e.key === 'ArrowRight') { next(true); }
    };
    document.addEventListener('keydown', GAL.onKey);
    GAL.onVis = function () { if (!document.hidden && GAL && !GAL.timer) startTimer(); };
    document.addEventListener('visibilitychange', GAL.onVis);

    render();
    startTimer();
    warmAll();
  }

  function teardownGallery() {
    if (!GAL) return;
    if (GAL.timer) clearInterval(GAL.timer);
    if (GAL.onKey) document.removeEventListener('keydown', GAL.onKey);
    if (GAL.onVis) document.removeEventListener('visibilitychange', GAL.onVis);
    var lb = document.querySelector('#lightbox');
    if (lb && lb.parentNode) lb.parentNode.removeChild(lb);
    document.body.classList.remove('lb-open');
    GAL = null;
  }

  function viewSection(sid, to) {
    var s = DB.sections.filter(function (x) { return x.id === sid; })[0];
    if (!s) return '<p class="empty">栏目不存在。</p>';
    markNav(navOf(sid));

    // 相册栏目（摄影）：顶部展示框 + 全部照片网格
    if (s.type === 'gallery') return viewPhotos();

    // 分组栏目（如"科研"）：顶部锚点 pills + 子栏目可展开区块，默认全部展开
    if (s.type === 'group') {
      var kids = DB.sections.filter(function (x) { return x.parent === sid; });
      if (!kids.length) return '<p class="empty">暂无内容。</p>';
      var st = SEC_STATE[sid] || null;
      // 从旧版二级菜单链接进来（?to=kid）：全展开，确保上下滚动能看到相邻栏目
      var openKids = to ? kids.map(function (k) { return k.id; })
        : (st ? st.open : kids.map(function (k) { return k.id; }));
      var pills = '<div class="pills" role="tablist" aria-label="子栏目导航">' +
        kids.map(function (k) {
          return '<a class="pill" href="#' + esc(k.id) + '" data-pill="' + esc(k.id) + '" role="button">' +
            esc(k.name) + '<span class="pill-n">' + k.items.length + '</span></a>';
        }).join('') + '</div>';
      var g = pills + '<div class="grps">' + kids.map(function (k) {
        var isOpen = openKids.indexOf(k.id) >= 0;
        return '<details class="grp" id="grp-' + esc(k.id) + '" data-kid="' + esc(k.id) + '"' + (isOpen ? ' open' : '') + '>' +
          '<summary><span class="car">▸</span><span class="grp-name">' + esc(k.name) + '</span>' +
          '<span class="cnt">共 ' + k.items.length + ' 条</span></summary>' +
          '<div class="grp-body">' +
            (k.items.length
              ? '<ul class="entries">' + k.items.map(function (it, i) {
                  return entryHtml(it, i, '', k.id);
                }).join('') + '</ul>'
              : '<p class="empty">暂无内容。</p>') +
          '</div>' +
        '</details>';
      }).join('') + '</div>';
      return g;
    }

    var h = '<p class="page-meta">共 ' + s.items.length + ' 条</p><div class="rule"></div>';
    if (!s.items.length) {
      h += '<p class="empty">暂无内容。</p>';
      return h;
    }
    h += '<ul class="entries">' + s.items.map(function (it, i) {
      return entryHtml(it, i, '', sid);
    }).join('') + '</ul>';
    return h;
  }

  function viewItem(sid, iid) {
    var s = DB.sections.filter(function (x) { return x.id === sid; })[0];
    if (!s) return '<p class="empty">栏目不存在。</p>';
    var it = s.items.filter(function (x) { return x.id === iid; })[0];
    if (!it) return '<p class="empty">条目不存在。</p>';
    markNav(navOf(sid));
    // 返回目标 = 实际来源页面（可能是父级分组页，如从"科研"页点开"报告"里的条目）
    var backSid = (lastRoute && lastRoute.kind === 'section') ? lastRoute.sid : pageSidOf(sid);
    var h = '<p class="page-meta"><a class="back" href="#/s/' + encodeURIComponent(backSid) +
      '">← 返回</a></p>';
    h += '<h1 class="item-title">' + esc(it.title) + '</h1>';
    var sub = [];
    if (it.year) sub.push(esc(it.year));
    if (it.note) sub.push(esc(it.note));
    if (sub.length) h += '<p class="page-meta">' + sub.join('　·　') + '</p>';
    h += '<div class="rule"></div><article class="md">' + md(it.text || '') + '</article>';
    return h;
  }

  function viewSearch(q) {
    q = (q || '').trim();
    if (!q) return '<h1 class="page-title">搜索</h1><p class="empty">请输入关键词。</p>';
    // 多词搜索：按空白拆词，所有词都命中才算（AND）
    var terms = q.split(/\s+/).filter(Boolean).map(function (t) { return t.toLowerCase(); });
    var uniq = {};
    var HITS = {};
    var total = 0;

    function add(gname, title, url, extra, sid, iid, lt) {
      var key = gname + '||' + title;
      if (uniq[key]) return;
      uniq[key] = 1;
      (HITS[gname] = HITS[gname] || []).push({
        title: title, url: url, extra: extra, sid: sid, iid: iid, lt: lt
      });
    }

    DB.sections.forEach(function (s) {
      var remain = terms.filter(function (t) { return s.name.toLowerCase().indexOf(t) < 0; });
      (s.items || []).forEach(function (it) {
        var blob = [it.title, it.note, it.year, it.text].map(function (x) { return String(x == null ? '' : x); }).join(' ').toLowerCase();
        if (remain.length === 0 || terms.every(function (t) { return blob.indexOf(t) >= 0; })) {
          add(s.name, it.title, (it.linkType && it.linkType !== 'none') ? it.url : '',
            it.year ? String(it.year) : '', s.id, it.id, it.linkType);
          total++;
        }
      });
    });

    var p = DB.profile;
    var pblob = [p.name, p.nameEn, String(p.bio || '').replace(/<[^>]+>/g, ''), p.office, p.email, p.affiliation, (p.researchfields || []).join(' '),
      (p.courses || []).join(' '),
      (p.education || []).join(' ')].join(' ').toLowerCase();
    if (terms.every(function (t) { return pblob.indexOf(t) >= 0; })) {
      add('主页信息', p.name + '　' + p.affiliation, '', '个人简介 · 研究方向 · 联系方式');
      total++;
    }

    if (!total) {
      return '<h1 class="page-title">搜索结果</h1>' +
        '<p class="page-meta">关键词：' + esc(q) + '　未找到匹配内容</p>' +
        '<div class="rule"></div><p class="empty">没有找到相关条目，换个关键词试试。</p>';
    }

    var h = '<h1 class="page-title">搜索结果</h1>' +
      '<p class="page-meta">关键词：' + esc(q) + '　共 ' + total + ' 条</p><div class="rule"></div>';

    Object.keys(HITS).forEach(function (g) {
      h += '<section class="result-grp"><h3>' + esc(g) + '</h3><ul class="entries">' +
        HITS[g].map(function (r, i) {
          var yr = /^(?:19|20)\d{2}$/.test(r.extra) ? r.extra : '';
          var extra = yr ? '' : r.extra;
          var it = {
            id: r.iid, title: r.title, note: extra, year: yr || null,
            linkType: r.lt || (r.url ? (/\.pdf(\?|$)/i.test(r.url) ? 'pdf' : 'url') : 'none'),
            url: r.url
          };
          return entryHtml(it, i, q, r.sid);
        }).join('') + '</ul></section>';
    });
    return h;
  }

  /* ---------------- router ---------------- */
  function parseHash(h) {
    if (h.indexOf('/search') === 0) {
      var q = '';
      try { q = decodeURIComponent(h.split('?q=')[1] || ''); } catch (e) { q = h.split('?q=')[1] || ''; }
      return { kind: 'search', q: q };
    }
    if (h.indexOf('/t/') === 0) {
      var tp = h.slice(3).split('/');
      return { kind: 'item', sid: decodeURIComponent(tp[0]), iid: decodeURIComponent(tp[1] || '') };
    }
    if (h.indexOf('/s/') === 0) {
      var rest = h.slice(3);
      var qi = rest.indexOf('?');                       // 形如 /s/research?to=talks
      var sid = decodeURIComponent(qi < 0 ? rest : rest.slice(0, qi));
      var to = '';
      if (qi >= 0) {
        var mm = rest.slice(qi + 1).match(/(?:^|&)to=([^&]*)/);
        if (mm) to = decodeURIComponent(mm[1]);
      }
      return { kind: 'section', sid: sid, to: to };
    }
    return { kind: 'home' };
  }

  function route() {
    if (!DB) { pendingRoute = true; return; }   // 数据未到（深链/慢网）时先跳过，load() 完成后会补一次
    pendingRoute = false;
    var h = location.hash.replace(/^#/, '') || '/';
    var view = $('#view');
    var cur = parseHash(h);

    // 同步顶栏实际高度到 CSS 变量（移动端两行 / 桌面单行，相册展示框按它计算高度）
    var hd = document.querySelector('.site-head');
    if (hd) document.documentElement.style.setProperty('--head-h', hd.offsetHeight + 'px');

    teardownGallery();   // 离开相册页时清掉轮播定时器与灯箱

    // 沉浸式相册（摄影）：隐藏页头页脚、纯黑背景；离开本页自动恢复
    // 用 add/remove 而非 toggle(cls, force)：旧内核会忽略第二个参数，
    // 变成"每路由一次翻转一次"，相册之外也会被误加 immersive。
    if (cur.kind === 'section' && cur.sid === 'photos') {
      document.body.classList.add('immersive');
    } else {
      document.body.classList.remove('immersive');
    }

    // 离开栏目页时，先记住其折叠状态与滚动位置
    if (lastRoute && lastRoute.kind === 'section') saveSecState(lastRoute.sid);

    // 二级菜单点入分组页（?to=kid）：定位到该分组；此时不还原旧滚动位置
    var jumpKid = (cur.kind === 'section' && cur.to) ? cur.to : null;
    // 从"正文"条目返回来源栏目页：还原折叠状态与滚动位置
    var restore = null;
    if (!jumpKid && cur.kind === 'section' && lastRoute && lastRoute.kind === 'item') {
      restore = SEC_STATE[cur.sid] || null;
    }

    pendingScroll = restore ? restore.scroll : null;
    pendingKid = jumpKid;

    if (cur.kind === 'search') {
      markNav('__none');
      view.innerHTML = viewSearch(cur.q);
      $('#searchInput').value = cur.q;
      lastRoute = cur;
      window.scrollTo(0, 0);
      return;
    }
    if (cur.kind === 'item') {
      view.innerHTML = viewItem(cur.sid, cur.iid);
      lastRoute = cur;
      window.scrollTo(0, 0);
      return;
    }
    if (cur.kind === 'section') {
      view.innerHTML = viewSection(cur.sid, cur.to);
      lastRoute = cur;
      var sec = DB.sections.filter(function (x) { return x.id === cur.sid; })[0];
      if (sec && sec.type === 'gallery') initGallery();
      if (pendingScroll == null && !pendingKid) window.scrollTo(0, 0);
      return;   // 有 pendingScroll / pendingKid 时由 restoreScroll() 在渲染完成后处理
    }
    markNav('home');
    view.innerHTML = viewHome();
    lastRoute = cur;
    window.scrollTo(0, 0);
  }

  // 渲染稳定后再定位，避免因布局未完成而滚错位置
  function restoreScroll() {
    // 二级菜单定位到某个分组：把该分组标题滚到视口顶部附近
    if (pendingKid) {
      var kid = pendingKid;
      pendingKid = null;
      var put = function () {
        var head = document.querySelector('.site-head');
        // 页头是 sticky 固定在顶部的，必须留出它的厚度，栏目标题才会露在页头下方
        var off = (head ? head.offsetHeight : 0) + 12;
        var ds = document.querySelectorAll('#view details.grp');
        for (var i = 0; i < ds.length; i++) {
          if (ds[i].getAttribute('data-kid') === kid) {
            var y = ds[i].getBoundingClientRect().top + window.scrollY - off;
            window.scrollTo(0, y < 0 ? 0 : y);
            return true;
          }
        }
        return false;
      };
      requestAnimationFrame(function () {
        put();
        requestAnimationFrame(function () { put(); });
        setTimeout(put, 180);            // 图片/懒加载可能改变高度，再校一次
      });
      return;
    }
    if (pendingScroll == null) return;
    var y = pendingScroll;
    pendingScroll = null;
    requestAnimationFrame(function () {
      window.scrollTo(0, y);
      requestAnimationFrame(function () { window.scrollTo(0, y); });
    });
  }

  /* ---------------- events ---------------- */
  window.addEventListener('hashchange', function () { route(); restoreScroll(); });

  // 栏目页顶部锚点 pills：点击展开并滚动到对应子栏目（替代旧版悬停下拉）
  document.addEventListener('click', function (e) {
    var a = e.target && e.target.closest ? e.target.closest('.pill') : null;
    if (!a) return;
    var kid = a.getAttribute('data-pill');
    var d = document.getElementById('grp-' + kid);
    if (!d) return;
    e.preventDefault();
    d.open = true;
    var head = document.querySelector('.site-head');
    var off = (head && !document.body.classList.contains('head-hidden') ? head.offsetHeight : 0) + 12;
    var y = d.getBoundingClientRect().top + window.scrollY - off;
    window.scrollTo(0, y < 0 ? 0 : y);
  });

  // 动态吸顶：向下滚动收起顶栏，向上滚动再出现（读长文时视野更开阔）
  (function bindAutoHead() {
    var head = null, lastY = 0, ticking = false;
    window.addEventListener('scroll', function () {
      if (ticking) return;
      ticking = true;
      requestAnimationFrame(function () {
        ticking = false;
        if (!DB) return;
        head = head || document.getElementById('siteHead');
        if (!head) return;
        // 沉浸式相册顶栏保持常驻（只 50px 左右），不参与收起
        if (document.body.classList.contains('immersive')) { head.classList.remove('head-hidden'); return; }
        var y = window.scrollY || 0;
        if (y < 120 || y < lastY - 4) head.classList.remove('head-hidden');
        else if (y > lastY + 4) head.classList.add('head-hidden');
        lastY = y;
      });
    }, { passive: true });
  })();

  // 窗口尺寸变化时重算顶栏高度（移动端两行 / 桌面单行高度不同，相册展示框依赖 --head-h）
  window.addEventListener('resize', function () {
    var hd = document.querySelector('.site-head');
    if (hd) document.documentElement.style.setProperty('--head-h', hd.offsetHeight + 'px');
  });

  // Ctrl/Cmd + K 聚焦搜索框
  document.addEventListener('keydown', function (e) {
    if ((e.ctrlKey || e.metaKey) && (e.key === 'k' || e.key === 'K')) {
      e.preventDefault();
      var inp = document.getElementById('searchInput');
      if (inp) { inp.focus(); inp.select(); }
    }
  });

  // 手动折叠/展开子栏目时同步进缓存，保证返回后状态一致
  document.addEventListener('toggle', function (e) {
    var el = e.target;
    if (el && el.classList && el.classList.contains('grp') && lastRoute && lastRoute.kind === 'section') {
      var s = SEC_STATE[lastRoute.sid] || (SEC_STATE[lastRoute.sid] = { scroll: 0, open: [] });
      var kid = el.getAttribute('data-kid');
      if (!kid) return;
      var i = s.open.indexOf(kid);
      if (el.open && i < 0) s.open.push(kid);
      if (!el.open && i >= 0) s.open.splice(i, 1);
    }
  }, true);

  /* 搜索统一入口。
     不依赖 hashchange 事件：部分国产内核（360 极速等）在 JS 赋值 location.hash 后
     不派发 hashchange，页面会停在原处、看起来"搜索没反应"。这里赋值后主动校验一次，
     若路由没跟上就自己调 route()；route() 是幂等的，重复调用无副作用。 */
  function goSearch(q) {
    q = String(q == null ? '' : q).replace(/^\s+|\s+$/g, '');
    if (!q) {
      if (location.hash !== '#/') location.hash = '#/';
      route();
      return;
    }
    var target = '#/search?q=' + encodeURIComponent(q);
    if (location.hash === target) { route(); return; }    // 同词重搜也要重新渲染
    location.hash = target;
    setTimeout(function () {
      var cur = parseHash(location.hash.replace(/^#/, '') || '/');
      if (cur.kind !== 'search') return;
      if (!lastRoute || lastRoute.kind !== 'search' || lastRoute.q !== cur.q) route();
    }, 50);
  }

  $('#searchForm').addEventListener('submit', function (e) {
    e.preventDefault();
    goSearch($('#searchInput').value);
  });

  // 回车兜底：360 等浏览器给 input[type=search] 挂了自家的搜索联想，
  // 回车可能被吞掉、form 的 submit 事件根本不触发；这里自己接住 Enter。
  $('#searchInput').addEventListener('keydown', function (e) {
    var k = e.key || e.keyCode;
    if (k === 'Enter' || k === 13) {
      e.preventDefault();
      goSearch(this.value);
    }
  });

  // 按钮兜底：同上，submit 被吞时直接接住点击。
  // preventDefault 会阻止默认提交，因此不会和 submit 监听重复触发。
  var sbtn = $('.search-btn');
  if (sbtn) sbtn.addEventListener('click', function (e) {
    e.preventDefault();
    goSearch($('#searchInput').value);
  });

  load();
})();
