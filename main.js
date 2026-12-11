(() => {
  'use strict';
  const Q = window.AngleQuestions;
  const KEYS = { course: `nyushi-daimon2:v2:course:${Q.COURSE_ID}`, history: `nyushi-daimon2:v2:history:${Q.COURSE_ID}` };
  const TOTAL = 10;
  const CLEAR_SCORE = 9;          // 10問中9問以上でクリア
  const NEXT_GUARD_MS = 500;
  const HISTORY_MAX = 20;
  const app = document.querySelector('#app');
  const handwriting = window.SquareRootsHandwriting; // square-roots-master と同じ手書き部品
  const memory = new Map();
  let state = { screen: 'HOME' };

  // π の問題だけ、入力補助ボタン（π・分数）を出す。押したあとカーソルが枠の中に入る
  const INSERT_BUTTONS = [
    { latex: '\\pi', label: 'π', aria: '円周率 π を入れる', mode: 'after' },
    { latex: '\\frac{#0}{#?}', label: '分数', aria: '分数を入れる', mode: 'placeholder' }
  ];
  const CLEAR_MESSAGES = ['クリア！ 図の条件から角を見つける力がついてきたね。', 'クリア！ 根拠をもって求められたね。', 'クリア！ この調子で入試本番も落ち着いていこう。'];

  /* ---------- 保存（すべて try-catch。使えない端末ではメモリに置く） ---------- */
  const store = {
    get(k) { try { return localStorage.getItem(k); } catch { return memory.has(k) ? memory.get(k) : null; } },
    set(k, v) { try { localStorage.setItem(k, v); } catch { memory.set(k, v); } },
    del(k) { try { localStorage.removeItem(k); } catch { /* 使えない環境 */ } memory.delete(k); }
  };
  function readJSON(key, fallback) {
    try {
      const v = JSON.parse(store.get(key));
      return v && v.schemaVersion === Q.SCHEMA_VERSION ? v : fallback;
    } catch { return fallback; }
  }
  const courseData = () => readJSON(KEYS.course, { schemaVersion: Q.SCHEMA_VERSION, rngVersion: Q.RNG_VERSION, highest: 0, failed: [] });
  const historyItems = () => { const h = readJSON(KEYS.history, null); return h && Array.isArray(h.items) ? h.items : []; };
  function saveCourse(patch) { store.set(KEYS.course, JSON.stringify({ ...courseData(), ...patch, schemaVersion: Q.SCHEMA_VERSION, rngVersion: Q.RNG_VERSION })); }
  function addHistory(score, status) {
    const items = [{ when: new Date().toLocaleString('ja-JP'), score, total: TOTAL, status }, ...historyItems()].slice(0, HISTORY_MAX);
    store.set(KEYS.history, JSON.stringify({ schemaVersion: Q.SCHEMA_VERSION, items }));
  }

  /* ---------- 表示の小物 ---------- */
  function esc(s) { return String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c])); }
  let mathJaxWarned = false;
  function typeset(root) {
    const mj = window.MathJax;
    if (mj && mj.typesetPromise) return mj.typesetPromise([root || app]).catch(() => {});
    return Promise.resolve();
  }
  // MathJax が読めないとき（CDN の失敗・遅れ）は、生の LaTeX を見せずにお知らせを出す
  function watchMathJax() {
    setTimeout(() => {
      if (window.MathJax && window.MathJax.typesetPromise) { typeset(); return; }
      if (mathJaxWarned) return;
      mathJaxWarned = true;
      document.documentElement.classList.add('no-mathjax');
      const bar = document.createElement('div');
      bar.className = 'mj-warning'; bar.setAttribute('role', 'alert');
      bar.innerHTML = '数式を表示する部品を読みこめませんでした。インターネットにつながっているか確かめて、<button type="button" class="ghost" id="mj-reload">ページを読みこみ直す</button>';
      document.body.append(bar);
      bar.querySelector('#mj-reload').onclick = () => location.reload();
    }, 10000);
  }
  // 生徒の答えの表示。生の入力は MathJax に渡さず、部品が描き直した studentLatex だけを数式にする
  // 生徒の答え（\dfrac で表示）と正答の分数の大きさをそろえる
  const dfrac = html => String(html).replace(/\\frac(?![A-Za-z])/g, '\\dfrac');
  function answerView(a) {
    if (a.input === 'GIVE_UP') return '（ヒント3を使用）';
    if (a.studentLatex) return `\\(${esc(a.studentLatex.replace(/\\frac(?![A-Za-z])/g, '\\dfrac'))}\\)`;
    return `<span class="tex2jax_ignore mathjax_ignore">${esc(a.input)}</span>`;
  }
  function confetti(big) {
    if (window.matchMedia?.('(prefers-reduced-motion: reduce)').matches) return;
    const layer = document.createElement('div');
    layer.className = 'confetti'; layer.setAttribute('aria-hidden', 'true');
    const palettes = [['#0f766e', '#f59e0b', '#2563eb', '#db2777'], ['#16a34a', '#facc15', '#0ea5e9', '#f97316'], ['#7c3aed', '#14b8a6', '#f43f5e', '#eab308']];
    const colors = palettes[Date.now() % palettes.length];
    const n = big ? 90 : 26;
    for (let i = 0; i < n; i++) {
      const p = document.createElement('i');
      p.style.left = `${(i * 37) % 100}%`;
      p.style.background = colors[i % colors.length];
      p.style.animationDelay = `${(i % 10) * 60}ms`;
      p.style.setProperty('--drift', `${((i * 53) % 120) - 60}px`);
      layer.append(p);
    }
    document.body.append(layer);
    setTimeout(() => layer.remove(), 2600);
  }

  // 確認のモーダル（modal-dialog.js）が開いている間は、決定・ヒント・ホーム・次へを受け付けない
  const modalOpen = () => !!window.AppModal?.isOpen?.();

  /* ---------- HOME ---------- */
  function home() {
    state = { screen: 'HOME' };
    handwriting?.reset(false);
    const h = historyItems();
    const statusText = x => (x.status === 'clear' ? 'クリア' : x.status === 'interrupted' ? '中断' : '挑戦中');
    app.innerHTML = `<section class="home"><div class="start"><div class="start-in"><h1 class="title"><span class="emoji-icon">👹</span> 高校入試対策シリーズ<br>～大問2・図形の角・おうぎ形～</h1><button class="primary" id="start">▶ スタート！</button><a class="about" href="legal.html">このアプリについて</a></div></div><aside class="history-card"><h2>学習の履歴</h2><div class="history-list">${h.length ? h.map(x => `<div class="history-item"><strong>${Number(x.score) || 0} / ${Number(x.total) || TOTAL}</strong>　${statusText(x)}<br><small>${esc(x.when)}</small></div>`).join('') : '<p class="notice">まだ記録はありません。</p>'}</div><hr><button class="ghost danger" id="reset">この端末の記録を消す</button></aside></section>`;
    document.querySelector('#start').onclick = () => begin('normal');
    document.querySelector('#reset').onclick = async () => {
      if (modalOpen()) return;
      const ok = await AppModal.confirm('このアプリの記録だけを消します。\nよろしいですか？', { title: '記録を消す？',  okLabel: '消す', cancelLabel: 'やめる', tone: 'danger' });
      if (!ok || state.screen !== 'HOME') return;
      store.del(KEYS.course); store.del(KEYS.history); home();
    };
  }

  /* ---------- QUESTION ---------- */
  function begin(mode, slots, excluded) {
    const seed = Date.now() >>> 0;
    state = { screen: 'QUESTION', mode, seed, qs: Q.makeSession(seed, slots, excluded, mode), i: 0, answers: [], hints: 0, locked: false, round: (state.round || 0) + (mode === 'review' ? 1 : 0) };
    if (mode === 'normal') state.round = 0;
    renderQuestion();
  }

  function insert(btn) {
    const mf = document.querySelector('#answer');
    if (!mf || state.locked) return;
    const opts = { selectionMode: btn.mode, focus: true };
    try {
      if (typeof mf.insert === 'function') mf.insert(btn.latex, opts);
      else mf.executeCommand(['insert', btn.latex, opts]);
    } catch {
      try { mf.executeCommand(['insert', btn.latex, opts]); } catch { /* 入れられなかった */ }
    }
    mf.focus?.();
  }

  // 入力欄の「決定」を、実キーの Enter と、仮想キーボードの ↵（MathLive の change）の両方で受ける（兄弟アプリと同じ）
  function bindMathFieldSubmit(mf, onSubmit) {
    if (!mf || mf.dataset.submitBound) return;
    mf.dataset.submitBound = '1';
    let last = 0;
    const fire = () => { const now = Date.now(); if (now - last < 400) return; last = now; onSubmit(); };
    GraderCore.setupMathField(mf, { onEnter: event => { if (!event.repeat) fire(); } });
    mf.addEventListener('change', () => {
      const focused = typeof mf.hasFocus === 'function' ? mf.hasFocus() : document.activeElement === mf;
      if (focused) fire();
    });
    // 仮想キーボードの ↵ は change のあとに input（insertLineBreak）も出す。change を取りこぼしたとき（ボタンで入れた直後など）の受け皿
    mf.addEventListener('input', e => { if (e && e.inputType === 'insertLineBreak') fire(); });
  }
  // 仮想キーボードが出ている間は <html> に vk-open を付けて高さ固定をゆるめ、入力欄・判定・決定をキーボードの上へ（兄弟アプリと同じ）
  function followVirtualKeyboard(getTargets) {
    const vk = window.mathVirtualKeyboard;
    followVirtualKeyboard.getTargets = getTargets;
    if (!vk || followVirtualKeyboard.bound) return;
    followVirtualKeyboard.bound = true;
    const update = () => {
      const h = Math.round(vk.boundingRect?.height || 0), open = vk.visible !== false && h > 0, root = document.documentElement;
      const was = root.classList.contains('vk-open');
      root.classList.toggle('vk-open', open);
      root.style.setProperty('--vk-height', `${open ? h : 0}px`);
      if (!open) { if (was) window.scrollTo(0, 0); return; }
      measure(h);
      if (!was) setTimeout(() => { if (document.documentElement.classList.contains('vk-open')) measure(Math.round(vk.boundingRect?.height || 0)); }, 300);
    };
    const measure = h => {
      requestAnimationFrame(() => {
        const rects = (followVirtualKeyboard.getTargets() || []).filter(Boolean).map(e => e.getBoundingClientRect())
          .filter(r => r.width > 0 || r.height > 0 || r.top !== 0 || r.left !== 0);
        if (!rects.length) return;
        const top = Math.min(...rects.map(r => r.top)), bottom = Math.max(...rects.map(r => r.bottom));
        const visibleBottom = window.innerHeight - h - 8;
        let dy = 0;
        if (bottom > visibleBottom) dy = bottom - visibleBottom;
        if (top - dy < 8) dy = top - 8;
        if (dy) window.scrollBy(0, dy);
      });
    };
    vk.addEventListener('geometrychange', update);
    vk.addEventListener('virtual-keyboard-toggle', update);
    window.addEventListener('resize', update);
    followVirtualKeyboard.update = update;
  }

  function figureHtml(q, hl) { return Q.toSvg(q.diagram, hl, `fig${state.i}`); }
  function setHighlight(keys) {
    const wrap = document.querySelector('.figure-wrap');
    const q = state.qs && state.qs[state.i];
    if (wrap && q) wrap.innerHTML = figureHtml(q, keys);
  }

  function renderQuestion() {
    const q = state.qs[state.i], total = state.qs.length;
    const score = state.answers.filter(a => a.ok).length;
    const isPi = q.answerLatex.indexOf('\\pi') >= 0;
    const buttons = isPi ? INSERT_BUTTONS.map((b, k) => `<button class="ghost" type="button" data-insert="${k}" aria-label="${b.aria}">${b.label}</button>`).join('') : '';
    const help = isPi ? '※ 半角で入力。π と分数はボタンで入れられます。単位は書かなくてよい。' : '※ 半角の数字で入力。単位は書かなくてよい。';
    const unitHtml = q.unit === 'cm²' ? 'cm<sup>2</sup>' : esc(q.unit);
    app.innerHTML = `<section class="screen"><header class="top"><button class="ghost" id="quit">ホームへ</button><b>${state.mode === 'review' ? '復習 ' : ''}Q ${state.i + 1} / ${total}</b><b class="now-score">得点 ${score}</b></header><div class="progress" role="progressbar" aria-valuemin="0" aria-valuemax="${total}" aria-valuenow="${state.i}"><i style="width:${state.i / total * 100}%"></i></div>`
      + `<div class="problem work-layout"><article class="question-card"><div class="prompt">${q.prompt}</div><div class="figure-wrap">${figureHtml(q)}</div>`
      // 入力欄・単位・入力ボタン・決定を1行に（図を大きく取るため）。その下の行に、一言（なければ入力のしかた）
      + `<div class="answer-row"><div class="input-wrap"><math-field id="answer" inputmode="latin" aria-label="解答を入力"></math-field></div><span class="unit" aria-label="単位">${unitHtml}</span>${buttons}<button class="primary" id="submit">決定</button></div>`
      + `<div class="msg-row"><div class="input-msg" id="inputmsg" role="status" aria-live="polite"></div><span class="help">${help}</span></div></article>`
      + `<aside class="support-card"><h3>ヒント・解説</h3><button class="secondary hint-button" id="hint">ヒント</button><div class="support-scroll" id="supportscroll"><div id="hintbox"></div></div></aside></div></section>`;
    document.querySelectorAll('[data-insert]').forEach(b => {
      b.addEventListener('mousedown', e => e.preventDefault()); // 欄のカーソル位置を失わない
      b.onclick = () => insert(INSERT_BUTTONS[Number(b.dataset.insert)]);
    });
    const mf = document.querySelector('#answer');
    bindMathFieldSubmit(mf, () => { if (state.locked) document.querySelector('#next')?.click(); else submit(); });
    followVirtualKeyboard(() => [document.querySelector('.answer-row'), document.querySelector('#inputmsg'), document.querySelector('#submit'), document.querySelector('.feedback'), document.querySelector('#next')]);
    try { mf.mathModeSpace = '\\:'; } catch { /* 古い版では設定できない */ }
    // 一言は、答えを書きかえたときだけ消す。MathLive は入力ボタン（分数など）の input を少し遅れて出すので、
    // 値が変わっていない input では消さない（分数ボタンの直後の ↵ で出した一言が、すぐ消えてしまうのを防ぐ）
    mf.addEventListener('input', e => { if (e && e.inputType === 'insertLineBreak') return; if (mf.value === state.msgValue) return; showInputMessage(''); });
    document.querySelector('#quit').onclick = quit;
    document.querySelector('#hint').onclick = showHint;
    document.querySelector('#submit').onclick = submit;
    let mount = document.querySelector('#handwriting-fixed-mount');
    if (!mount) { mount = document.createElement('div'); mount.id = 'handwriting-fixed-mount'; document.body.append(mount); handwriting?.mount(mount); }
    handwriting?.reset(true);
    typeset();
    window.scrollTo(0, 0);
    followVirtualKeyboard.update?.();
  }

  // 同じ一言をもう一度出すときも、決定に反応したことが分かるように点滅させる
  // ヒント・解説の欄が枠からあふれているとき、下に続きがあることを示す（影と「▼ 続きがあります」）
  function updateMore() {
    const el = document.querySelector('#supportscroll');
    if (!el) return;
    if (!el.dataset.moreBound) { el.dataset.moreBound = '1'; el.addEventListener('scroll', updateMore, { passive: true }); }
    el.classList.toggle('has-more', el.scrollHeight - el.scrollTop - el.clientHeight > 6);
    el.classList.toggle('has-above', el.scrollTop > 6);
  }
  window.addEventListener('resize', () => updateMore());
  function showInputMessage(text) {
    const box = document.querySelector('#inputmsg');
    if (!box) return;
    box.textContent = text;
    const mfNow = document.querySelector('#answer');
    state.msgValue = text && mfNow ? String(mfNow.value || '') : null;
    box.classList.remove('flash');
    if (text) { void box.offsetWidth; box.classList.add('flash'); }
  }

  function addHint(html, n) {
    document.querySelector('#hintbox').insertAdjacentHTML('beforeend', `<div class="hint hint-step"><span class="hint-step-badge">${n}</span>${html}</div>`);
    const box = document.querySelector('#hintbox');
    typeset(box).then(() => { box.lastElementChild?.scrollIntoView?.({ block: 'nearest' }); updateMore(); });
    updateMore();
  }
  async function showHint() {
    if (modalOpen()) return;
    const q = state.qs[state.i];
    if (state.locked) return;
    if (state.hints < 2) {
      state.hints++;
      addHint(q.hints[state.hints - 1], state.hints);
      setHighlight(q.hintHighlights[state.hints - 1]);
      if (state.hints === 2) document.querySelector('#hint').textContent = 'ヒント（答え）';
      return;
    }
    const at = state.i;
    const ok = await AppModal.confirm('答えを見ると、この問題は不正解で確定します。', { title: '⚠️ 次のヒントは答えだよ！', okLabel: '答えを見る', cancelLabel: 'やめる', tone: 'warn' });
    // 待っている間に画面や問題が変わっていたら何もしない（ギブアップは1回だけ）
    if (ok && state.screen === 'QUESTION' && state.i === at && state.qs[at] === q && !state.locked && state.hints === 2) {
      state.hints = 3;
      addHint(q.hints[2], 3);
      setHighlight(q.hintHighlights[2]);
      lock({ status: 'wrong', kind: 'wrong', reason: 'giveUp', message: '' }, 'GIVE_UP');
    }
  }

  function submit() {
    if (modalOpen() || state.locked) return;
    const q = state.qs[state.i];
    const mf = document.querySelector('#answer');
    const raw = mf ? String(mf.value || '') : '';
    let r;
    try { r = gradeAnswer(q, [raw]); }
    catch { r = { status: 'unreadable', kind: 'incomplete', reason: 'error', message: '読み取れませんでした。答えを確かめて、もう一度決定しよう。' }; }
    // 空欄・書きかけは採点しない・消費しない・記録しない
    if (!NyushiCore.consumes(r)) {
      showInputMessage(r.message || '答えを入力してから決定しよう。');
      followVirtualKeyboard.update?.();
      mf?.focus?.();
      return;
    }
    lock(r, raw);
  }

  function verdictOf(r) {
    if (r.status === 'correct') return { cls: 'good', title: '○ 正解' };
    if (r.status === 'negDenominator') return { cls: 'neg', title: '△ 書き直そう', note: '値は合っているけど、分母にマイナスがあるので正解には数えないよ。' };
    if (r.status === 'notReduced' && r.kind === 'notation') return { cls: 'notation', title: '× 不正解（書き方）' };
    if (r.status === 'notReduced') return { cls: 'unfinished', title: '× 不正解（あと一歩）' };
    return { cls: 'bad', title: '× 不正解' };
  }

  function lock(r, input) {
    if (state.locked) return;
    state.locked = true;
    state.lockedAt = Date.now();
    const q = state.qs[state.i];
    const ok = NyushiCore.isCorrect(r);
    const entry = { q, ok, status: r.status, kind: r.kind, input, studentLatex: r.studentLatex || '', hints: state.hints };
    state.answers.push(entry);
    showInputMessage('');
    const mf = document.querySelector('#answer');
    mf.setAttribute('readonly', '');
    mf.readOnly = true;
    document.querySelector('#hint').disabled = true;
    document.querySelector('#submit').disabled = true;
    document.querySelectorAll('[data-insert]').forEach(b => { b.disabled = true; });
    const v = verdictOf(r);
    let detail = '';
    if (!ok) {
      const note = v.note || String(r.message || '');
      const cause = r.diagnosis || (input === 'GIVE_UP' ? '' : q.generalPoint);
      detail = (note ? `<p class="feedback-msg">${esc(note)}</p>` : '')
        + (input === 'GIVE_UP' ? '' : `<p>あなたの答え：${answerView(entry)}</p>`)
        + `<p>正しい答え：${dfrac(q.answer)}</p>`
        + (cause ? `<p class="cause"><b>確かめよう：</b>${esc(cause)}</p>` : '')
        + (input === 'GIVE_UP' ? '' : `<div class="solution">${q.solution}</div>`)
        + (cause === q.generalPoint ? '' : `<p class="next-point"><b>次に気をつけること：</b>${esc(q.generalPoint)}</p>`); // 同じ文を2回出さない
      if (r.hl && r.hl.length) setHighlight(r.hl);
      else if (input !== 'GIVE_UP') setHighlight(q.hintHighlights[2]);
    }
    const support = document.querySelector('.support-card');
    const scroller = document.querySelector('#supportscroll');
    scroller.insertAdjacentHTML('beforeend', `<div class="feedback ${v.cls === 'good' || v.cls === 'bad' ? v.cls : 'bad ' + v.cls}"><b>${v.title}</b>${detail}</div>`);
    support.insertAdjacentHTML('beforeend', `<button class="primary" id="next">${state.i + 1 === state.qs.length ? '結果を見る' : '次へ'}</button>`);
    if (ok) confetti(false);
    const top = document.querySelector('.now-score');
    if (top) top.textContent = `得点 ${state.answers.filter(a => a.ok).length}`;
    document.querySelector('#next').onclick = () => {
      if (modalOpen()) return;
      if (Date.now() - (state.lockedAt || 0) < NEXT_GUARD_MS) return; // 採点直後の Enter・↵ で読み飛ばさない
      state.i++;
      state.locked = false;
      state.hints = 0;
      state.i === state.qs.length ? result() : renderQuestion();
    };
    // 判定の先頭が見えるようにスクロールし、下に続きがあれば「▼ 続きがあります」を出す
    const showFeedback = () => { const fb = scroller.querySelector('.feedback'); if (fb && !document.documentElement.classList.contains('vk-open')) scroller.scrollTop = Math.max(0, fb.offsetTop - 4); updateMore(); };
    showFeedback();
    typeset(support).then(showFeedback);
    followVirtualKeyboard.update?.();
    setTimeout(() => { if (!document.documentElement.classList.contains('vk-open')) document.querySelector('#next')?.focus({ preventScroll: false }); }, NEXT_GUARD_MS);
  }

  async function quit() {
    if (modalOpen()) return;
    const s = state;
    if (s.mode === 'normal') {
      const ok = await AppModal.confirm('ここまでの記録は「中断」として残ります。', { title: 'ホームへ戻る？',  okLabel: 'ホームへ戻る', cancelLabel: '続ける' });
      if (!ok || state !== s || s.screen !== 'QUESTION') return;
      addHistory(s.answers.filter(a => a.ok).length, 'interrupted');
    } else {
      const ok = await AppModal.confirm('復習をやめて、ホームへ戻ります。', { title: 'ホームへ戻る？',  okLabel: 'ホームへ戻る', cancelLabel: '続ける' });
      if (!ok || state !== s || s.screen !== 'QUESTION') return;
    }
    home();
  }

  /* ---------- RESULT ---------- */
  function markOf(a) {
    if (a.status === 'correct') return '○';
    if (a.status === 'negDenominator') return '△（書き直そう）';
    if (a.status === 'notReduced') return a.kind === 'notation' ? '×（書き方）' : '×（あと一歩）';
    return '×';
  }
  function result() {
    state.screen = 'RESULT';
    handwriting?.reset(false);
    const score = state.answers.filter(a => a.ok).length, normal = state.mode === 'normal';
    const failures = state.answers.filter(a => !a.ok);
    let message;
    if (normal) {
      const failed = failures.map(a => ({ templateId: a.q.templateId, subskillTag: a.q.subskillTag, seed: a.q.seed }));
      saveCourse({ highest: Math.max(courseData().highest || 0, score), failed });
      const clear = score >= CLEAR_SCORE;
      addHistory(score, clear ? 'clear' : 'challenging');
      message = clear ? CLEAR_MESSAGES[state.seed % CLEAR_MESSAGES.length] : `あと少し！ ${CLEAR_SCORE}問以上でクリアです。まちがえた問題を復習しよう。`;
      if (clear) confetti(true);
    } else message = failures.length ? 'もう一度、まちがえた問題を直そう。' : '復習できました！ 全問正解です。';
    app.innerHTML = `<section class="screen result-screen"><div class="top"><button class="ghost" id="home">ホームへ</button><b>${normal ? '結果' : '復習の結果'}</b><span></span></div><p class="result-msg">${esc(message)}</p><div class="score">${score} / ${state.qs.length}</div><div class="result-list">${state.answers.map((a, i) => `<div class="review" title="問題の再現ID：${esc(a.q.replayId)}"><b>Q${i + 1} ${markOf(a)}</b>　あなたの答え：${answerView(a)}　／　正答：${dfrac(a.q.answer)}</div>`).join('')}</div><div class="actions result-actions">${failures.length ? '<button class="primary" id="review">まちがいだけ復習</button>' : ''}<button class="secondary" id="again">もう一度</button><button class="secondary" id="home2">ホームへ</button></div></section>`;
    document.querySelector('#home').onclick = home;
    document.querySelector('#home2').onclick = home;
    document.querySelector('#again').onclick = () => begin('normal');
    const rv = document.querySelector('#review');
    if (rv) rv.onclick = () => begin('review', failures.map(a => a.q.templateId), state.answers.map(a => a.q.fingerprint));
    typeset();
  }

  home();
  watchMathJax();
})();
