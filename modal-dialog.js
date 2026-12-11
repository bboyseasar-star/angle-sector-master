/*
 * modal-dialog.js — 画面の真ん中に出す確認・お知らせのモーダル（全アプリ共通の部品。外部ライブラリなし）
 *
 * 使い方（ブラウザ標準の confirm() / alert() の代わり）:
 *   const ok = await AppModal.confirm('本文（\n で改行）', { title, okLabel: 'OK', cancelLabel: 'キャンセル', tone: 'normal' | 'warn' | 'danger' });
 *   await AppModal.alert('本文', { title, okLabel: 'OK' });
 *   AppModal.isOpen()  … いま開いているか（開いている間、アプリ側の操作を止めるのに使う）
 *
 * - CSS はこのファイルが一度だけ <head> に入れる。アプリの CSS 変数（--primary・--danger・--focus・--ink・--muted・--line）
 *   があればそれに合わせ、なければ既定の色を使う。
 * - <dialog>.showModal() が使えればそれを使い（最前面・後ろは操作不可）、使えない環境では div の幕で代わりにする。
 * - Esc・幕の外のタップはキャンセル（false）。開いて 250ms の間はボタン・幕を受け付けない（開いたきっかけの Enter・二度押し対策）。
 * - 開いている間にまた呼ばれたら、二重には開かず、今のほうの Promise を返す。
 * - 本文・題名は textContent で入れる（HTML としては解釈しない）。
 */
(() => {
  'use strict';
  if (window.AppModal) return; // 二重に読み込まれても1つだけ

  const GUARD_MS = 250;
  const STYLE_ID = 'app-modal-style';
  const CSS = `
.app-modal-overlay{position:fixed;inset:0;z-index:2147483000;display:flex;align-items:center;justify-content:center;padding:16px;box-sizing:border-box;background:rgba(15,23,42,.38);border:0;margin:0;width:100vw;height:100vh;height:100dvh;max-width:none;max-height:none;color:var(--ink,#17222d);font-family:inherit;overflow:auto}
dialog.app-modal-overlay:not([open]){display:none}
dialog.app-modal-overlay::backdrop{background:transparent}
.app-modal-card{box-sizing:border-box;width:min(440px,100%);max-height:calc(100dvh - 32px);overflow:auto;background:var(--paper,#fff);color:var(--ink,#17222d);border-radius:18px;box-shadow:0 18px 48px rgba(15,23,42,.28),0 2px 8px rgba(15,23,42,.12);padding:clamp(18px,4vw,26px);text-align:left}
.app-modal-title{margin:0 0 10px;font-size:1.15rem;line-height:1.45;font-weight:700;color:var(--ink,#17222d)}
.app-modal-message{margin:0;font-size:1rem;line-height:1.7;white-space:pre-line;word-break:auto-phrase;line-break:strict;text-wrap:pretty;overflow-wrap:break-word;color:var(--ink,#17222d)}
.app-modal-title:empty{display:none}
.app-modal-actions{display:flex;gap:12px;justify-content:flex-end;margin-top:20px;flex-wrap:wrap}
.app-modal-actions button{position:relative;z-index:auto;min-height:44px;min-width:96px;flex:0 1 auto;border-radius:12px;padding:10px 18px;font:inherit;font-weight:700;cursor:pointer;border:1px solid transparent}
.app-modal-cancel{background:var(--paper,#fff);color:var(--ink,#17222d);border-color:var(--line,#cbd5e1)!important}
.app-modal-cancel:hover{background:#f1f5f9}
.app-modal-ok{background:var(--primary,#0f766e);color:#fff}
.app-modal-ok:hover{filter:brightness(.93)}
.app-modal-overlay[data-tone="warn"] .app-modal-ok{background:var(--app-modal-warn,#b45309)}
.app-modal-overlay[data-tone="danger"] .app-modal-ok{background:var(--danger,#b42318)}
.app-modal-actions button:focus-visible{outline:3px solid var(--focus,#d97706);outline-offset:3px}
@media (max-width:420px){.app-modal-actions button{flex:1 1 0;min-width:0}}
@media (prefers-reduced-motion:no-preference){
  .app-modal-overlay.is-opening{animation:app-modal-fade .16s ease-out}
  .app-modal-overlay.is-opening .app-modal-card{animation:app-modal-pop .18s ease-out}
}
@keyframes app-modal-fade{from{opacity:0}to{opacity:1}}
@keyframes app-modal-pop{from{opacity:0;transform:translateY(8px) scale(.97)}to{opacity:1;transform:none}}
`;

  let current = null; // { promise, close }
  let uid = 0;

  function injectStyle() {
    if (document.getElementById(STYLE_ID)) return;
    const s = document.createElement('style');
    s.id = STYLE_ID;
    s.textContent = CSS;
    (document.head || document.documentElement).append(s);
  }

  function canUseDialog() {
    try { return typeof HTMLDialogElement === 'function' && typeof document.createElement('dialog').showModal === 'function'; }
    catch { return false; }
  }

  // 入力欄・MathLive の仮想キーボードを片づける（モーダルの後ろで入力が進まないように）
  function releaseInputs() {
    try { window.mathVirtualKeyboard?.hide?.(); } catch { /* MathLive がないアプリ */ }
    try { const a = document.activeElement; if (a && a !== document.body && typeof a.blur === 'function') a.blur(); } catch { /* なにもしない */ }
  }

  const PTR_EVENTS = ['pointerdown', 'pointermove', 'pointerup', 'pointercancel'];

  function open(kind, message, opts) {
    if (current) return current.promise;
    opts = opts || {};
    injectStyle();
    const prevFocus = document.activeElement;
    releaseInputs();

    const id = ++uid;
    const useDialog = canUseDialog();
    const overlay = document.createElement(useDialog ? 'dialog' : 'div');
    overlay.className = 'app-modal-overlay is-opening';
    const tone = ['warn', 'danger'].includes(opts.tone) ? opts.tone : 'normal';
    overlay.dataset.tone = tone;
    overlay.setAttribute('role', 'alertdialog');
    overlay.setAttribute('aria-modal', 'true');
    overlay.setAttribute('aria-labelledby', `app-modal-title-${id}`);
    overlay.setAttribute('aria-describedby', `app-modal-msg-${id}`);

    const card = document.createElement('div');
    card.className = 'app-modal-card';
    const title = document.createElement('h2');
    title.className = 'app-modal-title';
    title.id = `app-modal-title-${id}`;
    title.textContent = opts.title == null ? '' : String(opts.title);
    const msg = document.createElement('p');
    msg.className = 'app-modal-message';
    msg.id = `app-modal-msg-${id}`;
    msg.textContent = message == null ? '' : String(message);
    // 題名がないときは本文を名前にする（読み上げで空の名前にしない）
    if (!title.textContent) overlay.setAttribute('aria-labelledby', msg.id);

    const actions = document.createElement('div');
    actions.className = 'app-modal-actions';
    let cancelBtn = null;
    if (kind === 'confirm') {
      cancelBtn = document.createElement('button');
      cancelBtn.type = 'button';
      cancelBtn.className = 'app-modal-cancel';
      cancelBtn.textContent = opts.cancelLabel || 'キャンセル';
      actions.append(cancelBtn);
    }
    const okBtn = document.createElement('button');
    okBtn.type = 'button';
    okBtn.className = 'app-modal-ok';
    okBtn.textContent = opts.okLabel || 'OK';
    actions.append(okBtn);
    card.append(title, msg, actions);
    overlay.append(card);

    const openedAt = Date.now();
    const guarded = () => Date.now() - openedAt < GUARD_MS;
    let settled = false, resolveFn;
    const promise = new Promise(r => { resolveFn = r; });

    function close(value) {
      if (settled) return;
      settled = true;
      document.removeEventListener('keydown', onDocKey, true);
      PTR_EVENTS.forEach(t => window.removeEventListener(t, onWinPtr, true));
      try { if (useDialog && overlay.open) overlay.close(); } catch { /* なにもしない */ }
      overlay.remove();
      current = null;
      try { if (prevFocus && prevFocus !== document.body && prevFocus.isConnected && typeof prevFocus.focus === 'function') prevFocus.focus({ preventScroll: true }); }
      catch { /* 戻せなくてもよい */ }
      resolveFn(kind === 'confirm' ? !!value : undefined);
    }
    const cancel = () => close(false);

    okBtn.addEventListener('click', e => { e.stopPropagation(); if (!guarded()) close(true); });
    cancelBtn?.addEventListener('click', e => { e.stopPropagation(); if (!guarded()) cancel(); });
    // 幕の外（カードの外）をタップしたらキャンセル
    overlay.addEventListener('click', e => { if (e.target === overlay && !guarded()) cancel(); });
    // <dialog> の Esc は cancel イベント。既定の閉じ方を止めて、こちらの close で閉じる
    overlay.addEventListener('cancel', e => { e.preventDefault(); cancel(); });
    overlay.addEventListener('animationend', () => overlay.classList.remove('is-opening'));

    // Esc・Tab（幕の中で回す）・後ろへのキーを止める。capture でアプリの keydown より先に受ける
    function onDocKey(e) {
      if (e.key === 'Escape' || e.key === 'Esc') { e.preventDefault(); e.stopPropagation(); cancel(); return; }
      if (e.key === 'Tab') {
        const items = [cancelBtn, okBtn].filter(Boolean);
        const i = items.indexOf(document.activeElement);
        e.preventDefault();
        const next = e.shiftKey ? (i <= 0 ? items.length - 1 : i - 1) : (i + 1) % items.length;
        items[next].focus();
        e.stopPropagation();
        return;
      }
      if (!overlay.contains(e.target)) { e.preventDefault(); e.stopPropagation(); return; }
      // Enter・Space はボタンの既定の動き（click）に任せる。開いた直後の分は click 側のガードで止まる
      if ((e.key === 'Enter' || e.key === ' ') && guarded()) e.preventDefault();
    }
    document.addEventListener('keydown', onDocKey, true);
    // 手書きのキャンバスなど、document の capture で pointer を受ける部品に、モーダル中の操作を渡さない。
    // window の capture で先に受けて伝わりを止める（click は別に作られるので、ボタンと幕のタップは今までどおり効く）
    function onWinPtr(e) { e.stopPropagation(); }
    PTR_EVENTS.forEach(t => window.addEventListener(t, onWinPtr, true));

    document.body.append(overlay);
    if (useDialog) {
      try { overlay.showModal(); }
      catch { overlay.setAttribute('open', ''); }
    }
    // 最初の focus は安全なほう（confirm はキャンセル、alert は OK）
    const first = cancelBtn || okBtn;
    try { first.focus({ preventScroll: true }); } catch { first.focus(); }
    // 開いた直後に仮想キーボードがもう一度出てきたときの念押し
    setTimeout(() => { if (!settled) { try { window.mathVirtualKeyboard?.hide?.(); } catch { /* なし */ } } }, 60);

    current = { promise, close };
    return promise;
  }

  window.AppModal = Object.freeze({
    confirm(message, opts) { return open('confirm', message, opts); },
    alert(message, opts) { return open('alert', message, opts); },
    isOpen() { return !!current; }
  });
})();
