/* D2-GEO 図形の角・おうぎ形：数学モデル → 問題文・正答・SVG・ヒント・解説 を同じデータから作る。
 * 正答は数学モデル（角度・半径などの整数）だけから求める。SVG の座標は描画と検査にだけ使い、正答の計算には使わない。
 * 乱数は seed 付きの mulberry32（Math.random・eval・Function は使わない）。 */
(function () {
  'use strict';
  const COURSE_ID = 'angle-geometry';
  const RNG_VERSION = 'mulberry32-v1';
  const SCHEMA_VERSION = 2;
  const MAX_RETRY = 50;
  const COVERAGE_REQUIRED_GROUPS = ['geo.vertical_parallel', 'geo.triangle', 'geo.circle_angle', 'geo.sector'];
  // 小類型タグ → 出題網羅のグループ（おうぎ形の弧と面積は geo.sector にまとめる）
  const TAG_GROUP = {
    'geo.vertical_parallel': 'geo.vertical_parallel',
    'geo.triangle': 'geo.triangle',
    'geo.polygon': 'geo.polygon',
    'geo.circle_angle': 'geo.circle_angle',
    'geo.sector_arc': 'geo.sector',
    'geo.sector_area': 'geo.sector',
    'geo.transfer': 'geo.transfer'
  };
  const PI_NOTE = 'ただし，円周率はπとする。';

  /* ---------- 乱数 ---------- */
  function fnv(s) { let h = 2166136261; for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619); return h >>> 0; }
  function mulberry32(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
  const int = (r, lo, hi) => lo + Math.floor(r() * (hi - lo + 1));
  const pick = (r, a) => a[Math.floor(r() * a.length)];
  function canonical(v) {
    if (Array.isArray(v)) return '[' + v.map(canonical).join(',') + ']';
    if (v && typeof v === 'object') return '{' + Object.keys(v).sort().map(k => JSON.stringify(k) + ':' + canonical(v[k])).join(',') + '}';
    return JSON.stringify(v);
  }

  /* ---------- 有理数（π の係数） ---------- */
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  function frac(n, d) { const g = gcd(n, d) || 1; return { n: n / g, d: d / g }; }
  function piLatex(f, piSym) { // 係数 f と π の記号（表示は \pi、採点は予約文字）
    const head = f.d === 1 ? (f.n === 1 ? '' : String(f.n)) : `\\frac{${f.n}}{${f.d}}`;
    return head + piSym;
  }
  const piText = f => (f.d === 1 ? (f.n === 1 ? '' : String(f.n)) : `${f.n}/${f.d}`) + 'π'; // 図・説明文用（分数は図に出さない）

  /* ---------- 幾何（SVG 座標。y は下向き。角度は数学の向き＝反時計回り・度） ---------- */
  const D2R = Math.PI / 180;
  const pt = (x, y) => ({ x, y });
  const polar = (c, r, deg) => pt(c.x + r * Math.cos(deg * D2R), c.y - r * Math.sin(deg * D2R));
  const mod360 = d => ((d % 360) + 360) % 360;
  const dirOf = (a, b) => mod360(Math.atan2(-(b.y - a.y), b.x - a.x) / D2R);
  const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
  const cot = deg => 1 / Math.tan(deg * D2R);
  // 点 P から方向 d1、点 Q から方向 d2 の2直線の交点
  function meet(P, d1, Q, d2) {
    const u = [Math.cos(d1 * D2R), -Math.sin(d1 * D2R)], v = [Math.cos(d2 * D2R), -Math.sin(d2 * D2R)];
    const den = u[0] * v[1] - u[1] * v[0];
    if (Math.abs(den) < 1e-9) return null;
    const t = ((Q.x - P.x) * v[1] - (Q.y - P.y) * v[0]) / den;
    return pt(P.x + t * u[0], P.y + t * u[1]);
  }
  // 頂点 V で、V→P1 と V→P2 のはさむ角（reflex なら 180° をこえる側）。{start, sweep}
  function wedge(V, P1, P2, reflex) {
    const d1 = dirOf(V, P1), d2 = dirOf(V, P2);
    let s = mod360(d2 - d1), start = d1;
    if ((!reflex && s > 180) || (reflex && s < 180)) { start = d2; s = 360 - s; }
    return { start, sweep: s };
  }

  /* ---------- 図の組み立てとラベルの配置 ---------- */
  const VIEW_W = 640, VIEW_H = 360;
  const LINE_GAP = 4;      // 文字と線の間隔（px）
  const LABEL_GAP = 5;     // 文字どうしの間隔（px。点の名前と角の値が近すぎて読み違えないように）
  const POINT_GAP = 24;    // 点どうしの距離（px）
  const DOT_R = 3.5;
  const FS_POINT = 20, FS_VALUE = 18;
  const CHORD_GAP = 20;    // 円の中心 O と、O を通らない線分との距離の下限（px）

  function textSize(text, fs) {
    let w = 0;
    for (const ch of String(text)) {
      if (ch === '°') w += 0.42 * fs;
      else if (ch === ' ') w += 0.3 * fs;
      else if (/[　-鿿]/.test(ch)) w += 1.0 * fs;
      else if (/[mw]/.test(ch)) w += 0.85 * fs;
      else w += 0.62 * fs;
    }
    return { w: w + 2, h: fs * 1.1 + 2 };
  }

  function newFig() { return { items: [], strokes: [], dots: [], labels: [], fails: [], center: null, checks: { onCircle: [], parallel: [], angles: [] } }; }
  function sampleArc(c, r, start, sweep) {
    const n = Math.max(4, Math.ceil(Math.abs(sweep) / 4)), out = [];
    for (let i = 0; i <= n; i++) out.push(polar(c, r, start + sweep * i / n));
    return out;
  }
  function addPolylineStrokes(fig, pts) { for (let i = 0; i + 1 < pts.length; i++) fig.strokes.push([pts[i], pts[i + 1]]); }
  function seg(fig, key, a, b, cls) { fig.items.push({ t: 'seg', key, a, b, cls: cls || '' }); fig.strokes.push([a, b]); }
  function circle(fig, key, c, r) { fig.items.push({ t: 'circle', key, c, r }); addPolylineStrokes(fig, sampleArc(c, r, 0, 360)); }
  function arc(fig, key, c, r, start, sweep) { fig.items.push({ t: 'arc', key, c, r, start, sweep }); addPolylineStrokes(fig, sampleArc(c, r, start, sweep)); }
  function dot(fig, name, p) { fig.items.push({ t: 'dot', key: 'pt:' + name, p }); fig.dots.push({ name, p }); }
  // 角の印。model は数学モデル上の角の大きさ（検査で座標から測った角と照合する）
  function angleMark(fig, key, V, P1, P2, model, opts) {
    opts = opts || {};
    const w = wedge(V, P1, P2, !!opts.reflex);
    const r = opts.r || (w.sweep < 40 ? 30 : w.sweep > 150 ? 18 : 22);
    fig.items.push({ t: 'amark', key, v: V, r, start: w.start, sweep: w.sweep });
    addPolylineStrokes(fig, sampleArc(V, r, w.start, w.sweep));
    fig.checks.angles.push({ key, measured: w.sweep, model });
    return { V, w, r };
  }
  // 平行の印（線の上の矢印「>」）。count 個
  function parallelMark(fig, key, a, b, x, count) {
    const d = dirOf(a, b), n = count || 1;
    for (let i = 0; i < n; i++) {
      const t = (x - a.x) / (b.x - a.x);
      const c = pt(a.x + (b.x - a.x) * t + (i - (n - 1) / 2) * 9 * Math.cos(d * D2R), a.y + (b.y - a.y) * t);
      const tip = polar(c, 6, d), l1 = polar(tip, 11, d + 150), l2 = polar(tip, 11, d - 150);
      fig.items.push({ t: 'poly', key, pts: [l1, tip, l2] });
      addPolylineStrokes(fig, [l1, tip, l2]);
    }
  }
  // 平行の印をそろえて付ける（全型共通）：2本の線の「途中」（x=150〜490）で、交わる点からいちばん離れた位置に「>」を1つずつ
  function parallelMarks(fig, L1, L2, crossXs) {
    let best = 320, bestD = -1;
    for (let x = 150; x <= 490; x += 10) {
      const d = Math.min(...crossXs.map(c => Math.abs(c - x)));
      if (d > bestD + 1e-9 || (Math.abs(d - bestD) < 1e-9 && Math.abs(x - 320) < Math.abs(best - 320))) { best = x; bestD = d; }
    }
    parallelMark(fig, 'par', L1[0], L1[1], best, 1); parallelMark(fig, 'par', L2[0], L2[1], best, 1);
  }
  // 等しい長さの印（辺の中点の短い線）
  function tick(fig, key, a, b) {
    const m = pt((a.x + b.x) / 2, (a.y + b.y) / 2), d = dirOf(a, b);
    const p1 = polar(m, 7, d + 90), p2 = polar(m, 7, d - 90);
    fig.items.push({ t: 'seg', key, a: p1, b: p2, cls: 'tick' }); fig.strokes.push([p1, p2]);
  }

  // 矩形と線分・点・矩形の距離
  function rectOf(c, sz) { return { x0: c.x - sz.w / 2, y0: c.y - sz.h / 2, x1: c.x + sz.w / 2, y1: c.y + sz.h / 2 }; }
  function ptRect(p, R) { const dx = Math.max(R.x0 - p.x, 0, p.x - R.x1), dy = Math.max(R.y0 - p.y, 0, p.y - R.y1); return Math.hypot(dx, dy); }
  function ptSeg(p, a, b) {
    const vx = b.x - a.x, vy = b.y - a.y, L = vx * vx + vy * vy;
    let t = L ? ((p.x - a.x) * vx + (p.y - a.y) * vy) / L : 0; t = Math.max(0, Math.min(1, t));
    return Math.hypot(p.x - a.x - t * vx, p.y - a.y - t * vy);
  }
  function segsCross(p1, p2, p3, p4) {
    const o = (a, b, c) => (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
    const d1 = o(p3, p4, p1), d2 = o(p3, p4, p2), d3 = o(p1, p2, p3), d4 = o(p1, p2, p4);
    return ((d1 > 0) !== (d2 > 0)) && ((d3 > 0) !== (d4 > 0));
  }
  function rectSeg(R, a, b) {
    if (ptRect(a, R) === 0 || ptRect(b, R) === 0) return 0;
    const c = [pt(R.x0, R.y0), pt(R.x1, R.y0), pt(R.x1, R.y1), pt(R.x0, R.y1)];
    for (let i = 0; i < 4; i++) if (segsCross(a, b, c[i], c[(i + 1) % 4])) return 0;
    return Math.min(ptRect(a, R), ptRect(b, R), ...c.map(q => ptSeg(q, a, b)));
  }
  const rectsOverlap = (A, B, gap) => !(A.x1 + gap <= B.x0 || B.x1 + gap <= A.x0 || A.y1 + gap <= B.y0 || B.y1 + gap <= A.y0);
  const NAME_VALUE_GAP = 8; // 点の名前と、角・長さの値の間隔（どの点の値か読み違えないように広めに）
  const isName = key => /^lb:/.test(key);
  function labelGap(k1, k2) { return isName(k1) !== isName(k2) ? NAME_VALUE_GAP : LABEL_GAP; }
  function fits(fig, R, key) {
    if (R.x0 < 3 || R.y0 < 3 || R.x1 > VIEW_W - 3 || R.y1 > VIEW_H - 3) return false;
    for (const s of fig.strokes) if (rectSeg(R, s[0], s[1]) < LINE_GAP) return false;
    for (const d of fig.dots) if (ptRect(d.p, R) < LINE_GAP + DOT_R) return false;
    for (const l of fig.labels) if (rectsOverlap(R, l.rect, labelGap(key || '', l.key))) return false;
    return true;
  }
  function placeLabel(fig, key, text, fs, cands, opts) {
    const sz = textSize(text, fs);
    for (const c of cands(sz)) {
      const R = rectOf(c, sz);
      if (opts && opts.accept && !opts.accept(c)) continue;
      if (fits(fig, R, key)) {
        const lab = { key, text, fs, x: c.x, y: c.y, rect: R, italic: !!(opts && opts.italic), cls: (opts && opts.cls) || '', aux: (opts && opts.aux) || '' };
        fig.labels.push(lab);
        return lab;
      }
    }
    fig.fails.push(key);
    return null;
  }
  // 方向 u に、矩形の端が距離 d になる中心
  function along(P, deg, d, sz) {
    const ux = Math.cos(deg * D2R), uy = -Math.sin(deg * D2R);
    const ext = Math.abs(ux) * sz.w / 2 + Math.abs(uy) * sz.h / 2;
    return pt(P.x + ux * (d + ext), P.y + uy * (d + ext));
  }
  // 角の大きさの文字：かならず角の内側（2辺の間）に置く。二等分線の上で、印の外側から順に探す
  // どの角の文字かが分かるように、文字の中心は「その頂点から 100px 以内」で「ほかのどの点よりその頂点に近い」こと。
  // 置けないとき（角が小さすぎる・ほかの線が近い）は図を作り直す（＝小さすぎる角は出ない）。
  const ANGLE_LABEL_MAX = 100;
  function angleLabel(fig, key, mark, text, opts) {
    const mid = mark.w.start + mark.w.sweep / 2, half = Math.min(mark.w.sweep, 170) / 2;
    const accept = c => {
      const dv = dist(c, mark.V);
      if (dv > ANGLE_LABEL_MAX) return false;
      for (const d of fig.dots) if (dist(d.p, mark.V) > 1 && dist(c, d.p) <= dv) return false;
      return inWedge(mark, c);
    };
    const lab = placeLabel(fig, key, text, FS_VALUE, sz => {
      // 文字の中心を、頂点からの距離 d・方向で決める（中心が2辺から 半対角線＋間隔 だけ離れる距離から始める）
      const out = [], diag = Math.hypot(sz.w, sz.h) / 2;
      const dmin = Math.max(mark.r + 4 + Math.min(sz.w, sz.h) / 2, (diag + LINE_GAP + 1) / Math.sin(half * D2R));
      const offs = [0, -0.15, 0.15, -0.28, 0.28];
      for (let d = dmin * 0.8; d < dmin + 60; d += 3) for (const o of offs) out.push(polar(mark.V, d, mid + o * mark.w.sweep));
      return out;
    }, Object.assign({}, opts, { accept }));
    if (lab) lab.angle = { v: mark.V, start: mark.w.start, sweep: mark.w.sweep };
    return lab;
  }
  // 点 c が、角の印の2辺の間（角の内側）にあるか
  function inWedge(mark, c) {
    const rel = mod360(dirOf(mark.V, c) - mark.w.start);
    return rel > 0.5 && rel < mark.w.sweep - 0.5;
  }
  // 点の名前：外向きの方向から順に、まわり16方向を探す
  function pointLabel(fig, name, p, prefer, opts) {
    return placeLabel(fig, 'lb:' + name, name, FS_POINT, sz => {
      const out = [];
      for (const d of [6, 9, 13]) for (let k = 0; k < 16; k++) {
        const s = (k % 2 ? 1 : -1) * Math.ceil(k / 2) * 22.5;
        out.push(along(p, prefer + s, d, sz));
      }
      return out;
    }, opts);
  }
  // 線分の横に置く文字（長さなど）
  function sideLabel(fig, key, a, b, text, preferSide) {
    const d = dirOf(a, b);
    return placeLabel(fig, key, text, FS_VALUE, sz => {
      const out = [];
      for (const t of [0.5, 0.42, 0.58, 0.34, 0.66, 0.26, 0.74]) for (const side of [preferSide || 1, -(preferSide || 1)]) for (const off of [5, 9, 14]) {
        const m = pt(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t);
        out.push(along(m, d + 90 * side, off, sz));
      }
      return out;
    });
  }
  // 直線の名前（ℓ・m）：端の近く
  function lineLabel(fig, key, a, b, text) {
    return placeLabel(fig, key, text, FS_POINT, sz => {
      const out = [];
      for (const end of [b, a]) {
        const d = end === b ? dirOf(a, b) : dirOf(b, a);
        out.push(along(end, d, 6, sz), along(end, d + 90, 6, sz), along(end, d - 90, 6, sz));
        for (const back of [20, 40, 60]) { const e = polar(end, back, d + 180); out.push(along(e, d + 90, 7, sz), along(e, d - 90, 7, sz)); }
      }
      return out;
    }, { italic: true });
  }
  function figOk(fig) {
    if (fig.fails.length) return false;
    for (let i = 0; i < fig.dots.length; i++) for (let j = i + 1; j < fig.dots.length; j++) if (dist(fig.dots[i].p, fig.dots[j].p) < POINT_GAP) return false;
    for (const s of fig.strokes) for (const p of s) if (p.x < 0 || p.y < 0 || p.x > VIEW_W || p.y > VIEW_H) return false;
    for (const a of fig.checks.angles) if (Math.abs(a.measured - a.model) > 0.01) return false;
    // 中心 O のすぐ近く（ちょうど O を通る場合も）を通る弦は、O を通る線に見えて紛らわしい。
    // O から出る半径（端が O）と、直径として描いた線だけは除く
    if (fig.center) for (const it of fig.items) if (it.t === 'seg' && it.cls !== 'tick' && !it.diameter) {
      if (dist(it.a, fig.center) < 0.5 || dist(it.b, fig.center) < 0.5) continue;
      if (ptSeg(fig.center, it.a, it.b) < CHORD_GAP) return false;
    }
    return true;
  }
  // 部品の名前の安全な書き出し
  const escXml = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const f1 = v => Math.round(v * 10) / 10;
  function arcPath(c, r, start, sweep) {
    const p0 = polar(c, r, start), p1 = polar(c, r, start + sweep);
    return `M${f1(p0.x)} ${f1(p0.y)}A${f1(r)} ${f1(r)} 0 ${sweep > 180 ? 1 : 0} 0 ${f1(p1.x)} ${f1(p1.y)}`;
  }
  // 図の SVG。hl は強調する部品の key の集合（強調は太さ＋破線＋色。色だけに頼らない）
  function toSvg(diagram, hl, idBase) {
    const H = new Set(hl || []), id = idBase || 'fig';
    const c = k => (H.has(k) ? ' hl' : '');
    const parts = [];
    for (const it of diagram.items) {
      if (it.aux && !H.has(it.aux)) continue; // 補助線（ヒントで出す）は強調するときだけ描く
      if (it.t === 'seg') parts.push(`<line class="ln ${it.cls}${c(it.key)}" data-k="${escXml(it.key)}" x1="${f1(it.a.x)}" y1="${f1(it.a.y)}" x2="${f1(it.b.x)}" y2="${f1(it.b.y)}"/>`);
      else if (it.t === 'circle') parts.push(`<circle class="ln${c(it.key)}" data-k="${escXml(it.key)}" cx="${f1(it.c.x)}" cy="${f1(it.c.y)}" r="${f1(it.r)}" fill="none"/>`);
      else if (it.t === 'arc') parts.push(`<path class="ln${c(it.key)}" data-k="${escXml(it.key)}" d="${arcPath(it.c, it.r, it.start, it.sweep)}" fill="none"/>`);
      else if (it.t === 'amark') parts.push(`<path class="amark${c(it.key)}" data-k="${escXml(it.key)}" d="${arcPath(it.v, it.r, it.start, it.sweep)}" fill="none"/>`);
      else if (it.t === 'poly') parts.push(`<polyline class="ln mark${c(it.key)}" points="${it.pts.map(p => f1(p.x) + ',' + f1(p.y)).join(' ')}" fill="none"/>`);
      else if (it.t === 'dot') parts.push(`<circle class="dot" cx="${f1(it.p.x)}" cy="${f1(it.p.y)}" r="${DOT_R}"/>`);
    }
    for (const l of diagram.labels) {
      if (l.aux && !H.has(l.aux)) continue;
      const body = l.italic ? `<tspan font-style="italic">${escXml(l.text)}</tspan>` : escXml(l.text).replace(/^x$/, '<tspan font-style="italic">x</tspan>');
      parts.push(`<text class="lb ${l.cls}${c(l.key)}" x="${f1(l.x)}" y="${f1(l.y)}" font-size="${l.fs}" text-anchor="middle" dominant-baseline="central">${body}</text>`);
    }
    return `<svg class="fig" viewBox="0 0 ${VIEW_W} ${VIEW_H}" preserveAspectRatio="xMidYMid meet" role="img" aria-labelledby="${id}-t ${id}-d"><title id="${id}-t">${escXml(diagram.title)}</title><desc id="${id}-d">${escXml(diagram.desc)}</desc>${parts.join('')}</svg>`;
  }
  // 図を描画用の素のデータにする（関数・検査用の線は持たない）
  function exportFig(fig, title, desc) {
    return { items: fig.items, labels: fig.labels.map(l => ({ key: l.key, text: l.text, fs: l.fs, x: l.x, y: l.y, rect: l.rect, italic: l.italic, cls: l.cls, aux: l.aux, angle: l.angle || null })), dots: fig.dots, strokes: fig.strokes, checks: fig.checks, center: fig.center, title, desc };
  }

  /* ---------- 問題の組み立て ---------- */
  const M = s => `\\(${s}\\)`;
  const ang = n => `${n}^\\circ`;
  const X = '<i>x</i>';
  const LM = '<i>ℓ</i> と <i>m</i>'; // 直線の名前は、図と同じく斜体
  // answer: { kind:'angle'|'length'|'radius'|'area', value:整数（角・半径）または {n,d}（π の係数） }
  function answerOf(kind, value) {
    if (kind === 'angle') return { kind, unit: '°', unitLatex: '^\\circ', latex: String(value), canonicalValue: { n: value, d: 1, pi: false } };
    if (kind === 'radius') return { kind, unit: 'cm', unitLatex: '\\text{ cm}', latex: String(value), canonicalValue: { n: value, d: 1, pi: false } };
    // 弧の長さ・面積（π の係数）
    return { kind, unit: kind === 'area' ? 'cm²' : 'cm', unitLatex: kind === 'area' ? '\\text{ cm}^2' : '\\text{ cm}', latex: piLatex(value, '\\pi'), coef: value, canonicalValue: { n: value.n, d: value.d, pi: true } };
  }
  const EVIDENCE = {
    'geo.vertical_parallel': ['H30'], 'geo.circle_angle': ['R02', 'R04', 'R05', 'R06'], 'geo.sector_area': ['R03'],
    'geo.triangle': [], 'geo.polygon': [], 'geo.sector_arc': [], 'geo.transfer': []
  };
  function makeQ(tpl, params, o) {
    const ans = o.answer;
    // 正答と同じ値になる見立ては外す（例：90° のときの 180-90）。値の重なる見立ても1つにする
    const coreAns = ans.latex.replace(/\\pi/g, 'w'), seen = new Set();
    o.matchers = o.matchers.filter(m => { if (m.value === coreAns || seen.has(m.value) || /^-/.test(m.value) || m.value === '0') return false; seen.add(m.value); return true; });
    const answerHtml = ans.kind === 'angle' ? M(ang(ans.latex)) : M(ans.latex + ans.unitLatex);
    return {
      templateId: tpl.id, courseId: COURSE_ID, subskillTag: tpl.tag, group: TAG_GROUP[tpl.tag], difficulty: tpl.diff,
      generatedParams: params, fingerprint: tpl.id + ':' + canonical(params),
      promptParts: o.promptParts, prompt: o.promptParts.map(p => (p.type === 'html' ? p.value : escXml(p.value))).join(''),
      diagramModel: o.model, diagram: o.diagram,
      answerSpec: { kind: ans.canonicalValue.pi ? 'term' : 'rational', canonicalValue: ans.canonicalValue, unit: ans.unit, formPolicy: { requireReducedFraction: true, numericEquivalence: true } },
      answerKind: ans.kind, answerLatex: ans.latex, unit: ans.unit, answer: answerHtml,
      eligibleForD2Mix: EVIDENCE[tpl.tag].length > 0, evidenceYears: EVIDENCE[tpl.tag],
      misconceptionCodes: Array.from(new Set(o.matchers.map(m => m.code))),
      diagnosticMatchers: o.matchers, generalPoint: o.point,
      hints: [o.hints[0].html, o.hints[1].html, o.solution], hintHighlights: [o.hints[0].hl || [], o.hints[1].hl || [], o.solutionHl || []],
      solution: o.solution, workedSolution: o.solution,
      generatorConstraints: o.constraints || [], provenance: { rngVersion: RNG_VERSION, origin: 'original', note: '沖縄県入試の出題構造だけを参考にした独自生成' }
    };
  }
  // 誤答の見立て：値が一致したら code とひとことを出す
  const matcher = (code, value, message, hl) => ({ code, value: String(value), message, hl: hl || [] });
  const angM = (code, v, msg, hl) => matcher(code, v, msg, hl);

  /* ===== 対頂角・平行線（基本） ===== */
  const POS_NAME = ['右上', '左上', '左下', '右下'];
  const T_VP_BASIC = {
    id: 'vp-basic', tag: 'geo.vertical_parallel', diff: 1,
    safe: { phi: 62, rel: 'corresponding', gAt: 'P', gi: 0, xAt: 'Q', xi: 0, mx: 320 },
    gen(r) {
      const phi = r() < 0.5 ? int(r, 40, 75) : int(r, 105, 140);
      const rel = pick(r, ['vertical', 'corresponding', 'alternate', 'cointerior']);
      let gAt = 'P', xAt = 'Q', gi, xi;
      if (rel === 'vertical') { gAt = xAt = pick(r, ['P', 'Q']); gi = int(r, 0, 3); xi = (gi + 2) % 4; }
      else if (rel === 'corresponding') { gi = xi = int(r, 0, 3); }
      else { const pair = pick(r, rel === 'alternate' ? [[2, 0], [3, 1]] : [[2, 1], [3, 0]]); gi = pair[0]; xi = pair[1]; }
      if (rel !== 'vertical' && r() < 0.5) { [gAt, xAt] = [xAt, gAt]; if (rel !== 'corresponding') [gi, xi] = [xi, gi]; }
      return { phi, rel, gAt, gi, xAt, xi, mx: int(r, 270, 370) };
    },
    build(p) {
      const size = k => (k % 2 === 0 ? p.phi : 180 - p.phi);
      const given = size(p.gi), x = size(p.xi); // 正答は数学モデル（角の位置と φ）だけから
      const yl = 110, ym = 250, h = (ym - yl) / 2;
      const P = pt(p.mx + h * cot(p.phi), yl), Q = pt(p.mx - h * cot(p.phi), ym);
      const sinp = Math.sin(p.phi * D2R), ext = Math.min(95, 88 / sinp);
      const T1 = polar(P, ext, p.phi), T2 = polar(Q, ext, p.phi + 180);
      const fig = newFig();
      const L1 = [pt(50, yl), pt(570, yl)], L2 = [pt(50, ym), pt(570, ym)];
      seg(fig, 'l', L1[0], L1[1]); seg(fig, 'm', L2[0], L2[1]); seg(fig, 'n', T1, T2);
      fig.checks.parallel.push([L1, L2]);
      parallelMarks(fig, L1, L2, [P.x, Q.x, T1.x, T2.x]);
      const ray = (V, k) => polar(V, 60, [0, p.phi, 180, p.phi + 180][k]);
      const pos = (at, k) => { const V = at === 'P' ? P : Q; return [V, ray(V, k), ray(V, (k + 1) % 4)]; };
      const g = pos(p.gAt, p.gi), xx = pos(p.xAt, p.xi);
      const mg = angleMark(fig, 'ang:g', g[0], g[1], g[2], given), mxk = angleMark(fig, 'ang:x', xx[0], xx[1], xx[2], x);
      angleLabel(fig, 'lab:g', mg, `${given}°`);
      angleLabel(fig, 'lab:x', mxk, 'x', { italic: true });
      lineLabel(fig, 'lab:l', L1[0], L1[1], 'ℓ'); lineLabel(fig, 'lab:m', L2[0], L2[1], 'm');
      if (!figOk(fig)) return null;
      const relName = { vertical: '対頂角', corresponding: '同位角', alternate: '錯角', cointerior: '同じ側の内角' }[p.rel];
      const equal = p.rel !== 'cointerior';
      const hl = ['ang:g', 'ang:x'];
      const hints = [
        { html: `${given}° の角と ∠${X} は、どんな位置関係にあるかな？（対頂角・同位角・錯角のどれか、またはどれでもないか）`, hl },
        { html: equal ? `2つの角は<strong>${relName}</strong>です。${p.rel === 'vertical' ? '対頂角' : '平行線の' + relName}の大きさにはどんな関係があったかな？` : `2つの角は、平行線の<strong>${relName}</strong>（同側内角）です。平行線の同位角と一直線の角（180°）を組み合わせて考えよう：${M(`\\angle x+${given}^\\circ=?`)}`, hl }
      ];
      const why = equal ? `${p.rel === 'vertical' ? '対頂角は等しい' : `${LM} は平行なので、${relName}は等しい`}` : `${LM} は平行なので、同位角は等しい。さらに一直線の角は 180° なので、同じ側の内角の和は 180°`;
      const solution = `${why}。<br>${equal ? M(`\\angle x=${ang(given)}`) : M(`\\angle x=180^\\circ-${ang(given)}=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-RELATION', equal ? 180 - given : given, equal ? `${relName}は等しくなる角です。180° からひく角（となり合う角）と取り違えていないかな。` : '同じ側の内角は等しくなりません。合わせて 180° になる関係です。', hl)];
      return {
        model: { type: 'parallel-transversal', phi: p.phi, given: { at: p.gAt, pos: p.gi, value: given }, unknown: { at: p.xAt, pos: p.xi }, relation: p.rel },
        diagram: exportFig(fig, '平行な2直線ℓ、mと、それに交わる直線の図', `直線ℓとmは平行で、矢印の印が付いている。交わる直線との交点の${POS_NAME[p.gi]}に${given}°、${p.gAt === p.xAt ? '同じ交点' : 'もう一方の交点'}の${POS_NAME[p.xi]}に角xの印がある。`),
        promptParts: [{ type: 'html', value: `下の図で、直線 ${LM} は平行です。` }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '図の見た目ではなく、「平行」「対頂角」などの条件から等しい角・180° になる角を見つけよう。',
        constraints: ['40≤φ≤75 または 105≤φ≤140（直角に近い角は見た目で決まってしまうので使わない）']
      };
    }
  };

  /* ===== 平行線の間の折れ線（くの字） ===== */
  const T_VP_ZIGZAG = {
    id: 'vp-zigzag', tag: 'geo.vertical_parallel', diff: 2,
    safe: { a: 38, b: 44, variant: 'sum', yr: 180, xr: 440 },
    gen(r) {
      let a, b; do { a = int(r, 22, 60); b = int(r, 22, 60); } while (a + b < 55 || a + b > 110 || a === b); // 同じ値だとヒントの式が答えに見える
      return { a, b, variant: pick(r, ['sum', 'part']), yr: int(r, 150, 210), xr: int(r, 400, 480) };
    },
    build(p) {
      const c = p.a + p.b; // 折れ線の角＝両側の錯角の和
      const yl = 80, ym = 280;
      const R = pt(p.xr, p.yr), P = pt(p.xr - (p.yr - yl) * cot(p.a), yl), Q = pt(p.xr - (ym - p.yr) * cot(p.b), ym);
      if (P.x < 90 || Q.x < 90) return null;
      const fig = newFig();
      const L1 = [pt(44, yl), pt(600, yl)], L2 = [pt(44, ym), pt(600, ym)];
      seg(fig, 'l', L1[0], L1[1]); seg(fig, 'm', L2[0], L2[1]); seg(fig, 'PR', P, R); seg(fig, 'QR', Q, R);
      fig.checks.parallel.push([L1, L2]);
      parallelMarks(fig, L1, L2, [P.x, Q.x, R.x]);
      const ma = angleMark(fig, 'ang:a', P, pt(600, yl), R, p.a), mb = angleMark(fig, 'ang:b', Q, pt(600, ym), R, p.b), mc = angleMark(fig, 'ang:c', R, P, Q, c);
      const sum = p.variant === 'sum', x = sum ? c : p.b;
      angleLabel(fig, 'lab:a', ma, `${p.a}°`);
      if (sum) { angleLabel(fig, 'lab:b', mb, `${p.b}°`); angleLabel(fig, 'lab:c', mc, 'x', { italic: true }); }
      else { angleLabel(fig, 'lab:b', mb, 'x', { italic: true }); angleLabel(fig, 'lab:c', mc, `${c}°`); }
      lineLabel(fig, 'lab:l', L1[0], L1[1], 'ℓ'); lineLabel(fig, 'lab:m', L2[0], L2[1], 'm');
      if (!figOk(fig)) return null;
      const hl = ['ang:a', 'ang:b', 'ang:c'];
      const hints = [
        { html: `折れ曲がった点を通って、${LM} に平行な直線を1本ひくと、どんな角が見つかるかな？`, hl: ['ang:c'] },
        { html: `折れ曲がった点の角は、平行線の錯角を使って2つに分けられます。${sum ? M(`\\angle x=${ang(p.a)}+${ang(p.b)}`) + ' の形になるよ。' : M(`${ang(c)}=${ang(p.a)}+\\angle x`) + ' の形になるよ。'}`, hl }
      ];
      const solution = `折れ曲がった点を通り <i>ℓ</i>、<i>m</i> に平行な直線をひくと、錯角が等しいので、折れ曲がった点の角は ${p.a}° と ${sum ? p.b + '°' : '∠' + X} に分かれます。<br>${sum ? M(`\\angle x=${ang(p.a)}+${ang(p.b)}=${ang(x)}`) : M(`\\angle x=${ang(c)}-${ang(p.a)}=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = sum
        ? [angM('GEO-SUM', 180 - c, '一直線（180°）からひく関係ではありません。平行線をひいて錯角を2つ見つけよう。', hl), angM('GEO-RELATION', Math.abs(p.a - p.b), '2つの角の差ではなく、錯角を2つ合わせた角です。', hl)]
        : [angM('GEO-SUM', c + p.a, '折れ曲がった点の角は、2つの錯角の「和」です。ひき算で求める角はどれかな。', hl), angM('GEO-RELATION', 180 - c, '一直線（180°）からひく関係ではありません。', hl)];
      return {
        model: { type: 'parallel-zigzag', a: p.a, b: p.b, bend: c, unknown: sum ? 'bend' : 'b' },
        diagram: exportFig(fig, '平行な2直線ℓ、mの間に折れ線がある図', `ℓとmは平行。上の直線との間の角は${p.a}°、${sum ? `下の直線との間の角は${p.b}°、折れ曲がった点の角がx` : `下の直線との間の角がx、折れ曲がった点の角は${c}°`}。`),
        promptParts: [{ type: 'html', value: `下の図で、直線 ${LM} は平行です。` }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '折れ曲がった点を通る平行線をひいて、錯角を2つ見つけよう。',
        constraints: ['22≤a,b≤60、55≤a+b≤110']
      };
    }
  };

  /* ===== 三角形の内角・外角 ===== */
  function triangleOnBase(alpha, beta, maxW, maxH, extraRight) {
    const h1 = Math.sin(alpha * D2R) * Math.sin(beta * D2R) / Math.sin((alpha + beta) * D2R);
    const L = Math.min(maxW, maxH / h1);
    const cx = L * Math.sin(beta * D2R) * Math.cos(alpha * D2R) / Math.sin((alpha + beta) * D2R); // A からの C の x
    const minx = Math.min(0, cx), maxx = Math.max(L + (extraRight || 0), cx);
    const x0 = VIEW_W / 2 - (minx + maxx) / 2, yb = 300;
    const A = pt(x0, yb), B = pt(x0 + L, yb);
    const C = meet(A, alpha, B, 180 - beta);
    return { A, B, C, L };
  }
  const T_TRI_SUM = {
    id: 'tri-sum', tag: 'geo.triangle', diff: 1,
    safe: { variant: 'interior', a: 64, b: 52 },
    gen(r) {
      const variant = pick(r, ['interior', 'exterior']);
      const a = int(r, 35, 95);
      if (variant === 'interior') return { variant, a, b: int(r, 35, Math.min(95, 150 - a)) };
      return { variant, a, b: int(r, Math.max(30, 70 - a), Math.min(95, 150 - a)) }; // b は ∠C
    },
    build(p) {
      const interior = p.variant === 'interior';
      const angA = p.a, angB = interior ? p.b : 180 - p.a - p.b, angC = interior ? 180 - p.a - p.b : p.b;
      if (angB < 30 || angC < 30) return null;
      const x = interior ? angC : p.a + p.b; // 外角＝となり合わない2つの内角の和
      const t = triangleOnBase(angA, angB, 360, 230, interior ? 0 : 100);
      const { A, B, C } = t;
      const fig = newFig();
      const D = pt(B.x + 100, B.y);
      seg(fig, 'AB', A, interior ? B : D); seg(fig, 'BC', B, C); seg(fig, 'CA', C, A);
      for (const [n, P] of [['A', A], ['B', B], ['C', C]].concat(interior ? [] : [['D', D]])) dot(fig, n, P);
      const mA = angleMark(fig, 'ang:A', A, B, C, angA);
      let labs;
      if (interior) {
        const mB = angleMark(fig, 'ang:B', B, C, A, angB), mC = angleMark(fig, 'ang:C', C, A, B, angC);
        labs = [[mA, `${angA}°`, 'lab:A'], [mB, `${angB}°`, 'lab:B'], [mC, 'x', 'lab:C']];
      } else {
        const mC = angleMark(fig, 'ang:C', C, A, B, angC), mX = angleMark(fig, 'ang:x', B, D, C, 180 - angB);
        labs = [[mA, `${angA}°`, 'lab:A'], [mC, `${angC}°`, 'lab:C'], [mX, 'x', 'lab:x']];
      }
      for (const [m, s, k] of labs) angleLabel(fig, k, m, s, s === 'x' ? { italic: true } : null);
      const G = pt((A.x + B.x + C.x) / 3, (A.y + B.y + C.y) / 3);
      for (const [n, P] of [['A', A], ['B', B], ['C', C]]) pointLabel(fig, n, P, dirOf(G, P));
      if (!interior) pointLabel(fig, 'D', D, 270);
      if (!figOk(fig)) return null;
      const hl = interior ? ['ang:A', 'ang:B', 'ang:C'] : ['ang:A', 'ang:C', 'ang:x'];
      const hints = interior
        ? [{ html: '三角形の3つの内角の和は何度だったかな？', hl }, { html: `${M(`${ang(angA)}+${ang(angB)}+\\angle x=180^\\circ`)} を使おう。`, hl }]
        : [{ html: `∠${X} は、三角形ABCのどの角の「外角」かな？ 外角ととなり合わない2つの内角には、どんな関係があったかな？`, hl }, { html: `三角形の外角は、そのとなりにない2つの内角の和に等しい：${M(`\\angle x=${ang(angA)}+${ang(angC)}`)}`, hl }];
      const solution = interior
        ? `三角形の内角の和は 180° なので、<br>${M(`\\angle x=180^\\circ-(${ang(angA)}+${ang(angB)})=${ang(x)}`)}<br>答え：${M(ang(x))}`
        : `∠${X} は∠ABC の外角です。三角形の外角は、となりにない2つの内角の和に等しいので、<br>${M(`\\angle x=${ang(angA)}+${ang(angC)}=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = interior
        ? [angM('GEO-SUM', 180 - angA, '内角の和 180° から、分かっている2つの角を両方ひこう。', hl), angM('GEO-SUM', 360 - angA - angB, '三角形の内角の和は 360° ではなく 180° です。', hl)]
        : [angM('GEO-SUM', angB, 'それは三角形の内角∠ABCです。∠x は辺 AB を延長した外側の角です。', hl), angM('GEO-SUM', 180 - angA, '外角は、となりにない2つの内角の和です。', hl)];
      return {
        model: { type: 'triangle', variant: p.variant, A: angA, B: angB, C: angC },
        diagram: exportFig(fig, interior ? '三角形ABCの図' : '三角形ABCと、辺ABを延長した図', interior ? `∠Aは${angA}°、∠Bは${angB}°、∠Cがx。` : `∠Aは${angA}°、∠Cは${angC}°。辺ABをBの方に延長した点をDとし、∠CBDがx。`),
        promptParts: [{ type: 'text', value: interior ? '下の図の三角形ABCで、' : '下の図は、三角形ABCの辺ABを延長して点Dをとったものです。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: interior ? '三角形の内角の和は 180° です。' : '三角形の外角は、となりにない2つの内角の和です。',
        constraints: ['どの内角も30°以上']
      };
    }
  };

  /* ===== 二等辺三角形 ===== */
  const T_TRI_ISO = {
    id: 'tri-isosceles', tag: 'geo.triangle', diff: 2,
    safe: { variant: 'base', v: 40 },
    gen(r) {
      const variant = pick(r, ['base', 'apex']);
      if (variant === 'base') { let v; do { v = 2 * int(r, 15, 65); } while (v === 60); return { variant, v }; }
      let v; do { v = int(r, 35, 75); } while (v === 60); return { variant, v };
    },
    build(p) {
      const apex = p.variant === 'base' ? p.v : 180 - 2 * p.v, base = (180 - apex) / 2;
      const x = p.variant === 'base' ? base : apex;
      const w = Math.min(170, 220 / Math.tan(base * D2R)), h = w * Math.tan(base * D2R);
      const B = pt(320 - w, 300), C = pt(320 + w, 300), A = pt(320, 300 - h);
      const fig = newFig();
      seg(fig, 'AB', A, B); seg(fig, 'AC', A, C); seg(fig, 'BC', B, C);
      tick(fig, 'tAB', A, B); tick(fig, 'tAC', A, C);
      for (const [n, P] of [['A', A], ['B', B], ['C', C]]) dot(fig, n, P);
      const mA = angleMark(fig, 'ang:A', A, B, C, apex), mB = angleMark(fig, 'ang:B', B, C, A, base);
      if (p.variant === 'base') { angleLabel(fig, 'lab:A', mA, `${apex}°`); angleLabel(fig, 'lab:B', mB, 'x', { italic: true }); }
      else { angleLabel(fig, 'lab:B', mB, `${base}°`); angleLabel(fig, 'lab:A', mA, 'x', { italic: true }); }
      pointLabel(fig, 'A', A, 90); pointLabel(fig, 'B', B, 225); pointLabel(fig, 'C', C, 315);
      if (!figOk(fig)) return null;
      const hl = ['tAB', 'tAC', 'ang:A', 'ang:B'];
      const hints = [
        { html: 'AB=AC の二等辺三角形では、どの2つの角が等しくなるかな？', hl: ['tAB', 'tAC'] },
        p.variant === 'base'
          ? { html: `底角 ∠B と ∠C は等しいので、${M(`${ang(apex)}+\\angle x+\\angle x=180^\\circ`)} です。`, hl }
          : { html: `底角 ∠B と ∠C はどちらも ${base}° です。${M(`\\angle x+${ang(base)}+${ang(base)}=180^\\circ`)} を使おう。`, hl }
      ];
      const solution = p.variant === 'base'
        ? `AB=AC なので、底角 ∠B=∠C です。<br>${M(`\\angle x=(180^\\circ-${ang(apex)})\\div2=${ang(x)}`)}<br>答え：${M(ang(x))}`
        : `AB=AC なので、∠C=∠B=${base}° です。<br>${M(`\\angle x=180^\\circ-${ang(base)}\\times2=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = p.variant === 'base'
        ? [angM('GEO-SUM', 180 - apex, '底角は2つあります。180° からひいた残りを2つに分けよう。', hl)]
        : [angM('GEO-ISOSCELES', 180 - base, 'AB=AC なので、∠C も ∠B と同じ大きさです。底角を2つともひこう。', hl), angM('GEO-ISOSCELES', 90 - base, '∠C も ∠B と同じ大きさです。', hl)];
      return {
        model: { type: 'isosceles', apex, base, unknown: p.variant === 'base' ? 'B' : 'A' },
        diagram: exportFig(fig, '二等辺三角形ABCの図', `辺ABと辺ACに同じ長さの印がある。${p.variant === 'base' ? `∠Aは${apex}°、∠Bがx` : `∠Bは${base}°、∠Aがx`}。`),
        promptParts: [{ type: 'text', value: '下の図で、三角形ABCは AB=AC の二等辺三角形です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '二等辺三角形の2つの底角は等しい。',
        constraints: ['正三角形（60°）にならない']
      };
    }
  };

  /* ===== 多角形 ===== */
  const T_POLY_REG = {
    id: 'poly-regular', tag: 'geo.polygon', diff: 2,
    safe: { n: 6, variant: 'interior' },
    gen(r) { return { n: pick(r, [5, 6, 8, 9, 10, 12]), variant: pick(r, ['interior', 'exterior']) }; },
    build(p) {
      const n = p.n, ext = 360 / n, inner = 180 - ext; // 正n角形：外角の和 360°
      const x = p.variant === 'interior' ? inner : ext;
      const O = pt(320, 178), R = 138;
      const V = []; for (let k = 0; k < n; k++) V.push(polar(O, R, -90 - 180 / n + k * ext));
      const fig = newFig();
      for (let k = 0; k < n; k++) seg(fig, 'side' + k, V[k], V[(k + 1) % n]);
      for (let k = 0; k < n; k++) fig.checks.onCircle.push({ c: O, r: R, p: V[k] });
      let mk;
      if (p.variant === 'interior') mk = angleMark(fig, 'ang:x', V[0], V[n - 1], V[1], inner);
      else {
        const E = polar(V[0], 90, dirOf(V[1], V[0]));
        seg(fig, 'ext', V[0], E, 'dash');
        mk = angleMark(fig, 'ang:x', V[0], E, V[n - 1], ext);
      }
      angleLabel(fig, 'lab:x', mk, 'x', { italic: true });
      if (!figOk(fig)) return null;
      const hl = ['ang:x'];
      const name = `正${n}角形`;
      const hints = p.variant === 'interior'
        ? [{ html: `${name}の外角（1つの頂点で、辺の延長と となりの辺がつくる角）の和は何度かな？ 内角と外角の関係も思い出そう。`, hl }, { html: `外角の和は 360° で、${name}の外角はすべて等しい。1つの外角を求めてから、${M('\\text{内角}=180^\\circ-\\text{外角}')} を使おう。`, hl }]
        : [{ html: '多角形の外角の和は、何角形でも同じ大きさだったね。何度かな？', hl }, { html: `外角の和 360° を、${n} つの等しい外角で分けよう：${M(`360^\\circ\\div${n}`)}`, hl }];
      const solution = p.variant === 'interior'
        ? `多角形の外角の和は 360° なので、${name}の1つの外角は ${M(`360^\\circ\\div${n}=${ang(ext)}`)}。<br>内角は ${M(`180^\\circ-${ang(ext)}=${ang(inner)}`)}<br>（または 内角の和 ${M(`180^\\circ\\times(${n}-2)`)} を ${n} でわってもよい）<br>答え：${M(ang(x))}`
        : `多角形の外角の和は 360° です。${name}の外角はすべて等しいので、<br>${M(`\\angle x=360^\\circ\\div${n}=${ang(ext)}`)}<br>答え：${M(ang(x))}`;
      const matchers = p.variant === 'interior'
        ? [angM('GEO-SUM', ext, 'それは外角です。内角は 180° から外角をひいた角です。', hl), angM('GEO-SUM', 180 * (n - 2), 'それは内角の「和」です。正多角形の1つの内角は、和を頂点の数でわります。', hl)]
        : [angM('GEO-SUM', inner, 'それは内角です。外角は辺の延長との間の角です。', hl)];
      return {
        model: { type: 'regular-polygon', n, variant: p.variant, interior: inner, exterior: ext },
        diagram: exportFig(fig, `${name}の図`, p.variant === 'interior' ? '1つの内角にxの印がある。' : '1つの辺を延長し、延長した線ととなりの辺の間の角（外角）にxの印がある。'),
        promptParts: [{ type: 'text', value: `下の図は${name}です。` }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '多角形の外角の和は 360°、内角＋外角＝180° です。',
        constraints: ['内角・外角が整数になる正多角形だけ（正七角形などは使わない）']
      };
    }
  };

  const T_POLY_PENT = {
    id: 'poly-pentagon', tag: 'geo.polygon', diff: 2,
    safe: { angles: [104, 112, 98, 120, 106], u: 2, lens: [100, 110, 90] },
    gen(r) {
      for (let k = 0; k < 40; k++) {
        const a = [0, int(r, 96, 135), int(r, 96, 135), int(r, 96, 135), int(r, 96, 135)];
        a[0] = 540 - a[1] - a[2] - a[3] - a[4];
        if (a[0] >= 96 && a[0] <= 135) return { angles: a, u: int(r, 0, 4), lens: [int(r, 80, 125), int(r, 80, 125), int(r, 80, 125)] };
      }
      return this.safe;
    },
    build(p) {
      const al = p.angles, x = al[p.u]; // 五角形の内角の和 540° から（モデルの角そのもの）
      if (al.reduce((s, v) => s + v, 0) !== 540) return null;
      // 頂点 V_k での曲がり（外角）e_k=180-α_k。辺 k の向き θ_k=Σ_{i=1..k} e_i
      const th = [0]; for (let k = 1; k < 5; k++) th.push(th[k - 1] + 180 - al[k]);
      const u = th.map(t => [Math.cos(t * D2R), Math.sin(t * D2R)]);
      const l = p.lens.map(v => v / 100);
      const S = [0, 1].map(i => l[0] * u[0][i] + l[1] * u[1][i] + l[2] * u[2][i]);
      const det = u[3][0] * u[4][1] - u[3][1] * u[4][0];
      if (Math.abs(det) < 1e-6) return null;
      const l3 = (-S[0] * u[4][1] + S[1] * u[4][0]) / det, l4 = (-u[3][0] * S[1] + u[3][1] * S[0]) / det;
      if (!(l3 > 0.5 && l3 < 1.7 && l4 > 0.5 && l4 < 1.7)) return null;
      const L = l.concat([l3, l4]);
      const raw = [[0, 0]]; for (let k = 0; k < 4; k++) raw.push([raw[k][0] + L[k] * u[k][0], raw[k][1] + L[k] * u[k][1]]);
      const xs = raw.map(v => v[0]), ys = raw.map(v => v[1]);
      const w = Math.max(...xs) - Math.min(...xs), h = Math.max(...ys) - Math.min(...ys);
      const s = Math.min(430 / w, 250 / h);
      const cx = (Math.max(...xs) + Math.min(...xs)) / 2, cy = (Math.max(...ys) + Math.min(...ys)) / 2;
      const V = raw.map(v => pt(320 + (v[0] - cx) * s, 182 - (v[1] - cy) * s));
      const N = ['A', 'B', 'C', 'D', 'E'];
      const fig = newFig();
      for (let k = 0; k < 5; k++) seg(fig, 'side' + k, V[k], V[(k + 1) % 5]);
      V.forEach((P, k) => dot(fig, N[k], P));
      const marks = V.map((P, k) => angleMark(fig, 'ang:' + N[k], P, V[(k + 4) % 5], V[(k + 1) % 5], al[k]));
      marks.forEach((m, k) => angleLabel(fig, 'lab:' + N[k], m, k === p.u ? 'x' : `${al[k]}°`, k === p.u ? { italic: true } : null));
      const G = pt(V.reduce((s2, P) => s2 + P.x, 0) / 5, V.reduce((s2, P) => s2 + P.y, 0) / 5);
      V.forEach((P, k) => pointLabel(fig, N[k], P, dirOf(G, P)));
      if (!figOk(fig)) return null;
      const known = al.filter((_, k) => k !== p.u), sumKnown = known.reduce((s2, v) => s2 + v, 0);
      const hl = N.map(n => 'ang:' + n);
      const hints = [
        { html: '五角形の内角の和は何度かな？ 1つの頂点から対角線をひくと、三角形がいくつできるかな？', hl },
        { html: `五角形は三角形3つに分けられるので、内角の和は ${M('180^\\circ\\times3')} です。分かっている4つの角の和は ${M(`${known.join('+')}=${sumKnown}`)}（度）です。`, hl }
      ];
      const solution = `五角形の内角の和は ${M('180^\\circ\\times(5-2)=540^\\circ')}。<br>${M(`\\angle x=540^\\circ-${ang(sumKnown)}=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-SUM', 720 - sumKnown, '五角形の内角の和は 720° ではなく 540° です。', hl)];
      if (360 - sumKnown > 0) matchers.push(angM('GEO-SUM', 360 - sumKnown, '五角形の内角の和は 360° ではありません。三角形に分けて考えよう。', hl));
      return {
        model: { type: 'pentagon', angles: al, unknown: N[p.u] },
        diagram: exportFig(fig, '五角形ABCDEの図', `5つの内角のうち4つに角度、${N[p.u]}の内角にxが書いてある。`),
        promptParts: [{ type: 'text', value: '下の図の五角形ABCDEで、' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: 'n角形の内角の和は 180°×(n−2) です。',
        constraints: ['内角はすべて96°〜135°（へこみのない五角形）']
      };
    }
  };

  /* ===== 円周角と中心角 ===== */
  const CENTER = pt(320, 182), RAD = 142;
  function circleBase(fig) { circle(fig, 'circle', CENTER, RAD); fig.center = CENTER; }
  function onCircle(fig, name, deg) { const P = polar(CENTER, RAD, deg); fig.checks.onCircle.push({ c: CENTER, r: RAD, p: P, name }); return P; }
  const T_CIRC_CENTRAL = {
    id: 'circ-central', tag: 'geo.circle_angle', diff: 2,
    safe: { variant: 'toInscribed', c: 110, rot: 0, pp: 10 },
    gen(r) { return { variant: pick(r, ['toInscribed', 'toCentral']), c: 2 * int(r, 40, 75), rot: int(r, -35, 35), pp: int(r, -45, 45) }; },
    build(p) {
      const c = p.c, ins = c / 2; // 円周角は中心角の半分
      const x = p.variant === 'toInscribed' ? ins : c;
      const fig = newFig(); circleBase(fig);
      const A = onCircle(fig, 'A', 270 - c / 2 + p.rot), B = onCircle(fig, 'B', 270 + c / 2 + p.rot), P = onCircle(fig, 'P', 90 + p.rot + p.pp);
      seg(fig, 'OA', CENTER, A); seg(fig, 'OB', CENTER, B); seg(fig, 'PA', P, A); seg(fig, 'PB', P, B);
      for (const [n, Q] of [['O', CENTER], ['A', A], ['B', B], ['P', P]]) dot(fig, n, Q);
      const mO = angleMark(fig, 'ang:O', CENTER, A, B, c), mP = angleMark(fig, 'ang:P', P, A, B, ins);
      if (p.variant === 'toInscribed') { angleLabel(fig, 'lab:O', mO, `${c}°`); angleLabel(fig, 'lab:P', mP, 'x', { italic: true }); }
      else { angleLabel(fig, 'lab:P', mP, `${ins}°`); angleLabel(fig, 'lab:O', mO, 'x', { italic: true }); }
      for (const [n, Q] of [['A', A], ['B', B], ['P', P]]) pointLabel(fig, n, Q, dirOf(CENTER, Q));
      pointLabel(fig, 'O', CENTER, 90 + p.rot);
      if (!figOk(fig)) return null;
      const hl = ['ang:O', 'ang:P'];
      const hints = [
        { html: `∠APB と ∠AOB は、どちらも同じ弧 AB に対する角です。円周角と中心角には、どんな関係があったかな？`, hl },
        { html: p.variant === 'toInscribed' ? `1つの弧に対する円周角は、その弧に対する中心角の半分です：${M(`\\angle x=${ang(c)}\\div2`)}` : `1つの弧に対する中心角は、円周角の2倍です：${M(`\\angle x=${ang(ins)}\\times2`)}`, hl }
      ];
      const solution = p.variant === 'toInscribed'
        ? `∠${X}（円周角）と ${c}°（中心角）は同じ弧ABに対する角です。円周角は中心角の半分なので、<br>${M(`\\angle x=${ang(c)}\\div2=${ang(x)}`)}<br>答え：${M(ang(x))}`
        : `∠${X}（中心角）と ${ins}°（円周角）は同じ弧ABに対する角です。中心角は円周角の2倍なので、<br>${M(`\\angle x=${ang(ins)}\\times2=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = p.variant === 'toInscribed'
        ? [angM('GEO-CIRCLE', c * 2, '円周角は中心角の2倍ではなく、半分です。', hl), angM('GEO-CIRCLE', c, '円周角と中心角は同じ大きさではありません。円周角は中心角の半分です。', hl)]
        : [angM('GEO-CIRCLE', ins / 2, '中心角は円周角の半分ではなく、2倍です。', hl), angM('GEO-CIRCLE', ins, '中心角と円周角は同じ大きさではありません。', hl)];
      return {
        model: { type: 'central-inscribed', central: c, inscribed: ins, unknown: p.variant === 'toInscribed' ? 'inscribed' : 'central', pointAngles: { A: 270 - c / 2 + p.rot, B: 270 + c / 2 + p.rot, P: 90 + p.rot + p.pp } },
        diagram: exportFig(fig, '円Oと、円周上の点A、B、Pの図', p.variant === 'toInscribed' ? `中心角∠AOBは${c}°、円周角∠APBがx。` : `円周角∠APBは${ins}°、中心角∠AOBがx。`),
        promptParts: [{ type: 'text', value: '下の図で、点A、B、Pは円Oの周上の点です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '同じ弧に対する円周角は、中心角の半分です。',
        constraints: ['中心角は80°〜150°（180°以下）', '点Pは長いほうの弧の上']
      };
    }
  };

  const T_CIRC_SAME = {
    id: 'circ-same-arc', tag: 'geo.circle_angle', diff: 2,
    safe: { a: 49, rot: 2, tc: 18, td: 52 },
    gen(r) {
      let tc, td; do { tc = int(r, 15, 85); td = int(r, 15, 85); } while (Math.abs(tc - td) < 28);
      return { a: int(r, 28, 72), rot: int(r, -30, 30), tc, td };
    },
    build(p) {
      const x = p.a; // 同じ弧に対する円周角は等しい
      const aA = 270 - p.a + p.rot, aB = 270 + p.a + p.rot, span = 360 - 2 * p.a;
      const fig = newFig(); circleBase(fig);
      const sep = t => span * Math.min(t, 100 - t) / 100;
      if (sep(p.tc) < 35 || sep(p.td) < 35 || span * Math.abs(p.tc - p.td) / 100 < 35) return null;
      const A = onCircle(fig, 'A', aA), B = onCircle(fig, 'B', aB), C = onCircle(fig, 'C', aB + span * p.tc / 100), D = onCircle(fig, 'D', aB + span * p.td / 100);
      seg(fig, 'CA', C, A); seg(fig, 'CB', C, B); seg(fig, 'DA', D, A); seg(fig, 'DB', D, B);
      for (const [n, Q] of [['A', A], ['B', B], ['C', C], ['D', D]]) dot(fig, n, Q);
      const mC = angleMark(fig, 'ang:C', C, A, B, p.a), mD = angleMark(fig, 'ang:D', D, A, B, p.a);
      angleLabel(fig, 'lab:C', mC, `${p.a}°`); angleLabel(fig, 'lab:D', mD, 'x', { italic: true });
      for (const [n, Q] of [['A', A], ['B', B], ['C', C], ['D', D]]) pointLabel(fig, n, Q, dirOf(CENTER, Q));
      if (!figOk(fig)) return null;
      const hl = ['ang:C', 'ang:D'];
      const hints = [
        { html: `∠ACB と ∠ADB は、それぞれどの弧に対する円周角かな？`, hl },
        { html: '2つとも弧 AB に対する円周角です。同じ弧に対する円周角の大きさには、どんな関係があったかな？', hl }
      ];
      const solution = `∠ACB と ∠ADB は、どちらも弧ABに対する円周角です。同じ弧に対する円周角は等しいので、<br>${M(`\\angle x=\\angle ACB=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-CIRCLE', 2 * p.a, '2倍になるのは中心角です。ここでは両方とも円周角です。', hl), angM('GEO-RELATION', 180 - p.a, '合わせて 180° になる関係ではありません。同じ弧に対する円周角です。', hl)];
      return {
        model: { type: 'same-arc', inscribed: p.a, pointAngles: { A: aA, B: aB } },
        diagram: exportFig(fig, '円周上の4点A、B、C、Dの図', `∠ACBは${p.a}°、∠ADBがx。`),
        promptParts: [{ type: 'text', value: '下の図で、4点A、B、C、Dは同じ円の周上の点です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '同じ弧に対する円周角は等しい。',
        constraints: ['点C、Dは長いほうの弧ABの上']
      };
    }
  };

  const T_CIRC_RADII = {
    id: 'circ-radii', tag: 'geo.circle_angle', diff: 2,
    safe: { c: 100, rot: 0 },
    gen(r) { let c; do { c = 2 * int(r, 25, 70); } while (c === 60); return { c, rot: int(r, -40, 40) }; },
    build(p) {
      const x = (180 - p.c) / 2; // OA=OB（半径）の二等辺三角形の底角
      const fig = newFig(); circleBase(fig);
      const A = onCircle(fig, 'A', 270 - p.c / 2 + p.rot), B = onCircle(fig, 'B', 270 + p.c / 2 + p.rot);
      seg(fig, 'OA', CENTER, A); seg(fig, 'OB', CENTER, B); seg(fig, 'AB', A, B);
      for (const [n, Q] of [['O', CENTER], ['A', A], ['B', B]]) dot(fig, n, Q);
      const mO = angleMark(fig, 'ang:O', CENTER, A, B, p.c), mA = angleMark(fig, 'ang:A', A, B, CENTER, x);
      angleLabel(fig, 'lab:O', mO, `${p.c}°`); angleLabel(fig, 'lab:A', mA, 'x', { italic: true });
      pointLabel(fig, 'A', A, dirOf(CENTER, A)); pointLabel(fig, 'B', B, dirOf(CENTER, B)); pointLabel(fig, 'O', CENTER, 90 + p.rot);
      if (!figOk(fig)) return null;
      const hl = ['OA', 'OB'];
      const hints = [
        { html: '辺 OA と辺 OB は、円にとって何の長さかな？ すると三角形OABはどんな三角形かな？', hl },
        { html: `OA と OB はどちらも半径なので、三角形OABは二等辺三角形で ∠OAB=∠OBA です：${M(`${ang(p.c)}+\\angle x+\\angle x=180^\\circ`)}`, hl: ['OA', 'OB', 'ang:A', 'ang:O'] }
      ];
      const solution = `OA=OB（どちらも円の半径）なので、三角形OABは二等辺三角形で、∠OAB=∠OBA です。<br>${M(`\\angle x=(180^\\circ-${ang(p.c)})\\div2=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-ISOSCELES', 180 - p.c, 'OA=OB（半径）なので、∠OBA も ∠OAB と同じ大きさです。2つに分けよう。', hl), angM('GEO-CIRCLE', p.c / 2, '中心角の半分は円周角です。ここでは三角形OABの角を考えよう。', hl)];
      return {
        model: { type: 'radii-isosceles', central: p.c, base: x },
        diagram: exportFig(fig, '円Oと、円周上の2点A、Bの図', `中心Oと点A、Bを結んだ三角形OAB。∠AOBは${p.c}°、∠OABがx。`),
        promptParts: [{ type: 'text', value: '下の図で、点Oは円の中心、点A、Bは円周上の点です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '円の半径はすべて等しいので、中心と円周上の2点でできる三角形は二等辺三角形です。',
        constraints: ['∠AOB は50°〜140°の偶数（正三角形になる60°は使わない）']
      };
    }
  };

  const T_CIRC_SEMI = {
    id: 'circ-semicircle', tag: 'geo.circle_angle', diff: 2,
    safe: { a: 36, variant: 'toB', rot: -1 },
    gen(r) { let a; do { a = int(r, 26, 64); } while (a >= 42 && a <= 48); return { a, variant: pick(r, ['toB', 'toA']), rot: int(r, -15, 15) }; }, // 細すぎる角は値を内側に書けないので使わない
    build(p) {
      const angA = p.a, angB = 90 - p.a; // 直径に対する円周角は 90°
      const x = p.variant === 'toB' ? angB : angA;
      const fig = newFig(); circleBase(fig);
      const A = onCircle(fig, 'A', 180 + p.rot), B = onCircle(fig, 'B', p.rot), C = onCircle(fig, 'C', p.rot + 2 * angA);
      seg(fig, 'AB', A, B); fig.items[fig.items.length - 1].diameter = true; // 直径（O を通るのが正しい線） seg(fig, 'AC', A, C); seg(fig, 'BC', B, C);
      for (const [n, Q] of [['O', CENTER], ['A', A], ['B', B], ['C', C]]) dot(fig, n, Q);
      const mA = angleMark(fig, 'ang:A', A, B, C, angA), mB = angleMark(fig, 'ang:B', B, C, A, angB);
      fig.checks.angles.push({ key: 'ang:C(直角)', measured: wedge(C, A, B).sweep, model: 90 });
      if (p.variant === 'toB') { angleLabel(fig, 'lab:A', mA, `${angA}°`); angleLabel(fig, 'lab:B', mB, 'x', { italic: true }); }
      else { angleLabel(fig, 'lab:B', mB, `${angB}°`); angleLabel(fig, 'lab:A', mA, 'x', { italic: true }); }
      for (const [n, Q] of [['A', A], ['B', B], ['C', C]]) pointLabel(fig, n, Q, dirOf(CENTER, Q));
      pointLabel(fig, 'O', CENTER, 270 + p.rot);
      if (!figOk(fig)) return null;
      const hl = ['AB', 'AC', 'BC'];
      const hints = [
        { html: '線分 AB は円の直径です。直径（半円の弧）に対する円周角 ∠ACB は何度かな？', hl: ['AB'] },
        { html: `直径に対する円周角なので ∠ACB=90° です。三角形ABCの内角の和を使おう：${M(`${ang(p.variant === 'toB' ? angA : angB)}+90^\\circ+\\angle x=180^\\circ`)}`, hl }
      ];
      const known = p.variant === 'toB' ? angA : angB;
      const solution = `AB は直径なので、直径に対する円周角 ∠ACB=90° です。三角形ABCの内角の和から、<br>${M(`\\angle x=180^\\circ-(90^\\circ+${ang(known)})=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-SEMICIRCLE', 180 - known, '∠ACB の大きさを入れ忘れていないかな。直径に対する円周角は 90° です。', hl), angM('GEO-VISUAL', known, '図の見た目ではなく、「AB は直径」という条件から考えよう。', hl)];
      return {
        model: { type: 'semicircle', A: angA, B: angB, C: 90, unknown: p.variant === 'toB' ? 'B' : 'A' },
        diagram: exportFig(fig, '円Oと直径AB、円周上の点Cの図', `ABは円Oの直径。${p.variant === 'toB' ? `∠CABは${angA}°、∠ABCがx` : `∠ABCは${angB}°、∠CABがx`}。`),
        promptParts: [{ type: 'text', value: '下の図で、線分ABは円Oの直径、点Cは円周上の点です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '直径（半円の弧）に対する円周角は 90° です。',
        constraints: ['∠A・∠B は26°〜64°', '45°に近い角（42°〜48°）は使わない（見た目で決まらないように）']
      };
    }
  };

  /* ===== おうぎ形 ===== */
  const THETAS = [30, 36, 40, 45, 60, 72, 80, 90, 100, 108, 120, 135, 140, 144, 150, 160, 200, 210, 216, 225, 240, 270, 300];
  // おうぎ形の図（中心 O・半径の線2本・弧・中心角の印）。O の位置と半径は、図が画面に収まるように決める（実際の長さの比ではない）
  function sectorFig(theta, rot, labels) {
    const s0 = rot, pts = [[0, 0], [Math.cos(s0 * D2R), Math.sin(s0 * D2R)], [Math.cos((s0 + theta) * D2R), Math.sin((s0 + theta) * D2R)]];
    for (let k = -360; k <= 720; k += 90) if (k > s0 && k < s0 + theta) pts.push([Math.cos(k * D2R), Math.sin(k * D2R)]);
    const xs = pts.map(v => v[0]), ys = pts.map(v => v[1]);
    const w = Math.max(...xs) - Math.min(...xs), h = Math.max(...ys) - Math.min(...ys);
    const R = Math.min(260, 470 / w, 265 / h);
    const cx = (Math.max(...xs) + Math.min(...xs)) / 2, cy = (Math.max(...ys) + Math.min(...ys)) / 2;
    const O = pt(320 - cx * R, 180 + cy * R);
    const A = polar(O, R, s0), B = polar(O, R, s0 + theta);
    const fig = newFig();
    seg(fig, 'OA', O, A); seg(fig, 'OB', O, B); arc(fig, 'arc', O, R, s0, theta);
    fig.checks.onCircle.push({ c: O, r: R, p: A }, { c: O, r: R, p: B });
    dot(fig, 'O', O);
    const mk = angleMark(fig, 'ang:O', O, A, B, theta, { reflex: theta > 180, r: theta > 180 ? 22 : theta < 50 ? 34 : 24 });
    if (labels.angle) angleLabel(fig, 'lab:O', mk, labels.angle, labels.angle === 'x' ? { italic: true } : null);
    if (labels.radius) sideLabel(fig, 'lab:r', O, A, labels.radius, -1);
    if (labels.arc) placeLabel(fig, 'lab:arc', labels.arc, FS_VALUE, sz => { const out = []; for (const t of [0.5, 0.4, 0.6, 0.3, 0.7]) for (const d of [6, 10, 16]) out.push(along(polar(O, R, s0 + theta * t), s0 + theta * t, d, sz)); return out; });
    pointLabel(fig, 'O', O, s0 + theta / 2 + 180);
    return { fig, O, R };
  }
  function sectorValues(kind, r, theta) { return kind === 'arc' ? frac(r * theta, 180) : frac(r * r * theta, 360); }
  function sectorForward(kind) {
    const tag = kind === 'arc' ? 'geo.sector_arc' : 'geo.sector_area';
    return {
      id: kind === 'arc' ? 'sec-arc' : 'sec-area', tag, diff: 2,
      safe: { r: 6, theta: 120, rot: 20 },
      gen(r) {
        const wantInt = r() < 0.75;
        for (let k = 0; k < 60; k++) {
          const rr = int(r, 2, 12), th = pick(r, THETAS), f = sectorValues(kind, rr, th);
          if (wantInt ? f.d === 1 : (f.d > 1 && f.d <= 6 && f.n / f.d > 1)) return { r: rr, theta: th, rot: int(r, 0, 359) };
        }
        return this.safe;
      },
      build(p) {
        const coef = sectorValues(kind, p.r, p.theta); // 弧＝2πr×θ/360、面積＝πr²×θ/360（モデルの整数だけから）
        const { fig } = sectorFig(p.theta, p.rot, { angle: `${p.theta}°`, radius: `${p.r} cm` });
        if (!figOk(fig)) return null;
        const isArc = kind === 'arc', what = isArc ? '弧の長さ' : '面積';
        const full = isArc ? `2\\pi\\times${p.r}` : `\\pi\\times${p.r}^2`;
        const ratio = `\\frac{${p.theta}}{360}`;
        const hl = ['ang:O', 'arc'];
        const hints = [
          { html: `このおうぎ形は、半径 ${p.r} cm の円全体の何分のいくつかな？ 中心角を使って割合を考えよう。`, hl: ['ang:O'] },
          { html: `円全体の${isArc ? '周の長さ' : '面積'}は ${M(full)} です。それに割合 ${M(ratio)} をかけよう。`, hl }
        ];
        const ans = answerOf(kind === 'arc' ? 'length' : 'area', coef);
        const solution = `おうぎ形の${what}は、円全体の${isArc ? '周' : '面積'}の ${M(ratio)} です。<br>${M(`${full}\\times${ratio}=${ans.latex}`)}<br>答え：${M(ans.latex + ans.unitLatex)}`;
        const other = sectorValues(isArc ? 'area' : 'arc', p.r, p.theta);
        const fullVal = isArc ? frac(2 * p.r, 1) : frac(p.r * p.r, 1);
        const matchers = [
          matcher('GEO-FORMULA', piLatex(other, 'w'), isArc ? 'それは面積の式 πr² を使った値です。弧の長さは 2πr をもとにします。' : 'それは弧の長さ（2πr をもとにした値）です。面積は πr² をもとにします。', hl),
          matcher('GEO-RATIO', piLatex(fullVal, 'w'), `それは円全体の${isArc ? '周の長さ' : '面積'}です。中心角の割合 ${p.theta}/360 をかけよう。`, hl),
          matcher('GEO-RATIO', piLatex(frac(fullVal.n * 360, p.theta), 'w'), '割合が逆になっています。中心角÷360 をかけよう。', hl),
          matcher('UNIT_FORMAT', piLatex(coef, '').replace(/^$/, '1'), 'π をつけ忘れていないかな。答えは π を使って表そう。', hl)
        ];
        return {
          model: { type: 'sector', kind, r: p.r, theta: p.theta, rot: p.rot, unknown: kind },
          diagram: exportFig(fig, 'おうぎ形の図', `中心O、半径${p.r}cm、中心角${p.theta}°のおうぎ形。`),
          promptParts: [{ type: 'text', value: `下の図は、半径 ${p.r} cm、中心角 ${p.theta}° のおうぎ形です。このおうぎ形の${what}を求めなさい。${PI_NOTE}` }],
          answer: ans, hints, solution, solutionHl: hl, matchers,
          point: isArc ? '弧の長さ＝2πr×(中心角/360)' : '面積＝πr²×(中心角/360)',
          constraints: ['0°<中心角<360°', 'π の係数は整数か既約分数']
        };
      }
    };
  }
  function sectorInverse(kind) {
    const tag = kind === 'arc' ? 'geo.sector_arc' : 'geo.sector_area';
    return {
      id: kind === 'arc' ? 'sec-arc-inv' : 'sec-area-inv', tag, diff: 2,
      safe: { find: 'theta', r: 6, theta: 120, rot: 30 },
      gen(r) {
        const find = pick(r, ['theta', 'radius']);
        for (let k = 0; k < 80; k++) {
          const rr = int(r, 3, 12), th = pick(r, THETAS), f = sectorValues(kind, rr, th);
          if (f.d === 1 && f.n >= 2) return { find, r: rr, theta: th, rot: int(r, 0, 359) };
        }
        return this.safe;
      },
      build(p) {
        const k = sectorValues(kind, p.r, p.theta); // 与える値（整数×π）
        if (k.d !== 1) return null;
        const isArc = kind === 'arc', findTheta = p.find === 'theta';
        const x = findTheta ? p.theta : p.r; // 正答はモデルの整数
        const givenText = isArc ? `弧の長さが ${piText(k)} cm` : `面積が ${piText(k)} cm²`;
        const { fig } = sectorFig(p.theta, p.rot, {
          angle: findTheta ? 'x' : `${p.theta}°`, radius: findTheta ? `${p.r} cm` : '? cm', arc: isArc ? `${piText(k)} cm` : null
        });
        if (!figOk(fig)) return null;
        const hl = findTheta ? ['ang:O'] : ['OA', 'OB'];
        const kk = k.n;
        const prompt = findTheta
          ? `下の図のおうぎ形は、半径が ${p.r} cm、${givenText}です。このおうぎ形の中心角を求めなさい。${PI_NOTE}`
          : `下の図のおうぎ形は、中心角が ${p.theta}°、${givenText}です。このおうぎ形の半径を求めなさい。${PI_NOTE}`;
        let hints, solution;
        if (findTheta) {
          const full = isArc ? 2 * p.r : p.r * p.r, fullTex = isArc ? `2\\pi\\times${p.r}=${2 * p.r}\\pi` : `\\pi\\times${p.r}^2=${p.r * p.r}\\pi`;
          hints = [
            { html: `半径 ${p.r} cm の円全体の${isArc ? '周の長さ' : '面積'}を求めてから、このおうぎ形がその何分のいくつかを考えよう。`, hl: ['arc'] },
            { html: `円全体の${isArc ? '周' : '面積'}は ${M(fullTex)}。中心角を ${M('x^\\circ')} とすると ${M(`${full}\\pi\\times\\frac{x}{360}=${kk}\\pi`)} です。`, hl }
          ];
          solution = `円全体の${isArc ? '周' : '面積'}は ${M(fullTex)}。おうぎ形はその ${M(`\\frac{${kk}\\pi}{${full}\\pi}=\\frac{${frac(kk, full).n}}{${frac(kk, full).d}}`)} なので、<br>${M(`x=360\\times\\frac{${frac(kk, full).n}}{${frac(kk, full).d}}=${p.theta}`)}<br>答え：${M(ang(p.theta))}`;
        } else {
          hints = [
            { html: `半径を ${M('r')} cm として、${isArc ? '弧の長さ' : '面積'}を ${M('r')} の式で表してみよう。`, hl },
            { html: isArc ? `${M(`2\\pi r\\times\\frac{${p.theta}}{360}=${kk}\\pi`)} を ${M('r')} について解こう。` : `${M(`\\pi r^2\\times\\frac{${p.theta}}{360}=${kk}\\pi`)} から ${M('r^2')} を求め、正の数 ${M('r')} を求めよう。`, hl }
          ];
          solution = isArc
            ? `${M(`2\\pi r\\times\\frac{${p.theta}}{360}=${kk}\\pi`)}<br>${M(`r=${kk}\\times\\frac{360}{2\\times${p.theta}}=${p.r}`)}<br>答え：${M(`${p.r}\\text{ cm}`)}`
            : `${M(`\\pi r^2\\times\\frac{${p.theta}}{360}=${kk}\\pi`)}<br>${M(`r^2=${kk}\\times\\frac{360}{${p.theta}}=${p.r * p.r}`)}、${M('r>0')} なので ${M(`r=${p.r}`)}<br>答え：${M(`${p.r}\\text{ cm}`)}`;
        }
        const matchers = [];
        if (findTheta) {
          if (isArc) matchers.push(matcher('GEO-FORMULA', `\\frac{${360 * kk}}{${p.r * p.r}}`, '面積の式 πr² を使っていないかな。弧の長さは 2πr をもとにします。', hl));
          else matchers.push(matcher('GEO-FORMULA', `\\frac{${180 * kk}}{${p.r}}`, '弧の長さの式 2πr を使っていないかな。面積は πr² をもとにします。', hl));
          const full = isArc ? 2 * p.r : p.r * p.r;
          matchers.push(matcher('GEO-RATIO', `\\frac{${360 * full}}{${kk}}`, '割合が逆になっています。おうぎ形÷円全体 が 中心角÷360 です。', hl));
        } else if (isArc) {
          matchers.push(matcher('GEO-FORMULA', String(p.r * 2), 'それは直径の長さです。半径を答えよう。', hl));
        } else {
          matchers.push(matcher('GEO-FORMULA', String(p.r * p.r), 'それは r² の値です。2乗して その数になる正の数 r を答えよう。', hl));
        }
        return {
          model: { type: 'sector', kind, r: p.r, theta: p.theta, rot: p.rot, unknown: findTheta ? 'theta' : 'radius', given: { kind, coef: kk } },
          diagram: exportFig(fig, 'おうぎ形の図', findTheta ? `中心O、半径${p.r}cmのおうぎ形。中心角がx。${isArc ? `弧の長さは${piText(k)}cm。` : ''}` : `中心O、中心角${p.theta}°のおうぎ形。${isArc ? `弧の長さは${piText(k)}cm。` : ''}`),
          promptParts: [{ type: 'text', value: prompt }],
          answer: answerOf(findTheta ? 'angle' : 'radius', x), hints, solution, solutionHl: hl, matchers,
          point: 'おうぎ形の弧・面積は、円全体の (中心角/360) 倍です。逆に考えるときも、この割合の式を立てよう。',
          constraints: ['与える弧・面積は整数×π', '答えの角・半径は整数']
        };
      }
    };
  }
  const T_SEC_ARC = sectorForward('arc'), T_SEC_AREA = sectorForward('area');
  const T_SEC_ARC_INV = sectorInverse('arc'), T_SEC_AREA_INV = sectorInverse('area');

  /* ===== 2段階の転移 ===== */
  const T_TR_INS_ISO = {
    id: 'tr-inscribed-iso', tag: 'geo.transfer', diff: 3,
    safe: { a: 50, rot: 0, tc: 50 },
    gen(r) { return { a: int(r, 30, 60), rot: int(r, -25, 25), tc: int(r, 25, 75) }; }, // ∠x=90−a も 30° 以上
    build(p) {
      const central = 2 * p.a, x = 90 - p.a; // 中心角 2a → 二等辺三角形OABの底角 (180-2a)/2
      const aA = 270 - p.a + p.rot, aB = 270 + p.a + p.rot;
      const fig = newFig(); circleBase(fig);
      if ((360 - central) * Math.min(p.tc, 100 - p.tc) / 100 < 40) return null;
      const aC = aB + (360 - central) * p.tc / 100;
      const apart = (u, v) => { const d = mod360(u - v); return Math.min(d, 360 - d); };
      if (apart(aC, aA + 180) < 10 || apart(aC, aB + 180) < 10) return null; // C が A・B の正反対に近いと、弦が O を通って見える
      const A = onCircle(fig, 'A', aA), B = onCircle(fig, 'B', aB), C = onCircle(fig, 'C', aC);
      seg(fig, 'CA', C, A); seg(fig, 'CB', C, B); seg(fig, 'OA', CENTER, A); seg(fig, 'OB', CENTER, B); seg(fig, 'AB', A, B);
      for (const [n, Q] of [['O', CENTER], ['A', A], ['B', B], ['C', C]]) dot(fig, n, Q);
      const mC = angleMark(fig, 'ang:C', C, A, B, p.a), mA = angleMark(fig, 'ang:A', A, B, CENTER, x);
      fig.checks.angles.push({ key: 'ang:AOB', measured: wedge(CENTER, A, B).sweep, model: central });
      angleLabel(fig, 'lab:C', mC, `${p.a}°`); angleLabel(fig, 'lab:A', mA, 'x', { italic: true });
      for (const [n, Q] of [['A', A], ['B', B], ['C', C]]) pointLabel(fig, n, Q, dirOf(CENTER, Q));
      pointLabel(fig, 'O', CENTER, 90 + p.rot);
      if (!figOk(fig)) return null;
      const hl = ['OA', 'OB', 'ang:C'];
      const hints = [
        { html: `まず ∠AOB を求めよう。∠ACB と ∠AOB は同じ弧 AB に対する角だね。次に、OA と OB は何の長さかな？`, hl: ['ang:C', 'OA', 'OB'] },
        { html: `∠AOB は円周角の2倍で ${M(`${ang(p.a)}\\times2`)}。OA=OB（半径）なので三角形OABは二等辺三角形：${M(`\\angle AOB+\\angle x\\times2=180^\\circ`)}`, hl }
      ];
      const solution = `① 中心角は円周角の2倍なので、${M(`\\angle AOB=${ang(p.a)}\\times2=${ang(central)}`)}<br>② OA=OB（半径）なので三角形OABは二等辺三角形。<br>${M(`\\angle x=(180^\\circ-${ang(central)})\\div2=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-CIRCLE', 180 - p.a, '∠AOB は円周角と同じではなく、その2倍です。', hl), angM('GEO-ISOSCELES', 180 - central, 'OA=OB なので、∠OBA も同じ大きさです。2つに分けよう。', hl), angM('GEO-CIRCLE', central, 'それは中心角 ∠AOB です。そこから二等辺三角形の底角を求めよう。', hl)];
      return {
        model: { type: 'inscribed-isosceles', inscribed: p.a, central, base: x, pointAngles: { A: aA, B: aB } },
        diagram: exportFig(fig, '円Oと円周上の3点A、B、Cの図', `∠ACBは${p.a}°。中心Oと点A、Bを結び、∠OABがx。`),
        promptParts: [{ type: 'text', value: '下の図で、点Oは円の中心、点A、B、Cは円周上の点です。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '円周角→中心角→半径でできる二等辺三角形、の順に2つの性質をつなげよう。',
        constraints: ['円周角は30°〜60°（中心角は180°未満、∠x も30°以上）', '弦が中心Oの近くを通らない']
      };
    }
  };

  const T_TR_DART = {
    id: 'tr-dart', tag: 'geo.transfer', diff: 3,
    safe: { a: 46, b: 39, c: 37, split: 51 },
    gen(r) {
      let a, b, c; do { a = int(r, 30, 60); b = int(r, 34, 46); c = int(r, 34, 46); } while (a + b + c < 100 || a + b + c > 140); // B・C の角が細すぎると、角の値を角の内側に書けない
      return { a, b, c, split: int(r, 35, 65) };
    },
    build(p) {
      const x = p.a + p.b + p.c; // くぼんだ四角形：∠BDC = ∠A + ∠B + ∠C
      const s = 180 - x, bp = Math.round(s * p.split / 100), cp = s - bp;
      if (bp < 10 || cp < 10) return null;
      const angB = p.b + bp, angC = p.c + cp;
      // まず BC を横にして形を作り、横長の画面を広く使うために 90° 回して（A が左、BC が右の縦）、画面に合わせて拡大する
      const B0 = pt(0, 0), C0 = pt(100, 0);
      const A0 = meet(B0, angB, C0, 180 - angC), D0 = meet(B0, bp, C0, 180 - cp);
      if (!A0 || !D0) return null;
      const turn = q => pt(q.y, -q.x); // 回転（角の大きさは変わらない）
      const raw = [A0, B0, C0, D0].map(turn);
      const xs = raw.map(q => q.x), ys = raw.map(q => q.y);
      const sc = Math.min(540 / (Math.max(...xs) - Math.min(...xs)), 290 / (Math.max(...ys) - Math.min(...ys)));
      const ox = 320 - sc * (Math.max(...xs) + Math.min(...xs)) / 2, oy = 182 - sc * (Math.max(...ys) + Math.min(...ys)) / 2;
      const [A, B, C, D] = raw.map(q => pt(ox + sc * q.x, oy + sc * q.y));
      const fig = newFig();
      seg(fig, 'AB', A, B); seg(fig, 'AC', A, C); seg(fig, 'BD', B, D); seg(fig, 'CD', C, D);
      for (const [n, Q] of [['A', A], ['B', B], ['C', C], ['D', D]]) dot(fig, n, Q);
      // 補助線 DE（BD を延長して AC と交わる点 E）。ヒントを開いたときだけ破線で出す
      const E = meet(D, dirOf(B, D), A, dirOf(A, C));
      if (!E) return null;
      fig.items.push({ t: 'seg', key: 'DE', a: D, b: E, cls: 'dash', aux: 'aux:E' }); fig.strokes.push([D, E]);
      fig.items.push({ t: 'dot', key: 'pt:E', p: E, aux: 'aux:E' }); fig.dots.push({ name: 'E', p: E, aux: 'aux:E' });
      const mA = angleMark(fig, 'ang:A', A, B, C, p.a), mB = angleMark(fig, 'ang:B', B, A, D, p.b), mC = angleMark(fig, 'ang:C', C, D, A, p.c), mD = angleMark(fig, 'ang:D', D, B, C, x);
      angleLabel(fig, 'lab:A', mA, `${p.a}°`); angleLabel(fig, 'lab:B', mB, `${p.b}°`); angleLabel(fig, 'lab:C', mC, `${p.c}°`); angleLabel(fig, 'lab:D', mD, 'x', { italic: true });
      pointLabel(fig, 'A', A, 180); pointLabel(fig, 'B', B, 315); pointLabel(fig, 'C', C, 45); pointLabel(fig, 'D', D, 0);
      pointLabel(fig, 'E', E, dirOf(B, E), { aux: 'aux:E' });
      if (!figOk(fig)) return null;
      const hl = ['ang:A', 'ang:B', 'ang:C', 'ang:D'], hlE = hl.concat(['DE', 'aux:E']);
      const hints = [
        { html: '直線 BD を D の先までのばして（図の破線）、辺 AC と交わる点を E とします。どんな三角形ができて、どの角がその「外角」になるかな？', hl: ['BD', 'DE', 'aux:E'] },
        { html: `三角形ABEの外角 ∠BEC は ${M(`${ang(p.a)}+${ang(p.b)}`)}、三角形DECの外角が ∠${X} です。外角の性質を2回使おう。`, hl: hlE }
      ];
      const solution = `BD を延長して AC との交点を E とする。<br>三角形ABEの外角：${M(`\\angle BEC=${ang(p.a)}+${ang(p.b)}=${ang(p.a + p.b)}`)}<br>三角形DECの外角：${M(`\\angle x=\\angle BEC+${ang(p.c)}=${ang(x)}`)}<br>（${M('\\angle x=\\angle A+\\angle B+\\angle C')} の形になる）<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-SUM', 360 - x, 'それはへこんだ側（外側）の角です。∠x は 180° より小さい角です。', hlE), angM('GEO-SUM', 180 - p.b - p.c, '外角の性質を使おう。∠A もたし合わせる必要があります。', hlE), angM('GEO-SUM', p.a + p.b, '外角の性質を2回使います。∠C の分もたそう。', hlE)];
      return {
        model: { type: 'dart', A: p.a, B: p.b, C: p.c, D: x, split: [bp, cp] },
        diagram: exportFig(fig, 'くぼんだ四角形ABDCの図', `∠BACは${p.a}°、∠ABDは${p.b}°、∠ACDは${p.c}°、∠BDCがx。ヒントでは、BDを延長してACと交わる点Eをとる補助線（破線）が出る。`),
        promptParts: [{ type: 'text', value: '下の図のような、へこんだ四角形ABDCがあります。' }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hlE, matchers,
        point: 'へこんだ四角形は、補助線で三角形に分けて「外角＝となりにない2つの内角の和」を使おう。',
        constraints: ['100°≤∠x≤140°', '∠B・∠C は34°〜46°（角の値を角の内側に書ける大きさ）']
      };
    }
  };

  const T_TR_PAR_TRI = {
    id: 'tr-parallel-tri', tag: 'geo.transfer', diff: 3,
    safe: { p: 55, xv: 62 },
    gen(r) { let p, xv; do { p = int(r, 40, 75); xv = int(r, 40, 75); } while (p === xv); return { p, xv }; },
    build(p) {
      const q = 180 - p.p - p.xv, x = p.xv; // 錯角で ∠ACB=p、三角形の内角の和で ∠ABC=180-p-q
      if (q < 30) return null;
      const yl = 80, ym = 280, H = ym - yl;
      const ax = 320 - (H * cot(p.p) - H * cot(p.xv)) / 2;
      const A = pt(ax, yl), B = pt(ax - H * cot(p.xv), ym), C = pt(ax + H * cot(p.p), ym);
      const fig = newFig();
      const L1 = [pt(40, yl), pt(600, yl)], L2 = [pt(40, ym), pt(600, ym)];
      seg(fig, 'l', L1[0], L1[1]); seg(fig, 'm', L2[0], L2[1]); seg(fig, 'AB', A, B); seg(fig, 'AC', A, C);
      fig.checks.parallel.push([L1, L2]);
      parallelMarks(fig, L1, L2, [A.x, B.x, C.x]);
      for (const [n, Q] of [['A', A], ['B', B], ['C', C]]) dot(fig, n, Q);
      const mP = angleMark(fig, 'ang:p', A, pt(600, yl), C, p.p, { r: 24 }), mQ = angleMark(fig, 'ang:q', A, B, C, q, { r: 34 }), mX = angleMark(fig, 'ang:x', B, C, A, x);
      fig.checks.angles.push({ key: 'ang:ACB', measured: wedge(C, A, B).sweep, model: p.p });
      angleLabel(fig, 'lab:p', mP, `${p.p}°`); angleLabel(fig, 'lab:q', mQ, `${q}°`); angleLabel(fig, 'lab:x', mX, 'x', { italic: true });
      pointLabel(fig, 'A', A, 90); pointLabel(fig, 'B', B, 270); pointLabel(fig, 'C', C, 270);
      lineLabel(fig, 'lab:l', L1[0], L1[1], 'ℓ'); lineLabel(fig, 'lab:m', L2[0], L2[1], 'm');
      if (!figOk(fig)) return null;
      const hl = ['ang:p', 'ang:q', 'ang:x'];
      const hints = [
        { html: `${p.p}° の角と等しい角が、三角形ABCの中にあるよ。${LM} が平行であることを使うと、どの角かな？`, hl: ['ang:p', 'AC'] },
        { html: `錯角なので ∠ACB=${p.p}° です。三角形ABCの内角の和を使おう：${M(`${ang(q)}+${ang(p.p)}+\\angle x=180^\\circ`)}`, hl }
      ];
      const solution = `${LM} は平行なので、錯角は等しく ${M(`\\angle ACB=${ang(p.p)}`)}。<br>三角形ABCの内角の和から、${M(`\\angle x=180^\\circ-(${ang(q)}+${ang(p.p)})=${ang(x)}`)}<br>答え：${M(ang(x))}`;
      const matchers = [angM('GEO-SUM', p.p + q, '三角形の内角の和 180° からひこう。', hl), angM('GEO-RELATION', 180 - p.p, '錯角は等しい角です。∠ACB を求めてから三角形の内角の和を使おう。', hl), angM('GEO-SUM', 180 - q, '∠ACB の分もひこう。∠ACB は錯角で求められます。', hl)];
      return {
        model: { type: 'parallel-triangle', alt: p.p, apex: q, x },
        diagram: exportFig(fig, '平行な2直線ℓ、mと三角形ABCの図', `ℓとmは平行。点Aはℓ上、点B、Cはm上。ℓとACの間の角は${p.p}°、∠BACは${q}°、∠ABCがx。`),
        promptParts: [{ type: 'html', value: `下の図で、直線 ${LM} は平行です。点Aは <i>ℓ</i> 上、点B、Cは <i>m</i> 上にあります。` }, { type: 'html', value: `∠${X} の大きさを求めなさい。` }],
        answer: answerOf('angle', x), hints, solution, solutionHl: hl, matchers,
        point: '平行線の錯角で三角形の中の角を見つけ、内角の和につなげよう。',
        constraints: ['どの角も30°以上']
      };
    }
  };

  const TEMPLATES = [T_VP_BASIC, T_VP_ZIGZAG, T_TRI_SUM, T_TRI_ISO, T_POLY_REG, T_POLY_PENT, T_CIRC_CENTRAL, T_CIRC_SAME, T_CIRC_RADII, T_CIRC_SEMI, T_SEC_ARC, T_SEC_AREA, T_SEC_ARC_INV, T_SEC_AREA_INV, T_TR_INS_ISO, T_TR_DART, T_TR_PAR_TRI];
  const BY_ID = Object.fromEntries(TEMPLATES.map(t => [t.id, t]));

  /* ---------- 1セット10問の配列 ----------
   * Q1〜2 基本、Q3〜6 標準、Q7〜9 変化形、Q10 転移。
   * Q1 平行線、Q2 三角形、Q3 円の角、Q4 おうぎ形（求める）、Q5 三角形か多角形、Q6 円の角、
   * Q7〜Q9 はおうぎ形の逆算（Q4 と弧・面積が逆）＋「半円・平行線の折れ線・Q6 と別の円の角」から2問を、順番もかえて出す。Q10 転移。
   * → 平行線 1〜2問、三角形 1〜2問、多角形 0〜1問、円の角 2〜4問、おうぎ形 2問（弧と面積を1問ずつ）、転移 1問。 */
  function templateSeed(seed, mode, slot) { return fnv(`${seed >>> 0}|${mode}|${slot}|${COURSE_ID}|${RNG_VERSION}`); }
  function planSession(seed, mode) {
    const tr = k => mulberry32(templateSeed(seed, mode, k));
    const arcFirst = tr(3)() < 0.5;
    const q6 = pick(tr(5), ['circ-same-arc', 'circ-radii']);
    // Q7〜Q9（変化形）：おうぎ形の逆算（Q4 と別の量）を1問と、変化形の候補から2問。並び順もかえる
    const pool = ['circ-semicircle', 'vp-zigzag', q6 === 'circ-same-arc' ? 'circ-radii' : 'circ-same-arc'];
    const r7 = tr(7);
    const two = [];
    while (two.length < 2) { const t = pick(r7, pool); if (!two.includes(t)) two.push(t); }
    const vary = [arcFirst ? 'sec-area-inv' : 'sec-arc-inv'].concat(two);
    for (let i = vary.length - 1; i > 0; i--) { const j = Math.floor(r7() * (i + 1)); [vary[i], vary[j]] = [vary[j], vary[i]]; }
    return [
      'vp-basic', 'tri-sum', 'circ-central', arcFirst ? 'sec-arc' : 'sec-area',
      pick(tr(4), ['tri-isosceles', 'tri-isosceles', 'poly-regular', 'poly-pentagon']),
      q6, vary[0], vary[1], vary[2],
      pick(tr(9), ['tr-inscribed-iso', 'tr-dart', 'tr-parallel-tri'])
    ];
  }
  function makeQuestion(templateId, tSeed, excluded) {
    const tpl = BY_ID[templateId];
    if (!tpl) throw new Error('知らないテンプレート: ' + templateId);
    for (let retry = 0; retry < MAX_RETRY; retry++) {
      const qSeed = fnv(`${tSeed >>> 0}|${templateId}|${retry}`);
      const params = tpl.gen(mulberry32(qSeed));
      const built = tpl.build(params);
      if (!built) continue;
      const q = makeQ(tpl, params, built);
      if (excluded && excluded.has(q.fingerprint)) continue;
      q.seed = qSeed; q.retry = retry;
      return q;
    }
    // 予備：安全な固定の値（検査で必ず成り立つことを確かめている）
    const q = makeQ(tpl, tpl.safe, tpl.build(tpl.safe));
    q.seed = 0; q.retry = MAX_RETRY;
    return q;
  }
  // slots を省くと通常の10問。復習では、まちがえた問題の templateId の並びと、出題済みの fingerprint を渡す
  function makeSession(seed, slots, excludedFingerprints, mode) {
    const m = mode || (slots ? 'review' : 'normal');
    const ids = slots || planSession(seed, m);
    const excluded = new Set(excludedFingerprints || []);
    const out = [];
    ids.forEach((id, i) => {
      const q = makeQuestion(id, templateSeed(seed, m, i), excluded);
      excluded.add(q.fingerprint);
      q.slot = i; q.replayId = fnv(q.fingerprint).toString(36);
      out.push(q);
    });
    return out;
  }

  window.AngleQuestions = { COURSE_ID, RNG_VERSION, SCHEMA_VERSION, COVERAGE_REQUIRED_GROUPS, TAG_GROUP, TEMPLATES, planSession, makeQuestion, makeSession, toSvg, figOk, textSize, VIEW_W, VIEW_H, POINT_GAP, LINE_GAP, LABEL_GAP, CHORD_GAP, labelGap, ANGLE_LABEL_MAX, FS_POINT, FS_VALUE, rectSeg, ptRect, ptSeg };
})();

// ===== 採点（DOM に触らない。回帰テストからも呼ぶ） =====
// gradeAnswer(question, raws) → { status, kind, reason, message, studentLatex, code?, hl? }
//   status: correct / notReduced / negDenominator / wrong / unreadable / empty（empty・unreadable は採点しない）
// π は予約した1文字（w）に置き換えてから NyushiCore.gradeValue に渡し、表示では π に戻す。
var ANGLE_PI_CHAR = 'w';
var ANGLE_UNITS = {
  angle: ['^{\\circ}', '^\\circ', '\\degree', '°', '^{°}', '^°', '度'],
  length: ['cm'],
  volume: ['\\mathrm{cm}^{3}', '\\mathrm{cm}^3', '\\text{cm}^{3}', '\\text{cm}^3', '\\textrm{cm}^{3}', '\\textrm{cm}^3', '\\operatorname{cm}^{3}', '\\operatorname{cm}^3', 'cm^{3}', 'cm^3'],
  sqm: ['\\mathrm{m}^{2}', '\\mathrm{m}^2', '\\text{m}^{2}', '\\text{m}^2', '\\textrm{m}^{2}', '\\textrm{m}^2', '\\operatorname{m}^{2}', '\\operatorname{m}^2', 'm^{2}', 'm^2'],
  meter: ['\\mathrm{m}', '\\text{m}', '\\textrm{m}', '\\operatorname{m}', 'm'],
  area: ['\\mathrm{cm}^{2}', '\\mathrm{cm}^2', '\\text{cm}^{2}', '\\text{cm}^2', '\\textrm{cm}^{2}', '\\textrm{cm}^2', '\\operatorname{cm}^{2}', '\\operatorname{cm}^2', 'cm^{2}', 'cm^2']
};
var ANGLE_UNIT_RE = {
  volume: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*(?:\^\s*\{?\s*3\s*\}?|³)\s*$/,
  area: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*(?:\^\s*\{?\s*2\s*\}?|²)\s*$/,
  sqm: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*m\s*\}|(?<![A-Za-z\\{])m)\s*(?:\^\s*\{?\s*2\s*\}?|²)\s*$/, // m²（この問題では使わない単位）
  length: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*$/,
  meter: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*m\s*\}|(?<![A-Za-z\\{])m)\s*$/, // m（この問題では使わない単位）
  angle: /(?:\^\s*\{?\s*(?:\\circ|°)\s*\}?|\\degree|°|度|\\text\{\s*度\s*\})\s*$/
};
var ANGLE_MESSAGES = {
  empty: '答えを入力してから決定しよう。',
  reserved: '使えない文字が入っているよ。数と π（ボタン）で答えを入力しよう。',
  command: '使えない入力が入っているよ。数・π・分数のボタンで答えを入力しよう。',
  piOrder: '書き方：数は π の前に書こう（例：6π）。',
  piTimes: '書き方：× や・を省いて、6π のように書こう。',
  piOne: '書き方：1π は π と書こう。',
  piPower: '書き方：π に ^1 などの指数は付けないで、6π のように書こう。',
  piTyped: 'π は π ボタンで入れよう。'
};
// 単位（かっこの中身として読むもの）
var ANGLE_UNIT_SRC = '(?:(?:\\\\(?:text|mathrm|textrm|operatorname)\\{\\s*c?m\\s*\\}|c?m)\\s*(?:\\^\\s*\\{?\\s*[23]\\s*\\}?|[²³])?|\\^\\s*\\{?\\s*(?:\\\\circ|°)\\s*\\}?|\\\\degree|°|度|\\\\text\\{\\s*度\\s*\\})';
var ANGLE_PAREN_UNIT_RE = new RegExp('(?:\\\\left\\s*\\(|\\()\\s*(' + ANGLE_UNIT_SRC + ')\\s*(?:\\\\right\\s*\\)|\\))\\s*(\\^\\s*\\{?\\s*[23]\\s*\\}?|[²³])?\\s*$'); // (cm)^2 のように、かっこの外の指数も単位として読む
var ANGLE_TEXT_PAREN_RE = /\\(?:text|mathrm|textrm)\{\s*\(\s*(cm|度)\s*\)\s*\}\s*(\^\s*\{?\s*[23]\s*\}?|[²³])?\s*$/;
// 入力を読みやすい形にそろえる：∠x=52 → x=52、末尾の (cm²) などのかっこを外す
function angleNormalize(raw) {
  var s = String(raw == null ? '' : raw);
  // 全角の英数字・記号・かっこ（ａ〜ｚ、０〜９、（）、＝ など）と全角の空白を半角にそろえる
  s = s.replace(/[\uFF01-\uFF5E]/g, function (c) { return String.fromCharCode(c.charCodeAt(0) - 0xFEE0); }).replace(/\u3000/g, ' ');
  s = s.replace(/^\s*(?:\\angle|∠)\s*(?=[A-Za-z]\s*=)/, '');
  // 指数の記号なしの cm2・cm3・m2（末尾、またはかっこの中の末尾）を cm^{2} などとして読む
  s = s.replace(/\\(text|mathrm|textrm|operatorname)\{\s*(c?m)\s*([23])\s*\}/g, function (all, cmd, u, d) { return '\\' + cmd + '{' + u + '}^{' + d + '}'; });
  s = s.replace(/((?:\\(?:text|mathrm|textrm|operatorname)\{\s*c?m\s*\})|(?:^|[^A-Za-z\\{])(?:c\s*)?m)\s*([23])(?=\s*(?:\\right\s*\)|\))?\s*$)/, function (all, u, d) { return u.replace(/c\s+m$/, 'cm') + '^{' + d + '}'; });
  s = s.replace(ANGLE_TEXT_PAREN_RE, function (all, u, pw) { return '\\text{' + u + '}' + (pw || ''); });
  s = s.replace(ANGLE_PAREN_UNIT_RE, function (all, u, pw) { return ' ' + u + (pw || ''); }); // \pi(m2) が \pim にならないよう空白をはさむ
  return s;
}
// 単位だけを書いた入力か（数を書いていない）
function angleUnitOnly(s) {
  var t = String(s).replace(/\\[,;:! ]/g, ' ').replace(/\s+$/, '');
  var kinds = ['volume', 'area', 'sqm', 'length', 'meter', 'angle'];
  for (var i = 0; i < kinds.length; i++) {
    if (ANGLE_UNIT_RE[kinds[i]].test(t)) return NyushiCore.isBlank(t.replace(ANGLE_UNIT_RE[kinds[i]], ''));
  }
  return false;
}
function angleUnitKind(answerKind) { return answerKind === 'area' ? 'area' : (answerKind === 'angle' ? 'angle' : 'length'); }
function angleDetectUnit(raw) {
  var s = String(raw).replace(/\\[,;:! ]/g, ' ').replace(/\s+$/, '');
  if (ANGLE_UNIT_RE.volume.test(s)) return 'volume';
  if (ANGLE_UNIT_RE.area.test(s)) return 'area';
  if (ANGLE_UNIT_RE.sqm.test(s)) return 'sqm';
  if (ANGLE_UNIT_RE.length.test(s)) return 'length';
  if (ANGLE_UNIT_RE.meter.test(s)) return 'meter';
  if (ANGLE_UNIT_RE.angle.test(s)) return 'angle';
  return null;
}
// π を予約文字へ。予約文字そのものを打っていたら null（読めない扱い）
function anglePrepare(raw) {
  var s = raw == null ? '' : String(raw);
  var bare = s.replace(/\\[A-Za-z]+/g, '');
  if (/[wWｗＷ]/.test(bare)) return null;
  return s.replace(/\\(?:pi|uppi|varpi)(?![A-Za-z])|\\pi(?=cm)/g, '{' + ANGLE_PI_CHAR + '}').replace(/[π𝜋𝝅]/g, '{' + ANGLE_PI_CHAR + '}');
}
function angleShowPi(latex) { return String(latex || '').replace(new RegExp(ANGLE_PI_CHAR, 'g'), '\\pi '); }
function angleOpts(question, unitKind) {
  var opts = { units: ANGLE_UNITS[unitKind] };
  if (question.answerKind === 'length' || question.answerKind === 'area') { opts.vars = [ANGLE_PI_CHAR]; opts.lhs = []; }
  return opts;
}
function angleAnswerForCore(question) { return question.answerLatex.replace(/\\pi/g, ANGLE_PI_CHAR); }
function angleKindOf(status, kind) {
  if (kind) return kind;
  if (status === 'empty' || status === 'unreadable') return 'incomplete';
  return status;
}
function gradeAnswer(question, raws) {
  var raw = Array.isArray(raws) ? (raws[0] == null ? '' : String(raws[0])) : (raws == null ? '' : String(raws));
  if (!question || !question.answerLatex) throw new Error('gradeAnswer: 問題に answerLatex がありません');
  var unitKind = angleUnitKind(question.answerKind);
  var out = function (r, extra) {
    var o = {
      status: r.status, kind: angleKindOf(r.status, r.kind), reason: r.reason || '', message: r.message || '',
      studentLatex: r.studentLatex ? angleShowPi(r.studentLatex) : '', code: '', hl: []
    };
    if (extra) for (var k in extra) o[k] = extra[k];
    return o;
  };
  if (NyushiCore.isBlank(raw)) return out({ status: 'empty', kind: 'incomplete', reason: 'empty', message: ANGLE_MESSAGES.empty });
  raw = angleNormalize(raw);
  if (angleUnitOnly(raw)) return out({ status: 'empty', kind: 'incomplete', reason: 'unitOnly', message: ANGLE_MESSAGES.empty });
  var isPiQ = question.answerKind === 'length' || question.answerKind === 'area';
  // π の問題で、キーボードで打った pi・p は採点しない（π ボタンで入れてもらう）
  if (isPiQ && /[pPｐＰ]/.test(raw.replace(/\\[A-Za-z]+/g, ''))) return out({ status: 'unreadable', kind: 'incomplete', reason: 'PI_TYPED', message: ANGLE_MESSAGES.piTyped });
  var pre = anglePrepare(raw);
  if (pre === null) return out({ status: 'unreadable', kind: 'incomplete', reason: 'RESERVED', message: ANGLE_MESSAGES.reserved });
  var answer = angleAnswerForCore(question);
  // 単位：問題の単位なら書いても書かなくても○。ほかの単位を書いたら、値を読んだうえで×（単位ちがい）
  var wrote = angleDetectUnit(raw);
  if (wrote && wrote !== unitKind) {
    var rw = NyushiCore.gradeValue(pre, answer, angleOpts(question, wrote));
    if (!NyushiCore.consumes(rw)) return out(rw, { message: /\\|w/.test(rw.message || '') ? ANGLE_MESSAGES.command : rw.message });
    if (rw.status === 'empty') return out(rw, { message: ANGLE_MESSAGES.empty });
    var unitName = unitKind === 'angle' ? '°（度）' : unitKind === 'area' ? 'cm²' : 'cm';
    return out({ status: 'wrong', kind: 'wrong', reason: 'unit', message: '単位を確かめよう。この問題の答えの単位は ' + unitName + ' です。', studentLatex: rw.studentLatex });
  }
  var opts = angleOpts(question, unitKind);
  var r = NyushiCore.gradeValue(pre, answer, opts);
  var msg = r.message || '';
  if (r.status === 'unreadable' || r.status === 'empty') {
    if (/\\|w/.test(msg)) msg = ANGLE_MESSAGES.command;
    if (!msg) msg = ANGLE_MESSAGES.empty;
    return out(r, { message: msg });
  }
  if (r.status === 'notReduced' && r.kind === 'notation' && question.answerLatex.indexOf('\\pi') >= 0) {
    if (r.reason === 'NOTATION_ORDER') msg = ANGLE_MESSAGES.piOrder;
    else if (r.reason === 'NOTATION_TIMES') msg = ANGLE_MESSAGES.piTimes;
    else if (r.reason === 'NOTATION_ONE') msg = /\^/.test(raw) ? ANGLE_MESSAGES.piPower : ANGLE_MESSAGES.piOne;
  }
  if (/w/.test(msg)) msg = '';
  var extra = { message: msg };
  // 誤答の見立て（値が一致したものだけ。一致しなければ一般的な確認ポイント）
  if (r.status === 'wrong' && r.reason === 'value' && question.diagnosticMatchers) {
    for (var i = 0; i < question.diagnosticMatchers.length; i++) {
      var m = question.diagnosticMatchers[i];
      var mm;
      try { mm = NyushiCore.gradeValue(pre, m.value, opts); } catch (e) { continue; }
      if (mm && mm.status !== 'wrong' && NyushiCore.consumes(mm)) { extra.code = m.code; extra.diagnosis = m.message; extra.hl = m.hl || []; break; }
    }
  }
  return out(r, extra);
}
