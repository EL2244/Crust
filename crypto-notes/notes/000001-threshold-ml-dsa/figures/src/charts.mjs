// Larger parts: message flows, time lines, the ladder, matrices of axes and plots.
import { box, SIZE, FAMILIES } from "./kit.mjs";

// A message flow that runs down the page. The coordinator stands left and the parties right.
// rows: {send, dir: "down" | "up"} an arrow from or to the coordinator; {party} or {coord} a local step;
// {phase} a heading; {message} the line at which the message arrives. role colours an arrow or step.
export function flow(f, { x, y, w, rows, left = "coordinator", right = "each party $i$", rounds = true }) {
  const gutter = rounds ? 62 : 0, lx = x + gutter + 62, rx = x + w - 118;
  const c = f.coordinator(lx, y + 18, left), p = f.party(rx - 44, y + 18, "", { r: 11 }); f.party(rx - 30, y + 18, "", { r: 11 }); f.party(rx - 16, y + 18, "", { r: 11 });
  f.text(rx + 2, y + 18, right, { size: SIZE.small, weight: 500 });
  let cy = Math.max(c.b, p.b) + 14, round = 0, start = null; const marks = {};
  const top = cy - 10;
  for (const r of rows) {
    if (r.message) { cy += 12; f.line([x, cy], [x + w, cy], { stroke: "ink", sw: 2, dash: "1 6" }); f.text(x + w / 2, cy, r.message, { weight: 600, size: SIZE.small, anchor: "middle", halo: true }); marks.message = cy; cy += 24; }
    else if (r.phase) { f.text(x, cy + 6, r.phase, { size: SIZE.small, weight: 600, color: "ink2" }); cy += 22; }
    else if (r.send) { const h = f.measure(r.send, { size: SIZE.small, width: rx - lx - 24 }).h; cy += h + 8;
      if (r.dir === "down" && start === null) start = cy - h - 6;
      f.arrow(r.dir === "down" ? [lx, cy] : [rx, cy], r.dir === "down" ? [rx, cy] : [lx, cy], { label: r.send, tone: r.role, sw: 1.8, width: rx - lx - 24, dash: r.dash });
      if (r.dir === "up" && rounds && r.round !== false) { round++; const s = start ?? cy - h - 6; f.line([x + gutter - 4, s], [x + gutter - 4, cy + 4], { stroke: "ink3", sw: 2.5 }); f.text(x + gutter - 12, (s + cy + 4) / 2, r.round ?? "round " + round, { size: SIZE.min, color: "ink2", anchor: "end" }); start = null; }
      cy += 14; }
    else { const s = r.party ?? r.coord, cx = r.party ? rx : lx, wmax = r.w ?? (r.party ? 228 : 2 * (lx - x - gutter) + 60), L = f.measure(s, { size: SIZE.small, width: wmax - 28 }), h = Math.max(L.h + 16, 32), bw = L.w + 30;
      const o = { size: SIZE.small, tone: r.role, hard: r.hard, w: bw, h };
      const b = r.gate ? f.gate(cx, cy + h / 2, s, { ...o, w: bw + 26 }) : f.step(r.party ? cx : Math.max(cx, x + gutter + 6 + bw / 2), cy + h / 2, s, o); if (r.id) marks[r.id] = b; cy += h + 10; }
  }
  for (const lane of [lx, rx]) f.line([lane, top], [lane, cy], { stroke: "rule", sw: 2, layer: "back" });
  return { ...box(x, y, w, cy - y), marks, lx, rx };
}

// A time line that runs right, split at the message's arrival. Items: {at, span, label, role, hard}, in units of 0 to 1.
export function timeline(f, { x, y, w, arrival = 0.5, message = "message arrives", before = "offline", after = "online", items, h = 46 }) {
  const ax = x + w * arrival, base = y + 30 + h + 14;
  f.rect(x, y + 22, ax - x, base - y - 22, { fill: "panel", r: 0, layer: "back" });
  f.note(x + 4, y + 8, before, { weight: 600 }); f.note(x + w - 4, y + 8, after, { weight: 600, anchor: "end" });
  f.line([ax, y + 20], [ax, base + 8], { stroke: "ink", sw: 2, dash: "1 6" }); f.text(ax, base + 14, message, { size: SIZE.small, weight: 600, anchor: "middle", v: "top" });
  f.arrow([x, base], [x + w, base], { color: "ink3", gap: 0 });
  const boxes = items.map((it) => (it.gate ? f.gate : f.step).call(f, x + w * (it.at + it.span / 2), y + 30 + h / 2, it.label, { w: w * it.span - 8, h, size: SIZE.small, tone: it.role, hard: it.hard }));
  return { ...box(x, y, w, base + 34 - y), boxes };
}

// The ladder of assumptions. rungs: {name, text, chips}, from the top down.
export function ladder(f, { x, y, w, rungs, textW = 220, gap = 14 }) {
  const railL = x + 6, railR = x + 50, tx = railR + 16, cx = tx + textW + 22; let cy = y; const rows = [];
  for (const r of rungs) {
    const T = f.measure(r.text, { size: SIZE.small, width: textW }), C = f.chips(cx, 0, x + w - cx, r.chips || [], { dry: true }), h = Math.max(T.h + 22, C.h, 44) + 2 * gap;
    if (r.off) { cy += 10; f.line([x, cy], [x + w, cy], { stroke: "ink3", sw: 1, dash: "4 4" }); } else if (rows.length) f.line([tx, cy], [x + w, cy], { stroke: "rule", sw: 1, layer: "back" });
    const mid = cy + h / 2;
    if (!r.off) { f.line([railL, mid], [railR, mid], { stroke: "ink", sw: 4 }); f.circle((railL + railR) / 2, mid, 14, { fill: "bg", stroke: "ink", sw: 2 }); f.text((railL + railR) / 2, mid, r.name, { size: SIZE.small, weight: 700, anchor: "middle" }); }
    const top = mid - (T.h + 22) / 2;
    f.text(tx, top, r.title, { weight: 600, v: "top" }); f.note(tx, top + 22, r.text, { v: "top", width: textW });
    f.chips(cx, mid, x + w - cx, r.chips || [], { v: "middle" });
    rows.push({ ...box(x, cy, w, h), off: r.off }); cy += h;
  }
  const on = rows.filter((r) => !r.off);
  for (const rx of [railL, railR]) f.line([rx, on[0].t + 4], [rx, on[on.length - 1].b - 4], { stroke: "ink", sw: 3, layer: "back" });
  return { ...box(x, y, w, cy - y), rows };
}

// Two axes against each other. cells["row|col"] is {chips}, {barred: label} or {open: label}; a missing cell stays blank.
export function matrix(f, { x, y, w, rows, cols, cells, rowHead = 110, rowTitle, colTitle, size = SIZE.min, minH = 48 }) {
  const cw = (w - rowHead) / cols.length; let cy = y;
  if (colTitle) { f.text(x + rowHead + (w - rowHead) / 2, cy, colTitle, { weight: 600, anchor: "middle", v: "top" }); cy += 26; }
  const hh = Math.max(...cols.map((c) => f.measure(c[1], { size: SIZE.small, weight: 600, width: cw - 8 }).h)) + 12;
  cols.forEach((c, j) => f.text(x + rowHead + cw * (j + 0.5), cy + hh - 8, c[1], { size: SIZE.small, weight: 600, anchor: "middle", v: "bottom", width: cw - 8, tone: c[2] }));
  if (rowTitle) f.text(x, cy + hh - 8, rowTitle, { weight: 600, v: "bottom", width: rowHead - 6 });
  cy += hh; const at = {};
  for (const r of rows) {
    const h = Math.max(minH, f.measure(r[1], { size: SIZE.small, weight: 600, width: rowHead - 12 }).h + 16, ...cols.map((c) => f.chips(0, 0, cw - 12, cells[r[0] + "|" + c[0]]?.chips || [], { dry: true, size, gap: 5 }).h + 16));
    f.text(x, cy + h / 2, r[1], { size: SIZE.small, weight: 600, width: rowHead - 12, tone: r[2] });
    cols.forEach((c, j) => { const k = r[0] + "|" + c[0], cell = cells[k] || {}, bx = x + rowHead + cw * j + 2, b = box(bx, cy + 2, cw - 4, h - 4); at[k] = b;
      if (cell.barred !== undefined) { f.rect(b.x, b.y, b.w, b.h, { fill: f.hatch(), r: 6, opacity: 0.55 }); f.rect(b.x, b.y, b.w, b.h, { stroke: "ink3", sw: 1, r: 6 });
        if (typeof cell.barred === "number") f.badge(b.cx, b.cy, cell.barred); else if (cell.barred) f.text(b.cx, b.cy, cell.barred, { size, anchor: "middle", width: b.w - 16, halo: true }); }
      else if (cell.open !== undefined) { f.rect(b.x, b.y, b.w, b.h, { stroke: "ink2", sw: 1.3, dash: "4 4", r: 6 }); f.text(b.cx, b.cy, cell.open || "open", { size, color: "ink2", anchor: "middle", width: b.w - 12 }); }
      else { f.rect(b.x, b.y, b.w, b.h, { fill: "panel", r: 6, layer: "back" }); if (cell.chips) f.chips(b.x + 4, b.cy, b.w - 8, cell.chips, { v: "middle", anchor: "middle", size, gap: 5 }); } });
    cy += h;
  }
  return { ...box(x, y, w, cy - y), at };
}

export const bytes = (v) => { const u = ["B", "kB", "MB", "GB"], k = Math.max(0, Math.min(3, Math.floor(Math.log10(v) / 3 + 1e-9))); return +(v / 1000 ** k).toPrecision(3) + " " + u[k]; };

// A plot with linear or logarithmic axes. An axis is {min, max, log, label, ticks, format}.
// A line is {points, family or color, label, dash, area}, and a role such as "secret" serves as a family there.
// A point is {x, y, family, label, side, hollow}: filled means measured, and hollow means computed or cited.
export function plot(f, { x, y, w, h, X, Y, points = [], lines = [], bands = [], left = 62, bottom = 50 }) {
  const a = box(x + left, y + 26, w - left - 6, h - bottom - 26);
  const map = (A, lo, hi) => (v) => { const g = A.log ? Math.log10 : (t) => t; return lo + (hi - lo) * (g(v) - g(A.min)) / (g(A.max) - g(A.min)); };
  const px = map(X, a.l, a.r), py = map(Y, a.b, a.t);
  const ticks = (A) => A.ticks ?? (A.log ? Array.from({ length: Math.floor(Math.log10(A.max) + 1e-9) - Math.ceil(Math.log10(A.min) - 1e-9) + 1 }, (_, i) => 10 ** (Math.ceil(Math.log10(A.min) - 1e-9) + i))
    : Array.from({ length: 6 }, (_, i) => A.min + i * (A.max - A.min) / 5));
  for (const b of bands) { const x0 = px(b.x0 ?? X.min), x1 = px(b.x1 ?? X.max), y0 = py(b.y1 ?? Y.max), y1 = py(b.y0 ?? Y.min);
    f.rect(x0, y0, x1 - x0, y1 - y0, { fill: b.barred ? f.hatch() : b.tone ? f.tone(b.tone).fill : "panel", r: 0, layer: "back", opacity: b.barred ? 0.45 : undefined });
    if (b.label) f.note(x0 + (x1 - x0) * (b.fx ?? 0.5), y0 + (y1 - y0) * (b.fy ?? 0.5), b.label, { anchor: "middle", halo: !!b.barred, width: b.width ?? x1 - x0 - 12 }); }
  for (const t of ticks(X)) { f.line([px(t), a.t], [px(t), a.b], { stroke: "rule", sw: 1, layer: "back" }); f.text(px(t), a.b + 8, (X.format ?? String)(t), { size: SIZE.min, color: "ink2", anchor: "middle", v: "top" }); }
  for (const t of ticks(Y)) { f.line([a.l, py(t)], [a.r, py(t)], { stroke: "rule", sw: 1, layer: "back" }); f.text(a.l - 8, py(t), (Y.format ?? String)(t), { size: SIZE.min, color: "ink2", anchor: "end" }); }
  f.line([a.l, a.b], [a.r, a.b], { stroke: "ink3" });
  f.text(a.cx, y + h, X.label, { size: SIZE.small, weight: 500, anchor: "middle", v: "bottom" }); f.text(x, y, Y.label, { size: SIZE.small, weight: 500, v: "top" });
  for (const l of lines) {
    if (l.area) f.poly([[px(l.points[0][0]), a.b], ...l.points.map((p) => [px(p[0]), py(p[1])]), [px(l.points[l.points.length - 1][0]), a.b]], { fill: l.family ?? l.color, sw: 0, opacity: 0.16 });
    f.poly(l.points.map((p) => [px(p[0]), py(p[1])]), { open: true, stroke: l.family ?? l.color ?? "ink2", sw: l.sw ?? 2, dash: l.dash });
    if (l.label) { const e = l.points[l.at ?? l.points.length - 1]; f.text(px(e[0]) + (l.dx ?? 0), py(e[1]) + (l.dy ?? -12), l.label, { size: SIZE.small, weight: 600, tone: l.family, anchor: l.anchor ?? "end", halo: true }); } }
  for (const p of points) { const cx = px(p.x), cy = py(p.y), ours = FAMILIES[p.family].tone !== "plain"; f.marker(cx, cy, p.family, { r: 6.5, hollow: p.hollow, edge: "bg" });
    if (p.label) { const s = p.side ?? "right", d = 11, o = { size: SIZE.small, weight: ours ? 600 : 400, tone: ours ? p.family : undefined, color: "ink2", width: p.width, halo: true };
      const q = s === "left" ? [cx - d, cy, { anchor: "end" }] : s === "above" ? [cx, cy - d, { anchor: "middle", v: "bottom" }] : s === "below" ? [cx, cy + d, { anchor: "middle", v: "top" }] : [cx + d, cy, {}];
      f.text(q[0] + (p.dx ?? 0), q[1] + (p.dy ?? 0), p.label, { ...o, ...q[2] }); } }
  return { ...box(x, y, w, h), px, py, area: a };
}

// Samples a function for a line of a plot, such as a density.
export const curve = (g, a, b, k = 120) => Array.from({ length: k + 1 }, (_, i) => { const t = a + (b - a) * i / k; return [t, g(t)]; });

// A number line. cells: the width of rounding cells; spans: {from, to, role, label, below}; marks: {at, label, role, below}.
export function numberline(f, { x, y, w, min, max, cells, offset = 0, spans = [], marks = [], h = 26 }) {
  const px = (v) => x + w * (v - min) / (max - min);
  if (cells) for (let i = Math.floor((min - offset) / cells), v = offset + i * cells; v < max; i++, v += cells) {
    const a = Math.max(v, min), b = Math.min(v + cells, max);
    if (((i % 2) + 2) % 2) f.rect(px(a), y - h / 2, px(b) - px(a), h, { fill: "panel", r: 0, layer: "back" });
    if (v > min) f.line([px(v), y - h / 2], [px(v), y + h / 2], { stroke: "ink3", sw: 1 });
  }
  f.line([x, y], [x + w, y], { stroke: "ink2" });
  for (const s of spans) { const t = f.tone(s.role); f.rect(px(s.from), y - 6, px(s.to) - px(s.from), 12, { fill: t.fill, stroke: t.line, sw: 1.3, r: 3 });
    if (s.label) f.brace([px(s.from), y + (s.below ? 1 : -1) * (h / 2 + 2)], [px(s.to), y], s.label, { tone: s.role, flip: !s.below }); }
  for (const m of marks) { f.circle(px(m.at), y, 5, { fill: m.role ?? "ink", stroke: "bg", sw: 1.5, layer: "top" });
    if (m.label) f.text(px(m.at), y + (m.below ? 1 : -1) * (h / 2 + 6), m.label, { size: SIZE.small, anchor: "middle", v: m.below ? "top" : "bottom" }); }
  return { ...box(x, y - h / 2, w, h), px };
}

// The integers modulo q as a ring, with 0 at the top. arcs: {from, to, role, label}; marks: {at, role, label}; units are turns.
export function ring(f, { cx, cy, r, arcs = [], marks = [], label }) {
  const at = (t, R) => [cx + R * Math.sin(2 * Math.PI * t), cy - R * Math.cos(2 * Math.PI * t)];
  const put = (t, s, tone) => { const p = at(t, r + 16), sx = Math.sin(2 * Math.PI * t), cy2 = Math.cos(2 * Math.PI * t);
    f.text(p[0], p[1], s, { size: SIZE.small, tone, anchor: sx > 0.3 ? "start" : sx < -0.3 ? "end" : "middle", v: Math.abs(sx) > 0.3 ? "middle" : cy2 > 0 ? "bottom" : "top" }); };
  const b = f.circle(cx, cy, r, { stroke: "rule", sw: 8 });
  for (const a of arcs) { const full = a.to - a.from >= 1, p = at(a.from, r), q = at(a.to, r);
    if (full) f.circle(cx, cy, r, { stroke: a.role, sw: 8 }); else f.path("M" + p + "A" + r + " " + r + " 0 " + (a.to - a.from > 0.5 ? 1 : 0) + " 1 " + q, { stroke: a.role, sw: 8, cap: "butt" });
    if (a.label) put((a.from + a.to) / 2, a.label, a.role); }
  for (const m of marks) { const p = at(m.at, r); f.circle(p[0], p[1], 6, { fill: m.role ?? "ink", stroke: "bg", sw: 1.5, layer: "top" }); if (m.label) put(m.at, m.label); }
  if (label) f.text(cx, cy, label, { anchor: "middle", width: 1.5 * r });
  return { ...b, at };
}
