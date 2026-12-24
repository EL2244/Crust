// The frontiers of the atlas: for each regime one plane of bytes against rung. Points, prices and bounds come from atlas-planes-data.mjs.
import { box } from "./kit.mjs";
import { VERB, SEPARATE, question, rung, rungWidth, patterns, paint, broken } from "./atlas-marks.mjs";
import { BANDS, FROST, RUNG_TEXT, NOT_ASKED, END, panel, price, count } from "./atlas-planes-data.mjs";

const FS = 15, PITCH = 18.5, PAD = 3, MR = 5.4, G = 5, LO = Math.log10(55), HI = Math.log10(END);
const TONE = { ...VERB, list: SEPARATE, proof: SEPARATE };
// The hue tells what becomes of the test. The shape is the family's, and under hide it tells how the nonce is held.
const shape = (p) => (p.test === "hide" ? { pieces: "rime", cipher: "graupel" }[p.nonce] ?? "moulin" : { skip: "short", split: "rime", publish: "gyre", list: "list", proof: "aggregate" }[p.test]);
const rect = (x, y, w, h) => "M" + x.toFixed(1) + " " + y.toFixed(1) + "h" + w.toFixed(1) + "v" + h.toFixed(1) + "h" + (-w).toFixed(1) + "Z";
const faint = (f) => (f.theme === "dark" ? 0.75 : 0.5);

export function mark(f, x, y, p, big) {
  const c = p.off ? f.c.ink3 : f.tone(TONE[p.test]).line, r = big ? MR + 0.8 : MR;
  if (p.published) return f.circle(x, y, r - 0.6, { fill: "bg", stroke: c, sw: 2, layer: "top" });
  f.circle(x, y, r + 1.6, { fill: "bg", layer: "top" });
  if (p.guess && !p.off) { f.put('<g opacity="0.5">', "top"); f.marker(x, y, shape(p), { r, color: c }); f.put("</g>", "top"); } else f.marker(x, y, shape(p), { r, color: c });
}
const star = (f, x, y, R) => f.poly(Array.from({ length: 8 }, (_, i) => { const r = i % 2 ? R * 0.3 : R, a = -Math.PI / 2 + i * Math.PI / 4; return [x + r * Math.cos(a), y + r * Math.sin(a)]; }), { fill: "ink", sw: 0, layer: "top" });
const ground = (f, x, y, w, h, id, opacity) => f.rect(x, y, w, h, { fill: "url(#" + id + ")", r: 0, layer: "back", opacity });

// The cheapest price reached on each band or on one above it.
const stair = (front) => { const at = {}; let b = null; for (const k of BANDS) { const p = front.find((q) => q.band === k); if (p) b = p.bytes; at[k] = b; } return at; };

// The ways to write an entry, the fullest first. An entry reads name, bytes and setting.
function forms(p, o) {
  const name = (n) => (p.published ? "*" + n + "*" : p.front ? "**" + n + "**" : n), names = [...new Set([p.name, p.brief ?? p.name])];
  const cost = (p.least ? "≥" : p.guess ? "≈" : "") + price(p.bytes), life = p.life ? " ×" + count(p.life) : "", work = p.work ? ", " + p.work : "", from = p.from ? o.arrows[p.from] + " " : "";
  const out = [];
  names.forEach((n, i) => { const k = i * (p.front ? 300 : p.beside ? 0.4 * o.short : o.short);
    if (p.front) { out.push({ a: from + name(n), b: "**" + cost + "**" + work + life, k }); if (life || work) out.push({ a: from + name(n), b: "**" + cost + "**", k: k + (work ? (p.from ? 400 : 3000) : 200) }); }
    else if (p.off) out.push({ a: "(" + name(n) + " " + cost + life + ", " + p.off + ")", k }, { a: "(" + name(n) + " " + cost + ", " + p.off + ")", k: k + 4 }, { a: "(" + name(n) + " " + cost + ", " + p.why + ")", k: k + 20 }, { a: "(" + name(n) + ", " + p.off + ")", k: k + o.bare }, { a: "(" + name(n) + ", " + p.why + ")", k: k + o.bare + 20 }, ...((p.ahead && !p.caveat) || p.published || p.named ? [] : [{ a: "(" + name(n) + " " + cost + ")", k: k + o.bare + 50 }, { a: "(" + name(n) + ")", k: k + 2 * o.bare + 60 }]));
    else if (p.priced) out.push({ a: name(n) + " " + cost + work, k });
    else out.push({ a: name(n) + " " + cost + life, k }, ...(p.sides ? [{ a: name(n), b: cost, k: k + 1 }] : []), { a: name(n) + (life || " " + cost), k: k + o.bare }, { a: name(n), k: k + (life ? 2 : 1) * o.bare }); });
  return out.filter((x) => !(p.keep || p.sides) || p.front || x.a.includes(cost) || x.b === cost).filter((x, i) => !out.slice(0, i).some((y) => y.a === x.a && y.b === x.b));
}

// Places the entries of one band on at most o.lines lines. Two close marks may share a label. What does not fit is left out, the least weighty first.
function lay(f, P, k, w, o) {
  const px = (v) => w * (Math.log10(v) - LO) / (HI - LO), m = (s) => f.measure(s, { size: FS }).w, line = stair(P.front)[k] ? px(stair(P.front)[k]) : null, SP = m("a a") - m("aa");
  const fixed = Array.from({ length: o.lines }, () => []);
  if (P.corner?.bands.includes(k)) fixed.forEach((r) => r.push([px(P.corner.from) - 1, px(P.corner.to) + 2, "box"]));
  if (P.yard && k === BANDS.at(-1)) fixed.forEach((r) => r.push([0, 52, "box"]));
  const floor = Math.max(0, ...P.walls.filter((x) => !x.test && x.to && x.bands.includes(k)).map((x) => px(x.to)));
  const bars = P.walls.filter((x) => x.test && x.bands.includes(k)).map((x, i) => { const j = o.lines - 1 - i, z = x.to === null ? w : px(x.to), cut = P.corner?.bands.includes(k) ? px(P.corner.to) : 0, wd = (s) => f.measure(s, { size: 14 }).w;
    const after = line !== null && line < z && wd(x.say.at(-1)) + 18 > line - cut && (x.say.find((s) => z + wd(s) + 12 < w) ?? x.say.at(-1).split(" ")[1]); // the staircase cuts the bar, so its words follow it
    fixed[j].push([0, after ? z + wd(after) + 22 : z + 1, "bar"]); return { ...x, j, x: z, after }; });
  // A way to set a group of marks from x0 to x1: parts of a label at its left, at its right or at both sides.
  const ways = (x0, x1, vs) => { const out = [], wide = (parts) => parts.reduce((a, q) => a + m(q.s) + SP, -SP);
    const R = line !== null && x1 < line - 1 && line - x1 < 18 ? line + 5 : x1 + MR + G, Lx = line !== null && x0 > line + 1 && x0 - line < 20 ? line - 5 : x0 - MR - G;
    for (const v of vs) { const all = [...v.a, ...(v.b ?? [])], ww = wide(all);
      out.push({ k: v.k + (R > x1 + MR + G + 2 ? 80 : 0), a: x0 - MR - 1, z: R + ww, r: all, R }, { k: v.k + (line !== null && x0 > line + 1 && Lx < line ? o.cross ?? 420 : 1), a: Lx - ww, z: x1 + MR + 1, l: all, Lx });
      if (v.b) out.push({ k: v.k + 0.8 + ((line !== null && x0 > line + 1 && Lx < line) || R > x1 + MR + G + 2 ? 150 : 0), a: Lx - wide(v.a), z: R + wide(v.b), l: v.a, r: v.b, Lx, R }); }
    for (const y of out) if (line !== null && ((y.l && y.a < line && line < y.Lx) || (y.r && y.R < line && line < y.z))) { y.k += 900; y.cross = true; }
    // A dominated point keeps its words on dominated ground, clear of the staircase.
    for (const y of out) if (line !== null && x0 > line + 1 && y.l && y.a < line + 5 && !y.l[0].p.off) y.k += 2000;
    for (const y of out) if (y.l && y.a < floor - 4 && floor > 20) y.k += 60;
    return out.filter((y) => y.a > (y.l ? 2 : -6) && y.z < w - (y.r ? 4 : -6)).sort((a, b) => a.k - b.k); };
  const pts = P.points.filter((p) => p.band === k && p.bytes && p.weight).sort((a, b) => b.weight - a.weight).slice(0, 8).sort((a, b) => a.bytes - b.bytes);
  const one = (p) => ({ ps: [p], weight: p.weight, ways: [...ways(px(p.bytes), px(p.bytes), forms(p, o).map((v) => ({ k: v.k, a: [{ s: v.a, p }], b: v.b && [{ s: v.b, p }] }))).map((y) => (p.priced && !y.l ? { ...y, a: y.a + 9 } : y)),
    ...((p.published || p.keep || p.sides) && !p.front && P.at.verifier === "shared" ? [line !== null && line < px(p.bytes) && line > px(p.bytes) - MR - 17 ? { k: p.weight - 200, a: px(p.bytes) - MR - 1, z: px(p.bytes) + MR + 14, mute: true, right: true } : { k: p.weight - 200, a: px(p.bytes) - MR - 13, z: px(p.bytes) + MR + 1, mute: true }] : [])].sort((a, b) => a.k - b.k) });
  const two = (p, q) => ({ ps: [p, q], weight: p.weight + q.weight, ways: ways(px(p.bytes), px(q.bytes), forms(p, o).filter((v) => !v.b).flatMap((v) => forms(q, o).filter((u) => !u.b).map((u) => ({ k: v.k + u.k + 35, a: [{ s: v.a + ",", p }, { s: u.a, p: q }] })))) });
  const close = (i) => i + 1 < pts.length && !pts[i].priced && !pts[i + 1].priced && !pts[i].front && !pts[i + 1].front && px(pts[i + 1].bytes) - px(pts[i].bytes) > 1.5 * MR && px(pts[i + 1].bytes) - px(pts[i].bytes) < 46 && (line === null || (px(pts[i].bytes) < line) === (px(pts[i + 1].bytes) < line));
  const cuts = (i) => (i >= pts.length ? [[]] : [...cuts(i + 1).map((r) => [one(pts[i]), ...r]), ...(close(i) ? cuts(i + 2).map((r) => [two(pts[i], pts[i + 1]), ...r]) : [])]);
  const gap = (p, q) => (p && q ? 12 : p || q ? 6 : 14); let best = { cost: Infinity };
  for (const cut of cuts(0)) { const items = cut.sort((a, b) => b.weight - a.weight), rows = fixed.map((r) => [...r]); let steps = 0;
    const go = (i, cost, put) => { if (cost >= best.cost || steps++ > 2e6) return;
      if (i === items.length) { best = { cost, put }; return; }
      for (const y of items[i].ways) for (let j = 0; j < o.lines; j++) { if (rows[j].some((s) => y.a < s[1] + (s[2] === "bar" ? -MR - 3 : s[2] === "box" ? 2 : s[4] && y.mute ? 3 : gap(s[3], y.l)) && y.z > s[0] - (s[2] === "box" ? 2 : s[4] && y.mute ? 3 : gap(y.r, s[2])))) continue;
        rows[j].push([y.a, y.z, y.l, y.r, y.mute]); go(i + 1, cost + y.k + j * (items[i].ps[0].front ? 3 : 0.4), [...put, { ...y, ps: items[i].ps, j }]); rows[j].pop(); }
      go(i + 1, cost + items[i].weight, put); };
    go(0, 0, []); }
  const out = P.points.filter((p) => p.band === k && p.bytes && p.weight && !best.put.some((q) => q.ps.includes(p)));
  if (out.some((p) => p.front)) throw new Error("no room on the frontier of " + P.id + " for " + out.find((p) => p.front).name);
  if (out.length && f.theme === "light") console.log("  left out of " + P.id + " " + k + ": " + out.map((p) => p.name + " " + price(p.bytes)).join("; "));
  const used = [...new Set([...best.put.map((q) => q.j), ...bars.map((q) => q.j)])].sort(), j = (x) => used.indexOf(x);
  best.put.sort((p, q) => p.a - q.a);
  return { mute: best.put.filter((q) => q.mute).map((q) => q.ps[0]), out, put: best.put.map((q) => ({ ...q, j: j(q.j) })), bars: bars.map((q) => ({ ...q, j: j(q.j) })), n: used.length, SP };
}

// One plane. y is the top of its first band.
function plane(f, P, x, y, w, o) {
  const H = o.lines * PITCH + 2 * PAD, b = box(x, y, w, H * BANDS.length), top = (k) => y + BANDS.indexOf(k) * H, px = (v) => x + w * (Math.log10(v) - LO) / (HI - LO), at = stair(P.front), wide = w > 340;
  const shut = (k) => P.walls.some((v) => !v.test && v.to === null && v.bands.includes(k)) || P.voidBands?.includes(k), taken = [];
  const low = (k) => Math.max(x, ...P.walls.filter((v) => v.floor && v.bands.includes(k)).map((v) => px(v.to)));
  for (const k of BANDS) { if (at[k] && !shut(k)) ground(f, px(at[k]), top(k), b.r - px(at[k]), H, "beaten", faint(f));
    for (const v of P.walls) if (!v.test && v.bands.includes(k)) { const l = v.force === "unless" ? low(k) : x; ground(f, l, top(k), Math.max(0, (v.to === null ? b.r : px(v.to)) - l), H, v.force); } }
  for (let e = 2; e <= 8; e++) { const u = px(10 ** e), [num, unit] = price(10 ** e).split(" ");
    f.line([u, P.voidBands ? top(BANDS[P.voidBands.length]) : b.t], [u, b.b], { stroke: "ink3", sw: 0.7, layer: "back", opacity: e % 3 ? 0.3 : 0.7 }); f.line([u, b.b], [u, b.b + 4], { stroke: "ink3", sw: 1, cap: "butt" });
    const T = { size: 14, anchor: "middle", v: "top", color: "ink2" };
    if (wide) f.text(u, b.b + 9, num + " " + unit, T); else { f.text(u, b.b + 8, num, T); f.text(u, b.b + 23, unit, T); } }
  BANDS.slice(1).forEach((k, i) => { if (!P.voidBands?.includes(k) && !(P.oneRung && !i)) f.line([b.l, top(k)], [b.r, top(k)], { stroke: "ink3", sw: 0.7, layer: "back", opacity: 0.55, dash: i ? undefined : "3 3" }); });
  f.rect(b.l, b.t, b.w, b.h, { stroke: "ink3", sw: 1, r: 2, layer: "back" });
  const steps = (s) => { const q = []; for (const k of BANDS) if (s[k]) { if (!q.length) q.push([b.r, top(k)]); q.push([px(s[k]), top(k)], [px(s[k]), top(k) + H]); } return q; };
  const g = steps(stair(P.carried)); if (g.length && o.carried !== false) f.poly(g, { open: true, stroke: "ink2", sw: 1.3, dash: "5 3", layer: "back", cap: "butt" });
  const s = steps(at); if (s.length) f.poly(s, { open: true, stroke: "ink", sw: 2.5, cap: "butt" });
  const halo = (t, pad = 2, layer = "back") => { const a = Math.max(t.l - pad, x + 1), z = Math.min(t.r + pad, b.r - 1); taken.push(t); f.rect(a, t.cy - 8.6, z - a, 17.2, { fill: "bg", r: 3, layer }); return t; };
  if (P.yard) { f.circle(px(FROST), b.b, 6.5, { fill: "bg", layer: "top" }); f.marker(px(FROST), b.b, "classical", { r: 5.4, color: f.c.ink });
    ["FROST", price(FROST)].forEach((z, i) => halo(f.text(x + 4, b.b - 33 + 16 * i, z, { size: 14, weight: 700 }))); }
  if (P.voidBands) f.rect(x + 0.5, y + 0.5, w - 1, H * P.voidBands.length - 0.5, { fill: "panel", r: 2, layer: "back" });
  if (P.voidBands) f.text(b.cx, (top(P.voidBands[0]) + top(P.voidBands.at(-1)) + H) / 2, P.voidSay, { size: FS, color: "ink2", anchor: "middle", width: w - 56 });
  const left = [], mute = [];
  // An entry with no room for its label may be named under the axis.
  const under = (p) => p.weight >= 260 && (p.published || p.caveat || p.sides || (wide && (!p.off || p.ahead)) || (!P.dashed && p.off && p.ahead));
  for (const k of BANDS) { const n = P.oneRung && k === "1h" ? 2 * o.lines : o.lines, l = lay(f, P, k, w, { ...o, lines: n }); left.push(...l.out); mute.push(...l.mute); const y0 = top(k) + (H * n / o.lines - l.n * PITCH) / 2, row = (j) => y0 + (j + 0.5) * PITCH;
    for (const q of l.bars) { const t = TONE[q.test], cut = P.corner?.bands.includes(k) ? px(P.corner.to) - x : 0, end = Math.min(q.x, at[k] ? px(at[k]) - x : w), say = q.say.find((z) => f.measure(z, { size: 14 }).w + (wide ? 36 : 18) < end - cut) ?? q.say.at(-1);
      f.rect(x + 1, row(q.j) - 7.5, q.x - 1, 15, { fill: "bg", r: 0, layer: "back" }); ground(f, x + 1, row(q.j) - 7.5, q.x - 1, 15, q.force); if (q.to !== null) f.line([x + q.x, row(q.j) - 8.5], [x + q.x, row(q.j) + 8.5], { stroke: "ink2", sw: 1.6, cap: "butt" });
      if (q.after && !q.say.includes(q.after)) halo(f.text(x + (cut + end) / 2, row(q.j), say.split(" ")[0], { size: 14, anchor: "middle", tone: t }), 3);
      halo(q.after ? f.text(x + q.x + 7, row(q.j), q.after, { size: 14, tone: t }) : f.text(x + (cut + end) / 2, row(q.j), say, { size: 14, anchor: "middle", tone: t }), 3); taken.push(box(x, row(q.j) - 9, q.x, 18)); }
    for (const it of l.put) { const cy = row(it.j);
      for (const p of it.ps) { mark(f, px(p.bytes), cy, p, p.front); taken.push(box(px(p.bytes) - MR, cy - MR, 2 * MR, 2 * MR)); }
      if (it.mute) { it.ps[0].letter = "abcdefghjknpqrstuvxyz"[(f.letters = (f.letters ?? 0) + 1) - 1]; halo(f.text(px(it.ps[0].bytes) + (it.right ? MR + 4 : -MR - 4), cy, it.ps[0].letter, { size: 14, anchor: it.right ? "start" : "end", weight: 600, color: "ink2" })); }
      const say = (tx, parts) => { for (const { s, p } of parts) { const t = halo(f.text(tx, cy, s, { size: FS, ...(p.off ? { color: "ink2" } : { tone: TONE[p.test] }) }), 3, it.cross ? "mid" : "back"); if (p.short) broken(f, t.l, t.r, cy + 8.5); tx = t.r + l.SP; } };
      if (it.l) say(x + it.a, it.l); if (it.r) say(x + it.R, it.r); } }
  if (P.corner) { const c = P.corner, a = top(c.bands[0]) + 3, z = top(c.bands.at(-1)) + H - 3, l = px(c.from) + 2, u = px(c.to);
    f.rect(l, a, u - l, z - a, { fill: "bg", r: 4 }); f.rect(l, a, u - l, z - a, { stroke: "ink", sw: 2.2, dash: "7 4.5", r: 4 }); taken.push(box(l, a, u - l, z - a));
    star(f, (l + u) / 2, a + 17, 11);
    ["**" + c.name + "**", "kB and ms"].forEach((t, i) => f.text((l + u) / 2 + (i - 0.5) * (wide ? 19 : 15.5), (a + z) / 2 + 14, t, { size: wide ? FS : 14, anchor: "middle", rotate: -90 })); }
  // The carried frontier is named beside a free stretch of its own.
  s.forEach((p, i) => { const q = s[i + 1]; if (q) taken.push(box(Math.min(p[0], q[0]) - 1, Math.min(p[1], q[1]) - 1, Math.abs(p[0] - q[0]) + 2, Math.abs(p[1] - q[1]) + 2)); });
  if (o.dash && g.length) { const lw = f.measure(o.dash, { size: 14 }).w, spots = [], apart = (u, v) => { const k = BANDS[Math.floor((v - 2 - y) / H)]; return at[k] && px(at[k]) < u; };
    g.forEach((p, i) => { const q = g[i + 1]; if (!q || !i) return;
      if (Math.abs(p[1] - q[1]) < 1) { for (const dy of [10, -10]) for (let cx = Math.max(p[0], q[0]) - lw / 2 - 5; cx > Math.min(p[0], q[0]) + lw / 2 + 5; cx -= 5) if (apart(cx, p[1])) spots.push([cx, p[1] + dy]); }
      else for (let cy = p[1] + 12; cy < q[1] - 10; cy += 4) if (apart(p[0] - lw - 8, cy)) spots.push([p[0] - lw / 2 - 6, cy]); });
    if (apart(b.r - 4, g[0][1])) for (const dy of [-10, 10]) for (let cx = b.r - lw / 2 - 6; cx > g[1][0] + lw / 2; cx -= 5) spots.push([cx, g[0][1] + dy]);
    const free = spots.find(([cx, cy]) => !taken.some((t) => t.l < cx + lw / 2 + 4 && t.r > cx - lw / 2 - 4 && t.t < cy + 7.5 && t.b > cy - 7.5));
    if (free) halo(f.text(free[0], free[1], o.dash, { size: 14, anchor: "middle", color: "ink2" }), 3); }
  // A word for the ground goes where the band is free for the longest stretch.
  const word = (s, ks, span, style) => { const lw = f.measure(s, { size: FS }).w + 10; let best = null;
    for (const k of ks) for (let j = 0; j < 2 * o.lines - 1; j++) { const cy = top(k) + PAD + (j + 1) * PITCH / 2, [l, r] = span(k); if (r - l < lw) continue;
      const cuts = taken.filter((t) => t.t < cy + 10 && t.b > cy - 10).map((t) => [t.l - 3, t.r + 3]).sort((p, q) => p[0] - q[0]); let from = l;
      for (const [p, q] of [...cuts, [r, r]]) { const room = Math.min(p, r) - from, score = Math.min(room, 1.1 * lw) - 3 * Math.abs(j - o.lines + 1) - 2 * ks.indexOf(k); if (room >= lw && (!best || score > best.score)) best = { score, cx: (from + Math.min(p, r)) / 2, cy }; from = Math.max(from, q); } }
    if (best) halo(f.text(best.cx, best.cy, s, { size: FS, anchor: "middle", color: "ink2", ...style }), 3); return best; };
  const edge = (k) => Math.max(x, ...P.walls.filter((v) => !v.test && v.bands.includes(k)).map((v) => (v.to === null ? b.r : px(v.to))));
  for (const v of P.walls) if (!v.test && v.say) word(v.say, v.bands, (k) => [x, edge(k)], { color: "ink" });
  // The condition of the bar on rung 1, or the way round it, stands on its ground.
  if (P.door) { const barred = P.walls.some((v) => v.test && v.bands.includes("1h")), cx = (low(barred ? "1" : "1h") + b.r) / 2, cy = top("1") + (barred ? H / 2 : 0);
    P.door.say.forEach((z, i) => halo(f.text(cx, cy + (i ? 9.5 : -9.5), z, { size: FS, anchor: "middle", color: shut("1") && !i ? "ink" : "ink2" }), 5)); }
  const open = BANDS.filter((k) => !shut(k) && !P.door?.bands.includes(k));
  if (!P.corner) word("*not reached*", [...open].sort((p, q) => Math.abs(BANDS.indexOf(p) - 3.6) - Math.abs(BANDS.indexOf(q) - 3.6)), (k) => [edge(k), at[k] ? px(at[k]) : b.r]);
  if (o.name) { const cx = (px(at["4a"]) + b.r) / 2, cy = top("4a"); ["dominated in bytes", "and rung only"].forEach((z, i) => halo(f.text(cx, cy + (i ? 10 : -10), z, { size: FS, anchor: "middle", color: "ink2" }), 4)); }
  // Under the axis stand the weighty entries that found no room, and those with no price.
  let v = b.b + (wide ? 38 : 54), any = false; const x0 = x;
  const list = (head, ps, word, more) => { if (!ps.length) return; if (any) v += 20; any = true; let u = f.text(x0, v, head, { size: 14, color: "ink2" }).r + 13;
    for (const p of ps) { const z = word(p); if (u + f.measure(z, { size: 14 }).w + (mute.includes(p) ? 51 : 38) > b.r + 6) { u = x0 + 7; v += 20; }
      if (mute.includes(p)) { f.text(u - 6, v, p.letter, { size: 14, weight: 600, color: "ink2" }); u += 13; }
      mark(f, u, v, p); const t = f.text(u + 10, v, z, { size: 14, ...(p.off ? { color: "ink2" } : { tone: TONE[p.test] }) });
      if (p.short) broken(f, t.l, t.r, v + 8);
      u = rung(f, t.r + 5, v, p.band.replace("h", "")).r + 16; }
    if (more) { const z = more + " more not drawn"; if (u + f.measure(z, { size: 14 }).w > b.r + 12) { u = x0 + 7; v += 20; } f.text(u - 7, v, z, { size: 14, color: "ink2" }); } };
  const also = [...mute, ...left.filter((p) => under(p) && forms(p, o).some((z) => f.measure(z.a, { size: 14 }).w < w - 30)).sort((p, q) => q.weight - p.weight)].slice(0, Math.max(/^(separate|lasts.unaided.5)$/.test(P.id) ? 5 : /^lasts.(unaided|majority).25$/.test(P.id) ? 7 : 4, mute.length)), unseen = left.filter((p) => p.published && !also.includes(p)).length;
  list("Also:", also, (p) => [90, 56, 40].map((room) => forms(p, o).find((z) => !z.b && f.measure(z.a, { size: 14 }).w < w - room - (mute.includes(p) ? 12 : 0))).find(Boolean)?.a ?? forms(p, o).at(-1).a);
  const all = P.points.filter((p) => !p.bytes && p.weight).sort((p, q) => p.lead - q.lead), none = all.slice(0, 3);
  list("No price:", none, (p) => (p.published ? "*" + (p.brief ?? p.name) + "*" : p.brief ?? p.name), P.more + all.length - none.length + unseen);
  if (P.note) { v = f.text(x0, any ? v + 12 : v - 8, P.note, { size: 14, color: "ink2", width: w, v: "top" }).b - 6; any = true; }
  return { b, bottom: any ? v + 10 : b.b + (wide ? 26 : 40), top, H };
}

// One row of three planes under its heading. It returns its bottom.
export function row(f, y, L, ids, o) {
  let bottom = 0, first; f.letters = 0;
  ids.forEach((id, j) => { const P = panel(id), x = L.X[j];
    if (o.plain) f.text(x, y + 10, P.setting, { size: FS }); else if (!o.bald) { const h = f.text(x, y + 10, P.head, { size: 17, weight: 700 }); f.text(o.two ? x : h.r + 8, y + (o.two ? 31 : 10.5), P.setting, { size: FS }); }
    const y0 = y + (o.bald ? 0 : o.two ? 46 : 25);
    if (P.void) { const H = (o.lines * PITCH + 2 * PAD) * BANDS.length; f.rect(x, y0, L.w, H, { fill: "panel", stroke: "ink3", sw: 0.9, r: 2 }); f.text(x + L.w / 2, y0 + H / 2, P.void, { size: FS, color: "ink2", anchor: "middle", width: L.w - 70 }); return; }
    const r = plane(f, P, x, y0, L.w, { ...o, name: o.name === j, dash: o.dash?.[j], carried: P.dashed }); bottom = Math.max(bottom, r.bottom); first ??= r; });
  for (const k of BANDS) { const cy = first.top(k) + first.H / 2, x = L.X[0] - 8;
    if (k[0] === "1") f.text(x, cy + (k === "1" ? 2 : -2), k === "1h" ? "any hash" : "oracle", { size: 14, color: "ink2", anchor: "end" });
    if (k !== "1h") rung(f, x - rungWidth(f, k, 14), k === "1" ? first.top(k) : cy, k, { size: 14 }); }
  return bottom;
}
export function heading(f, y, L, q, s, note) {
  f.line([L.l, y], [L.r, y], { stroke: "ink", sw: 1.4 }); let x = L.l; for (const k of q) x = question(f, x, y + 22, k).r + 5;
  f.text(q.length ? x + 5 : x, y + 22, s, { size: 19, weight: 700 }); if (note) f.text(L.r, y + 22.5, note, { size: FS, color: "ink2", anchor: "end" }); return y + 44;
}

// The one key of a plate: the ladder at the left, entries and ground beside it.
export function key(f, y, L, o) {
  patterns(f); f.put('<defs><pattern id="unless" width="11" height="11" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><path d="M2.75 0V11" stroke="' + f.c.ink2 + '" stroke-width="1.3" opacity="0.45"/></pattern></defs>', "back");
  const S = 21, x1 = L.l, x2 = L.l + (L.r - L.l) * 0.385, x3 = L.l + (L.r - L.l) * 0.735, T = { size: FS }, at = (i) => y + 25 + i * S, H = { size: 16, weight: 700 };
  f.text(x1, y, "Rungs: up assumes less", H); f.text(x2, y, "Entries: left is fewer bytes", H); f.text(x3, y, "Ground", H);
  BANDS.forEach((k, i) => { if (i) rung(f, x1, at(i > 1 ? i : 0.5), k, { size: 14 }); f.text(x1 + 34, at(i), RUNG_TEXT[k], T); });
  f.path("M" + (x1 + 29) + " " + (at(0) - 7) + "h-5V" + (at(1) + 7) + "h5", { stroke: "ink3", sw: 1.2 });
  const e = (i, p, s, g, big) => { mark(f, x2 + 7, at(i), { test: "hide", ...p }, big); const t = f.text(x2 + 20, at(i), s, { ...T, ...(p.off ? { color: "ink2" } : { tone: "shared" }) }); f.text(x2 + 84, at(i), g, T); return t; };
  e(0, {}, "ours", ""); mark(f, x2 + 91, at(0), { test: "hide", published: true }); f.text(x2 + 104, at(0), "*as published*", { ...T, tone: "shared" });
  e(1, {}, "**best**", "on the frontier", true); e(2, { guess: true }, "≈ bytes", "with no run, never on it"); e(3, { off: 1 }, "(other)", "size or terms, beside it");
  { const t = e(4, { off: 1 }, "(short)", "of the goal, beside it"); broken(f, t.l, t.r, t.cy + 8.5); }
  f.text(x2, at(5), o.arrows.less + " " + o.arrows.lasts, { ...T, weight: 600, tone: "shared" }); f.path("M" + (x2 + 44) + " " + (at(5) + 7) + "V" + (at(5) - 5) + "H" + (x2 + 70), { stroke: "ink2", sw: 1.3, dash: "5 3", cap: "butt" }); f.text(x2 + 84, at(5), "carried from the next plane", T);
  const g = (i, draw, s) => { draw(x3, at(i) - 8); f.text(x3 + 36, at(i), s, T); };
  g(0, (x, v) => f.path("M" + (x + 4) + " " + (v + 16) + "V" + (v + 9) + "H" + (x + 14) + "V" + (v + 1) + "H" + (x + 27), { stroke: "ink", sw: 2.5, cap: "butt" }), "frontier");
  g(1, (x, v) => paint(f, rect(x, v, 27, 16 + S), "dominated"), "dominated in bytes"); g(2, () => {}, "and rung only");
  g(3, (x, v) => f.rect(x, v, 27, 16, { stroke: "ink3", sw: 1, r: 0 }), "not reached");
  g(4, (x, v) => paint(f, rect(x, v, 27, 16), "proofs", "stock", { k: 0.6 }), "barred for key-free proofs");
  g(5, (x, v) => f.rect(x, v, 27, 16, { fill: "url(#unless)", stroke: "ink2", sw: 1.1, r: 0 }), "the same, with no set-up");
  if (o.attack) g(6, (x, v) => paint(f, rect(x, v, 27, 16), "attack", "stock", { k: 0.5 }), "barred by an attack");
  y = at(o.attack ? 7 : 6) + 8;
  let x = question(f, question(f, x1, y, 5).r + 5, y, 6).r + 10; x = f.text(x, y, "Test:", { ...T, weight: 600 }).r + 20;
  const verbs = [["skip", { test: "skip" }], ["split", { test: "split" }], ["hide, with the nonce in", null], ["pieces", { test: "hide", nonce: "pieces" }], ["shares", { test: "hide" }], ["ciphertexts", { test: "hide", nonce: "cipher" }], ["open", { test: "publish" }], ...(o.attack ? [["list", { test: "list" }], ["proof", { test: "proof" }]] : [])];
  for (const [s, p] of verbs) { if (p) mark(f, x, y, p, true); const near = p?.test === "hide" && s !== "ciphertexts";
    x = f.text(p ? x + 12 : x - 6, y, s, { ...T, weight: 600, tone: TONE[p?.test ?? "hide"] }).r + (!p ? 14 : near ? 16 : 24); }
  return y + 20;
}
// The small print, under the planes.
export function print(f, y, L, few = true) {
  f.line([L.l, y], [L.r, y], { stroke: "ink", sw: 1.4 });
  const T = { size: 14, color: "ink2", width: L.r - L.l, v: "top" }, shared = (work) => "Bytes are sent by the busiest signer per signature, with preprocessing and no cheating. " + work + " The farther rung of signature and machinery counts, and a saving under a fifth makes no step. Open dots give their authors' claims; their places and many of their prices are our reading, and Beskar's price is on a fuller count than Quorus's. A point in brackets stands at another size or level, or on other terms, so dominated ground does not bind it. ";
  if (few === "short") return f.text(L.l, y + 10, shared("Seconds are a party's work.") + "On a ramp and in earned responses an accept bit counts as release. The bar on split counts attempts for one pass, on fresh pieces. The plate of all fourteen planes gives the terms of the bounds.", T).b + 14;
  const n = f.text(L.l, y + 10, shared("Seconds are a party's work, and ×*n* is signatures per key.") + "Where signers send accept bits first (" + (few ? "Rime with bits first, " : "Rime ") + "on a ramp and with earned responses), an attempt counts as released once its bits are set, a weaker notion.\n**Bounds:** that on split counts attempts on fresh pieces for $2^{64}$ signatures, at 750 bytes each, and that on skip holds for plain reductions. The bound at the left edge is 3.2 kB if the proof sets no oracle, or about 1 kB for key-free proofs on a perfectly hidden key part, divided among the honest parties. Proofs that price the leak, and responses formed from $\\mathbf{t}$ or $\\mathbf{w}$, escape the second. A set-up is a key and base transfers from a dealer or from $2T - 1$ holders, and it serves until failed checks use up its transfers.\n**Not asked:** " + NOT_ASKED, T);
  return n.b + 14;
}
// The question that orders the columns.
export function columns(f, y, L, names) {
  f.line([L.l, y], [L.r, y], { stroke: "ink", sw: 1.4 }); y += 22;
  f.text(question(f, L.l, y, 3).r + 10, y, names.text, { size: 17, weight: 700 });
  f.arrow([L.r - 46, y], [L.r, y], { gap: 0, color: "ink2" }); f.text(L.r - 54, y, "relies on less", { size: FS, color: "ink2", anchor: "end" });
  names.options.forEach(([s, g], j) => { const h = f.text(L.X[j], y + 25, s + ":", { size: FS, weight: 700 }); f.text(h.r + 7, y + 25, g, { size: FS, color: "ink2" }); });
  return y + 44;
}
export const sheet = (W, n, gap = 13) => { const l = 18, r = W - 18, x0 = 88, w = (r - x0 - (n - 1) * gap) / n; return { l, r, w, X: Array.from({ length: n }, (_, j) => x0 + j * (w + gap)) }; };
