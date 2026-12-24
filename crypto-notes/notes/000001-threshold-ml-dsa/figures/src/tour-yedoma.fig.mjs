import { figure, SIZE, STROKE } from "./kit.mjs";
const T = String.raw;

// Yedoma's slots. The three parts have 6, 3 and 2 polynomials and 26, 17 and 15 slots, and each dot is one coefficient.
// Both ends of a range are drawn to one scale (196 refused, 512 near), and the middle is squeezed. The ring counts modulo 1021, and 393 residues refuse.
const noise = (k) => { const x = Math.sin(k * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
export default figure({ pad: 12, alt: "Top: of 2,816 hidden values about four lie near an end of their range, and only these can be shifted into the refused band. Middle: ahead, a batch sorts them into 58 secret slots. Bottom: after the message a slot fetches the shift at its secret position, opens it under a mask as v, turns its hidden distance by v and opens a verdict. Checks precede the shifted low part, newly masked, and the response." }, (f) => {
  const head = (x, y, s, o) => f.text(x, y, s, { weight: 600, ...o }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), fill = (t) => f.tone(t).fill;
  const u = 42, gap = 12, X0 = 128, P = [6, 3, 2], J = [26, 17, 15], cols = [9, 6, 5], xs = [X0, X0 + 6 * u + gap, X0 + 9 * u + 2 * gap], X1 = xs[2] + 2 * u;
  const k = 0.07, top = 98, E = 53, M = 36, bot = top + 2 * E + M, b = 196 * k, nr = 512 * k, chip = { size: SIZE.small, stack: false, h: 30 };
  const whisker = (x, y) => { const o = { stroke: "ink", sw: 1.6, layer: "top" }; f.line([x, y - b], [x, y + b], o); for (const s of [-1, 1]) f.line([x - 4, y + s * b], [x + 4, y + s * b], o); };
  const dot = (x, y, r = 4.5) => f.circle(x, y, r, { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" });
  const barred = (draw) => { draw({ fill: "bg", stroke: "none" }); draw({ fill: f.hatch(), stroke: "none", opacity: 0.6 }); draw({ stroke: "ink", sw: 1.2 }); };

  // Near and far.
  f.panel(12, 12, 616, 240); head(28, 33, "Of 2,816 hidden values, about four are near an end");
  { const y = 58, o = { stroke: "ink", sw: 1.6 }; f.line([34, y - 8], [34, y + 8], o); for (const s of [-8, 8]) f.line([30, y + s], [38, y + s], o);
    const a = f.note(48, y, "the key shifts a value by at most 196"); barred((s) => f.rect(a.r + 24, y - 7, 22, 14, { r: 0, ...s })); f.note(a.r + 54, y, "refused after the shift"); }
  small(xs[0] + 3 * u, 84, T`low part of $[\mathbf{w}]$`, { anchor: "middle", tone: "shared" }); small((xs[1] + X1) / 2, 84, T`nonce $[\mathbf{y}]$`, { anchor: "middle", tone: "shared" });
  P.forEach((p, i) => { const x = xs[i], w = p * u, n = 256 * p - [3, 1, 1][i];
    f.rect(x, top, w, bot - top, { fill: fill("shared"), stroke: "shared", sw: 1.3, r: 0 });
    for (const y of [top, bot - b]) barred((s) => f.rect(x, y, w, b, { r: 0, ...s }));
    for (const y of [top + nr, bot - nr]) f.line([x, y], [x + w, y], { stroke: "shared", sw: 1.2, dash: "4 3" });
    let d = ""; for (let j = 0; j < n; j++) d += "M" + (x + 2 + (w - 4) * j / n).toFixed(1) + " " + (top + E + 5 + (M - 10) * noise(j + 3000 * i)).toFixed(1) + "h0";
    f.path(d, { stroke: "shared", sw: 1.4 });
    for (const y of [top + E, bot - E]) { const z = (e) => "M" + (x - e) + " " + y + "h" + e + "q3.5 -4 7 0t7 0".repeat(w / 14) + "h" + e;
      f.path(z(0), { stroke: "shared", sw: 5, cap: "butt" }); f.path(z(2), { stroke: "panel", sw: 2.8, cap: "butt" }); } });
  const near = [[xs[0] + 37, top + 440 * k, 0, 0], [xs[0] + 121, bot - 320 * k, 0, 1], [xs[0] + 205, bot - 150 * k, 0, 2], [xs[1] + 79, top + 260 * k, 1, 0]];
  near.forEach(([x, y]) => { whisker(x, y); dot(x, y); });
  whisker(xs[2] + 50, bot - 545 * k); dot(xs[2] + 50, bot - 545 * k, 3.4);
  const side = (a, z, s, o) => { f.brace([X0 - 4, a], [X0 - 4, z], null, { flip: true }); small(X0 - 24, (a + z) / 2, s, { anchor: "end", ...o }); };
  side(top, top + nr - 1, "near", { weight: 600 }); side(top + nr + 1, bot - nr - 1, "**far**: passes\nfor every $c$"); side(bot - nr + 1, bot, "near", { weight: 600 });

  // The sort.
  const A = 262, sy = A + 22, st = A + 47, q = 17, zy = A + 128;
  f.panel(12, A, 616, 158); head(28, A + 22, "Ahead"); f.note(28, A + 37, "a batch sorts\nnear values\ninto 58 slots", { v: "top" });
  const cell = (i, j) => [xs[i] + (j % cols[i]) * q, st + Math.floor(j / cols[i]) * q], slot = (x, y, full) => { f.rect(x, y, q - 2, q - 2, { fill: fill("shared"), stroke: "shared", sw: 1.1, r: 3 }); if (full) f.circle(x + 7.5, y + 7.5, 4, { fill: "shared" }); };
  P.forEach((p, i) => { for (let j = 0; j < p * 3; j++) f.line([xs[i] + 7 + 14 * j, bot + 4], [xs[i] + 7 + 14 * j, sy - 14], { stroke: "shared", sw: 1, opacity: 0.35 });
    f.step(xs[i] + p * u / 2, sy, i ? "sort" : "read all, sort the near ones", { hard: true, size: SIZE.small, w: p * u, h: 24 });
    for (let j = 0; j < J[i]; j++) slot(...cell(i, j), j < [3, 1, 0][i]); });
  near.forEach(([x, y, i, j]) => { const xx = x + 12; if (y < top + E) f.line([xx, top + E - 4], [xx, bot - E + 4], { stroke: fill("shared"), sw: 6, cap: "butt" });
    f.arrow([x + 3, y], [xx, sy - 12], { via: [[xx, y]], tone: "shared", r: 6, gap: 1.5 });
    const [cx, cy] = cell(i, j); f.arrow([cx + 7.5, sy + 12], [cx + 7.5, cy], { tone: "shared", gap: 1 }); });
  small(xs[0] + 9 * q + 8, st + 25, "they fill\nin secret", { tone: "shared" });
  const gx = 170, g = 16, mx = 366, ox = 524;
  f.rect(X0, zy - 21, X1 - X0, 42, { stroke: "ink3", sw: 1, dash: "3 3", r: 8 }); slot(28, zy - 7.5, true); f.note(50, zy, "holds");
  const pos = f.value(gx - 30, zy, "position", "shared", { ...chip, anchor: "start" }), mask = f.value(mx, zy, "mask", "shared", chip), dm = f.value(X1 - 8, zy, "distance − mask", "shared", { ...chip, anchor: "end" });

  // One slot after the message.
  const B = 430, gy = B + 44, R = 6, C = 8, rr = 2, cc = 2, py = gy + rr * g + g / 2;
  f.panel(12, B, 616, 232); head(28, B + 14, "After the\nmessage", { v: "top", leading: 1.15 });
  const w1 = f.value(28, B + 86, T`$\mathbf{w}_1$`, "public", { size: 16, anchor: "start", w: 62, h: 30 }), c = f.value(28, gy + R * g + 17, "$c$", "public", { size: 16, anchor: "start", w: 62, h: 30 });
  f.arrow(w1.bottom, c.top, { label: "hash", labelColor: "ink2" });
  f.rect(gx, gy, C * g, R * g, { fill: fill("shared"), r: 0 }); f.rect(gx, gy + rr * g, C * g, g, { fill: "shared", r: 0, opacity: 0.2 }); f.rect(gx + cc * g, gy, g, R * g, { fill: "shared", r: 0, opacity: 0.2 });
  for (let i = 0; i <= R; i++) f.line([gx, gy + i * g], [gx + C * g, gy + i * g], { stroke: "shared", sw: 0.7 });
  for (let j = 0; j <= C; j++) f.line([gx + j * g, gy], [gx + j * g, gy + R * g], { stroke: "shared", sw: 0.7 });
  f.rect(gx + cc * g, gy + rr * g, g, g, { fill: "shared", r: 0 }); f.rect(gx, gy, C * g, R * g, { stroke: "ink", sw: STROKE.bold, r: 2 });
  const pick = (x, y, on) => f.rect(x, y, g - 4, g - 4, { fill: on ? "shared" : fill("shared"), stroke: "shared", sw: 1, r: 2 });
  for (let j = 0; j < C; j++) pick(gx + j * g + 2, gy - 17, j === cc);
  for (let i = 0; i < R; i++) pick(gx - 17, gy + i * g + 2, i === rr);
  f.arrow([gx + cc * g + g / 2, pos.b], [gx + cc * g + g / 2, gy - 17], { tone: "shared", gap: 1.5 }); f.arrow([gx - 11, pos.b], [gx - 11, gy + 2], { tone: "shared", gap: 1.5 });
  const cs = f.text(gx + C * g / 2, c.cy, T`$c[\mathbf{s}_2]$ or $c[\mathbf{s}_1]$`, { size: 16, anchor: "middle", tone: "shared" });
  f.arrow(c.right, [cs.l - 4, c.cy]);
  f.circle(mx, py, 11, { fill: fill("shared"), stroke: "shared" }); f.text(mx, py, "+", { anchor: "middle", tone: "shared" }); f.note(mx + 17, py, "mod 1021", { size: SIZE.min });
  f.arrow([gx + cc * g + g, py], [mx - 11, py], { tone: "shared", gap: 0.5, sw: 1.8 }); small((gx + C * g + mx - 14) / 2, py - 13, "shift", { anchor: "middle", tone: "shared" });
  f.arrow(mask.bottom, [mx, py - 11], { tone: "shared", gap: 1.5 });
  const v = f.value(mx, py + 50, "$v$ opens", "public", chip); f.arrow([mx, py + 11], v.top, { tone: "public", gap: 1.5 });
  const oy = B + 96, r = 54, at = (t, s) => [ox + s * Math.sin(2 * Math.PI * t), oy - s * Math.cos(2 * Math.PI * t)], h = 196.5 / 1021, n0 = 0.25, n1 = 0.6;
  f.circle(ox, oy, r, { fill: "bg", stroke: "rule", sw: 14 });
  barred((s) => f.path("M" + at(-h, r + 7) + "A" + (r + 7) + " " + (r + 7) + " 0 0 1 " + at(h, r + 7) + "L" + at(h, r - 7) + "A" + (r - 7) + " " + (r - 7) + " 0 0 0 " + at(-h, r - 7) + "Z", s));
  f.circle(ox, oy, r + 7, { stroke: "ink", sw: STROKE.bold }); f.line(at(0, r - 9), at(0, r + 11), { stroke: "ink", sw: 2 }); f.note(ox, B + 17, "both ends, joined", { anchor: "middle" });
  f.path("M" + at(n0 + 0.02, r) + "A" + r + " " + r + " 0 0 1 " + at(n1 - 0.05, r), { stroke: "public", sw: 2.2 }); f.arrow(at(n1 - 0.066, r), at(n1 - 0.028, r), { tone: "public", sw: 2.2, gap: 0 });
  for (const t of [n0, n1]) { f.circle(...at(t, r), 9, { fill: fill("shared"), stroke: "shared", sw: 1.2, layer: "top" }); f.sign(...at(t, r), "shared"); }
  small(ox, oy - 12, "turn by $v$", { anchor: "middle", tone: "public", weight: 600 }); f.note(ox, oy + 10, "mod 1021", { anchor: "middle", size: SIZE.min });
  f.arrow([X1 - 14, dm.b], at(n0, r + 9), { via: [[X1 - 14, oy]], tone: "shared", gap: 1.5, r: 8 }); f.arrow(v.right, at(0.7, r + 8), { tone: "public", gap: 2 });
  const ver = f.value(X1, B + 205, "verdict opens", "public", { ...chip, anchor: "end" }), out = at(0.43, r + 8); f.arrow(out, [out[0], ver.t], { tone: "public", gap: 1 });
  small(ox - 8, oy + r + 21, "distance + shift stays shut", { tone: "shared", anchor: "end" });
  f.note(28, ver.cy, "Empty slots run too, and pass whatever $v$ is.\nThe low part goes first, and a refusal ends the attempt.");

  // The end of an attempt.
  const Z = 672, y = Z + 52;
  f.panel(12, Z, 616, 76); head(28, Z + 20, "If all 58 verdicts pass, check for lies"); f.legend(446, Z + 11, 176, [["shared", "[shared]"], ["public", "open"]]);
  const c1 = f.gate(28, y, "check", { ...chip, anchor: "start", w: 74 }), low = f.value(c1.r + 18, y, "shifted low part + new mask", "public", { ...chip, anchor: "start" });
  const z = f.value(X1, y, T`$\mathbf{z}$`, "public", { size: 16, anchor: "end", h: 30, w: 48 }), c2 = f.gate(z.l - 18, y, "check", { ...chip, anchor: "end", w: 74 });
  f.arrow(c1.right, low.left, { gap: 2 }); f.arrow(low.right, c2.left, { gap: 2 }); small((low.r + c2.l) / 2 - 4, y, "≤ 55 hints", { anchor: "middle", halo: "panel", size: SIZE.min }); f.arrow(c2.right, z.left, { gap: 2 });
});
