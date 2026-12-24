import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// One gate message of the engine for large groups, among 100 parties with 33 corrupt and 17 slots.
// The bytes of the second panel are the images of the bits under the maps of the specification, high bit first.
// In the third panel the dealer comes last: 34 stream points and its own point lie on the polynomial, and the others take a correction.
const noise = (k) => { const x = Math.sin(k * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
const me = 80, bad = new Set([...Array(99).keys()].filter((j) => j !== me).sort((p, q) => noise(p + 900) - noise(q + 900)).slice(0, 33));
export default figure({ alt: "Among 100 parties with 33 corrupt, a polynomial of degree 49 holds 17 bytes. Four bits ride in each, so one product gives four ANDs. Dealers and parties read the points of a mask from pair keys, at full degree and at degree 49. The coordinator gets corrections, and the dealings are mixed. Each party sends one masked byte. The coordinator reads 17 masked bytes and returns points to all but 33. The new points hold 68 ANDs." }, (f) => {
  const head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), fill = (t) => f.tone(t).fill;
  const sx = (s) => 36 + s * 11.5, px = (j) => 252 + j * 3.62, L = sx(0), R = px(99), u = (x) => (x - L) / (R - L);
  const a = (x) => Math.sin(u(x) * 12.5 + 0.6), b = (x) => Math.sin(u(x) * 14 + 2.3), m = (x) => Math.sin(u(x) * 12 + 4.2) * 0.75 + Math.sin(u(x) * 5 + 1) * 0.25;
  const ab = (x) => 1.5 * a(x) * b(x) - 0.75 * Math.cos(u(x) * 1.5 + 1.7);
  // Small marks of one style are gathered into one path.
  const marks = new Map(), r1d = (v) => +v.toFixed(1), mark = (o, d) => { const k = JSON.stringify(o); marks.set(k, (marks.get(k) ?? "") + d); };
  const cell = (x, y, w, h, full, tone) => mark({ fill: full ? tone : fill(tone), stroke: tone, sw: 0.9, layer: "top" }, "M" + r1d(x) + " " + r1d(y) + "h" + w + "v" + h + "h" + -w + "Z");
  const wave = (g, y, h) => { const p = []; for (let x = L; x <= R; x += 3) p.push([x, y - h * g(x)]); f.poly(p, { open: true, stroke: "shared", sw: 1.5 }); };
  const slot = (x, y, o = {}) => f.rect(x - 4, y - 4, 8, 8, { fill: fill("shared"), stroke: "shared", sw: 1.5, r: 1.5, layer: "top", ...o });
  const dot = (j, y, r = 1.75) => mark({ stroke: bad.has(j) ? "ink" : "secret", sw: 2 * r, layer: "top" }, "M" + r1d(px(j)) + " " + r1d(y) + "h0.01");
  const lane = (g, y, h) => { wave(g, y, h); for (let s = 0; s < 17; s++) slot(sx(s), y - h * g(sx(s))); for (let j = 0; j < 100; j++) dot(j, y - h * g(px(j))); };
  // A byte is eight cells, and a filled cell is a 1.
  const byte = (x, y, v, tone, h = 16) => { [...v].forEach((d, k) => f.rect(x + k * 12, y - h / 2, 10, h, { fill: d === "1" ? tone : fill(tone), stroke: tone, sw: 1, r: 1.5 })); return { l: x, r: x + 94, cx: x + 47, t: y - h / 2, left: [x, y], right: [x + 94, y] }; };
  const bits = (x, y, v) => { [...v].forEach((d, k) => { f.rect(x + k * 25, y - 12, 22, 24, { fill: fill("shared"), stroke: "shared", sw: 1.3, r: 4 }); small(x + k * 25 + 11, y, d, { anchor: "middle" }); }); return { left: [x, y], right: [x + 97, y], cx: x + 48.5 }; };
  // One column for each slot.
  const grid = (x, y, rows, ch, tone, bit) => { for (let s = 0; s < 17; s++) for (let r = 0; r < rows; r++) cell(x + s * 13, y + r * ch, 10, ch, bit(s, r), tone); return { l: x, r: x + 218, cx: x + 109, t: y, b: y + rows * ch, cy: y + rows * ch / 2 }; };

  // Many values on a polynomial.
  const y1 = 64, y2 = 108;
  f.panel(12, 12, 616, 140); head(34, "A polynomial holds 17 values");
  lane(a, y1, 9); lane(ab, y2, 9);
  small(R, 40, "degree 33 + 16 = 49", { anchor: "end", tone: "shared" }); small(R, 86, "a product of two: degree 98", { anchor: "end", tone: "shared" });
  small((sx(0) + sx(16)) / 2, 136, "17 slots", { anchor: "middle", tone: "shared" }); { const c = f.note(R, 136, "33 corrupt", { anchor: "end" }), h = f.note(c.l - 26, 136, "points of 100 parties,", { anchor: "end" }); f.circle(c.l - 10, 136, 4, { fill: "ink" }); f.circle(h.l - 10, 136, 4, { fill: "secret" }); }

  // Many bits in a value.
  const Y = 164, r1 = Y + 54, r2 = Y + 86, rm = (r1 + r2) / 2;
  f.panel(12, Y, 616, 110); head(Y + 22, "Four bits ride in a byte");
  const p = bits(28, r1, "1101"), q = bits(28, r2, "1011"), bp = byte(160, r1, "01100011", "shared"), bq = byte(160, r2, "11010001", "shared");
  f.arrow(p.right, bp.left); f.arrow(q.right, bq.left);
  const X = f.step(306, rm, T`$\times$`, { hard: true, w: 34, h: 34 });
  f.arrow(bp.right, [X.l, rm - 7]); f.arrow(bq.right, [X.l, rm + 7]);
  const z = byte(362, rm, "11000111", "shared"), o = bits(504, rm, "1001"); f.arrow(X.right, z.left); f.arrow(z.right, o.left);
  f.note(z.cx, rm + 25, T`one product in $\mathrm{GF}(256)$`, { anchor: "middle" }); small(o.cx, rm + 25, "four ANDs", { anchor: "middle", tone: "shared", weight: 600 });
  { const x = sx(16), y = y2 - 9 * ab(x); slot(x, y, { fill: "shared" }); for (const [d, e] of [[-2, z.l], [5, z.r]]) f.line([x + d, y + 5], [e, z.t - 3], { stroke: "ink3", sw: 1, dash: "3 3" }); }

  // The masks.
  const D = 286, yk = D + 25, ya = D + 82, yb = D + 144;
  f.panel(12, D, 616, 208); head(D + 22, "Masks are dealt on pair keys");
  f.rect(px(me) - 4, yk + 10, 8, yb + 24 - yk - 10, { fill: fill("secret"), stroke: "secret", sw: 0.8, r: 4 });
  const dealer = f.party(372, yk, "", { r: 10 }), party = f.party(px(me), yk, "", { r: 10 }), key = f.value((372 + px(me)) / 2, yk, "pair key", "secret", { size: SIZE.small, h: 26 });
  f.note(dealer.l - 6, yk, "dealer", { anchor: "end" }); f.note(party.r + 6, yk, "a party");
  f.line(dealer.right, key.left, { stroke: "secret" }); f.line(key.right, party.left, { stroke: "secret" });
  f.arrow(key.bottom, [px(me) - 4, yk + 30], { via: [[key.cx, yk + 30]], tone: "secret", gap: 1, r: 6 }); small(px(me) + 10, yk + 30, "its points", { tone: "secret" });
  for (let s = 0; s < 17; s++) { const t = ya - 11 * (2 * noise(s + 300) - 1), w = yb - 11 * m(sx(s)); f.line([sx(s), t], [sx(s), w], { stroke: "shared", sw: 1, dash: "2 3" }); slot(sx(s), t); slot(sx(s), w); }
  for (let j = 0; j < 100; j++) dot(j, ya - 13 * (2 * noise(j + 40) - 1), j === me ? 3 : 1.75);
  wave(m, yb, 11);
  for (let j = 0; j < 100; j++) { const y = yb - 11 * m(px(j)), off = j < 34 || j === 99 ? 0 : j === me ? 15 : (noise(j + 700) > 0.5 ? 1 : -1) * (5 + 9 * noise(j + 800));
    if (off) mark({ stroke: "public", sw: j === me ? 2.8 : 1.6, cap: "butt" }, "M" + r1d(px(j)) + " " + r1d(y) + "v" + r1d(off)); dot(j, y + off, j === me ? 3 : 1.75); }
  small((sx(0) + sx(16)) / 2, yk + 30, "random bytes", { anchor: "middle", tone: "shared" }); small((sx(0) + sx(16)) / 2, (ya + yb) / 2, "four bits of each", { anchor: "middle", tone: "shared", halo: "panel" });
  small(px(0), yk + 30, "full degree: no corrections", { tone: "shared" }); small(px(0), yb - 30, "degree 49", { tone: "shared" });
  f.step(28, D + 184, "8 · 100 dealings mix into 8 · 67 masks", { size: SIZE.small, anchor: "start", h: 28 });
  const cor = small(596, D + 184, "corrections: **a second byte** per mask", { anchor: "end", tone: "public" });

  // The gate.
  const G = 506, bx = 190, ys = [56, 77, 102, 134, 155, 180].map((y) => G + y), c0 = 378, c1 = 618;
  f.panel(12, G, 616, 234); head(G + 22, T`One byte serves $17 \cdot 4 = 68$ gates`);
  const B = [["10110010", "secret"], ["01110111", "secret"], ["11000101", "public"], ["01101001", "public"], ["11100011", "secret"], ["10001010", "secret"]].map(([v, t], i) => byte(bx, ys[i], v, t));
  [[0, "product of two points"], [1, "− mask, full degree"], [4, "+ mask, uncorrected"], [5, "new point, degree 49"]].forEach(([i, s]) => small(bx - 10, ys[i], s, { anchor: "end", tone: "secret" }));
  { const e = f.party(38, (ys[2] + ys[3]) / 2, "", { r: 10 }); small(e.r + 7, e.cy, "each party", { weight: 600 }); }
  for (const i of [1, 4]) f.line([bx - 5, ys[i] + 12.5], [bx + 99, ys[i] + 12.5], { stroke: "ink2" });
  f.rect(c0, G + 22, c1 - c0, 140, { fill: "bg", stroke: "ink2", dash: "4 3", r: 4, sw: 1.5 });
  small(c0 + 11, G + 22, "coordinator", { weight: 600, halo: "panel" });
  // The four bits of a masked byte are its parities under the rows of the map out.
  const masked = (s) => Math.floor(256 * noise(s + 61)), out = (s, r) => [...([39, 59, 45, 207][r] & masked(s)).toString(2)].filter((d) => d === "1").length % 2;
  const g1 = grid(c0 + 11, G + 56, 8, 4, "public", (s, r) => masked(s) >> (7 - r) & 1), g2 = grid(c0 + 11, G + 112, 4, 6.5, "public", out);
  small(g1.l, G + 44, "all 100 give 17 masked bytes", { size: SIZE.min }); small(g1.l + 24, G + 100, "four bits each, laid out anew", { size: SIZE.min }); small(g1.l, G + 150, "shares them, less corrections", { size: SIZE.min });
  f.arrow([g1.l + 5, g1.b], [g1.l + 5, g2.t], { tone: "public", gap: 2 });
  f.arrow(B[2].right, [c0, ys[2]], { tone: "public", sw: 2 }); small((B[2].r + c0) / 2 + 2, ys[2] - 13, "one byte", { anchor: "middle", tone: "public", weight: 600 });
  f.arrow([c0, ys[3]], B[3].right, { tone: "public", sw: 2 }); small((B[3].r + c0) / 2 + 4, ys[3] + 14, "one point", { anchor: "middle", tone: "public" });
  f.arrow([cor.r + 4, D + 184], [610, G + 22], { via: [[610, D + 184]], tone: "public", sw: 2, gap: 1, r: 6 });
  const g3 = grid(c0 + 11, ys[5] - 8, 4, 6.5, "shared", (s, r) => (s === 16 ? r % 3 === 0 : noise(s * 4 + r + 500) > 0.72)); f.arrow([B[5].r, ys[5]], [g3.l, ys[5]], { tone: "shared", dash: "3 4" });
  small(g3.cx, g3.b + 17, "all new points hold **68 ANDs**", { anchor: "middle", tone: "shared" });
  f.legend(28, g3.b + 8, 360, [["shared", "shared"], ["secret", "secret"], ["public", "coordinator sees it"]], { gap: 12 });
  for (const [k, d] of marks) f.path(d, JSON.parse(k));
});
