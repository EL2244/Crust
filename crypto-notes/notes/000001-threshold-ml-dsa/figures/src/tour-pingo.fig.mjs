import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Five signers, two of them corrupt. A lane follows one signer and stands at its place on each polynomial. The place 0 lies left of lane 1.
// The curves have the true degrees (2, 2 and 4), and three halvings stand for nine.
export default figure({ alt: "Five lanes follow five signers, two corrupt. Share: signer 1 sums over its six seeds, one of which the corrupt parties lack, and sends x plus this sum r. All then hold points of x. Fold: halvings on points leave a check value, zero for honest draws. Encrypt: for each encrypted response, only its key plus a random factor times the check value opens. Honest draws open three responses and show only the sum z. After a false draw the honest response stays shut." }, (f) => {
  const X = (t) => 212 + 76 * t, J = [1, 2, 3, 4, 5], bad = [2, 3], fill = (t) => f.tone(t).fill, G = X(1) - 42;
  const head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o });
  const through = (ps) => (t) => ps.reduce((s, [u, y]) => s + y * ps.reduce((m, [v]) => v === u ? m : m * (t - v) / (u - v), 1), 0);
  const curve = (p, o, b = 5.3) => f.poly(Array.from({ length: 64 }, (_, i) => [X(b * i / 63), p(b * i / 63)]), { open: true, ...o });
  const dot = (x, y, tone, r = 6) => f.circle(x, y, r, { fill: tone, stroke: "bg", sw: 1.8, layer: "top" });
  const lanes = (a, b) => J.forEach((j) => f.rect(X(j) - 33, a, 66, b - a, { fill: "bg", r: 6, layer: "back" }));
  const zero = (a, b) => f.line([X(0), a], [X(0), b], { stroke: "ink3", sw: 1.2, dash: "3 3" });
  const lock = (x, y, open, faint) => { const r = 6.5, tone = faint ? "ink3" : "encrypted", o = { layer: "top" }, lift = open ? 4 : 0;
    f.circle(x, y, 14, { fill: "bg", stroke: tone, sw: open ? 1.3 : 2.4, ...o });
    f.path("M" + (x - 4) + " " + (y + (open ? -4.5 : 0)) + "V" + (y - 3 - lift) + "a4 4 0 0 1 8 0V" + y, { stroke: tone, sw: 1.8, ...o });
    f.rect(x - r, y - 1, 2 * r, 9.5, { fill: open ? "bg" : tone, stroke: tone, sw: 1.6, r: 1.8, ...o }); };

  // Share. A row is a seed, and a star marks each of its three holders.
  f.panel(12, 12, 616, 284); lanes(19, 289); head(36, "Share: mask by seeds");
  J.forEach((j) => f.party(X(j), 37, String(j), { r: 13.5, corrupt: bad.includes(j) }));
  const row = (y, pair, faint, hot) => { const own = J.filter((j) => !pair.includes(j));
    f.line([X(own[0]), y], [X(own[2]), y], { stroke: faint ? "rule" : "seed", sw: hot ? 2.4 : 1.1 });
    own.forEach((j) => f.marker(X(j), y, "seed", { r: faint ? 3.4 : 5, color: faint ? f.c.ink3 : undefined })); };
  [2, 3, 4, 5].forEach((j, k) => row(62 + 9 * k, [1, j], true));
  f.note(G, 76, "four seeds left out", { anchor: "end" });
  const y6 = 110, p6 = 14.5, e6 = y6 + 5 * p6 + 10;
  f.rect(X(1) - 18, y6 - 15, 36, e6 - y6 + 19, { fill: fill("secret"), stroke: "secret", sw: 1.5, r: 10 });
  J.forEach((j) => f.rect(X(j) - 12, y6 - 10, 24, e6 - y6 + 10, { stroke: "shared", sw: 1, r: 8 }));
  [[2, 3], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5]].forEach((p, k) => row(y6 + p6 * k, p, false, !k));
  bad.forEach((j) => f.circle(X(j), y6, 6.5, { fill: "bg", stroke: "ink", sw: 1.5, dash: "2.5 2.2" }));
  small(G, y6, "the cheaters lack this seed", { anchor: "end", weight: 600 });
  const yb = 218, o = { anchor: "start", h: 28, size: 16 }, x = f.value(28, yb, "$x$", "secret", { ...o, w: 48 }), r = f.value(98, yb, "$r$", "secret", { ...o, w: 48 }), v = f.value(168, yb, "$x + r$", "public", { ...o, w: 78 });
  f.text(87, yb, "$+$", { anchor: "middle" }); f.arrow(r.right, v.left, { gap: 1.5, tone: "public" });
  f.arrow([X(1) - 18, e6 - 12], r.top, { via: [[r.cx, e6 - 12]], tone: "secret", sw: 1.8, gap: 1 });
  small(G, e6 - 40, "signer 1 sums over\nthe six that it holds", { anchor: "end", tone: "secret" });
  f.line(v.right, [X(5), yb], { stroke: "public", sw: 1.8 });
  const px = through([[0, 258], [2.6, 280], [5, 262]]);
  J.forEach((j) => { f.arrow([X(j), e6], [X(j), yb - 8.5], { tone: "shared", gap: 0.5 });
    f.circle(X(j), yb, 8.5, { fill: "bg", stroke: "ink2", sw: 1.4 }); f.line([X(j) - 4, yb], [X(j) + 4, yb], { stroke: "ink", sw: 1.8 });
    f.arrow([X(j), yb + 8.5], [X(j), px(j) - 7], { tone: "shared", gap: 0.5 }); dot(X(j), px(j), "shared"); });
  curve(px, { stroke: "shared", sw: 1.8 }); zero(240, 288); dot(X(0), px(0), "secret"); f.text(X(0) + 11, px(0) - 10, "$x$", { tone: "secret", size: 16 });
  small(X(0) - 14, 264, "each subtracts its point\nof $r$, and holds one of $x$", { anchor: "end", tone: "shared" });

  // Fold. A cell is a point of one value, and each signer folds its own.
  const F = 306, yc = F + 43, pc = 17; f.panel(12, F, 616, 162); lanes(F + 37, F + 156); head(F + 22, "Fold: many such points fold to one check value");
  [8, 4, 2, 1].forEach((n, k) => { const y = yc + pc * k;
    J.forEach((j) => { for (let i = 0; i < n; i++) f.rect(X(j) - 3.75 * n + 7.5 * i + 0.5, y, 6.5, 9, { fill: fill("shared"), stroke: "shared", sw: 1.1, r: 1.5 }); });
    if (k) { const yl = y - (pc - 9) / 2; f.line([X(0) + 26, yl], [X(5) + 33, yl], { stroke: "public", sw: 1 }); for (const d of [6, 19]) f.sign(X(0) + d, yl, "public", 5); } });
  small(X(0) - 8, yc + 30, "a prover sends two\nmasked numbers\nper halving", { anchor: "end", tone: "public" });
  const y0 = F + 148, good = through([[0, y0], [2.8, y0 - 20], [5, y0 - 10]]), wrong = through([[0, y0 - 24], [2.5, y0 - 5], [5, y0 - 28]]);
  f.line([X(0) - 4, y0], [X(5.3), y0], { stroke: "ink3", sw: 1 }); zero(y0 - 36, y0 + 8);
  curve(wrong, { stroke: "ink2", sw: 1.4, dash: "5 4" }); curve(good, { stroke: "shared", sw: 1.8 });
  J.forEach((j) => { f.line([X(j), yc + 3 * pc + 9], [X(j), good(j)], { stroke: "shared", sw: 1.3 }); dot(X(j), good(j), "shared"); });
  f.circle(X(0), y0, 9, { fill: "panel", layer: "top" }); f.sign(X(0), y0, "shared", 6.5); f.circle(X(0), wrong(0), 9, { fill: "panel", layer: "top" }); f.sign(X(0), wrong(0), "shared", 6.5); f.circle(X(0), wrong(0), 9, { fill: "panel", opacity: 0.5, layer: "top" });
  small(X(0) - 14, y0, "honest draws: zero", { anchor: "end", tone: "shared", weight: 600 }); f.note(X(0) - 14, wrong(0), "false draw by 2: not zero", { anchor: "end" });

  // Encrypt. Each of the three encrypted responses has its own key, factor and opening. A grey band marks what leaves under pairwise masks.
  const mask = { stroke: "ink3", sw: 3 };
  const L = 478, yf = L + 56; f.panel(12, L, 616, 236); head(L + 22, "Encrypt: nobody sees the check value"); f.note(614, L + 22, "1, 2 and 3 encrypt their responses", { anchor: "end" });
  const q = { size: SIZE.small, h: 28, stack: false, anchor: "end" }, chk = f.value(X(5) + 30, yf, "check value", "shared", q), fac = f.value(chk.l - 24, yf, "own random factor", "shared", q), key = f.value(fac.l - 24, yf, "key", "secret", q);
  f.text(key.r + 12, yf, "$+$", { anchor: "middle" }); f.text(fac.r + 12, yf, T`$\times$`, { anchor: "middle" });
  lanes(yf + 22, yf + 66);
  const c = yf + 44, pk = through([[0, c - 9], [1.2, c + 9], [2.6, c - 6], [3.9, c - 3], [5, c + 6]]);
  curve(pk, { stroke: "shared", sw: 1.8 }); J.forEach((j) => { f.circle(X(j), pk(j), 10, { fill: "bg", ...mask }); dot(X(j), pk(j), "shared", 5.5); }); zero(yf + 20, yf + 66); f.circle(X(0), pk(0), 6.5, { fill: "panel", stroke: "public", sw: 2.8, layer: "top" });
  small(X(0) - 14, c - 9, "only this opens", { anchor: "end", tone: "public", weight: 600 }); small(X(0) - 14, c + 11, "masks hide the points", { anchor: "end", tone: "shared" });
  small(key.l - 10, yf, "per response, points of", { anchor: "end", tone: "shared" });
  const yo = yf + 74, h = 98, ym = yo + 51;
  [[24, "honest draws: it is the key", true], [326, "false draw: it is a uniform number", false]].forEach(([x0, s, ok]) => { const tone = ok ? "public" : "encrypted", at = (j) => x0 - 3 + 33 * j;
    f.rect(x0, yo, 290, h, { fill: "bg", stroke: tone, sw: ok ? 1.4 : 2.2, r: 8 }); small(x0 + 12, yo + 16, s, { weight: 600, tone });
    f.rect(at(1) - 19, ym - 19, at(5) - at(1) + 34, 38, { ...mask, r: 19 });
    J.forEach((j) => { if (j < 4) lock(at(j), ym, ok || j > 1, !ok && j > 1); else f.sign(at(j), ym, "secret", 6); f.party(at(j), ym + 33, String(j), { r: 9.5, size: SIZE.min, corrupt: bad.includes(j) }); });
    const z = f.value(x0 + 280, ym, T`$\mathbf{z}$`, tone, { w: 50, h: 30, size: 16, anchor: "end" });
    f.arrow([at(5) + 17, ym], z.left, ok ? { tone, sw: 2 } : { color: "ink3", dash: "3 4", head: false }); f.note((at(5) + 17 + z.l) / 2 - 1, ym - 13, "sum", { anchor: "middle" });
    small(x0 + 281, ym + 32, ok ? "only it opens" : "stays shut", { anchor: "end", tone }); });
  const lg = f.legend(28, 722, 600, [["seed", "seed"], ["secret", "secret"], ["shared", "shared"], ["public", "open"], ["encrypted", "encrypted"]], { gap: 18 });
  f.rect(472, lg.cy - 6.5, 20, 13, { ...mask, r: 6.5 }); f.note(500, lg.cy, "pairwise masks");
});
