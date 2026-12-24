import { figure, SIZE } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// One coordinate at ratio 15, where the capacity is two bits. Nonce plus noise has variance 1.
const G = 15, a = G / (1 + G), b = 1 / (1 + G), phi = (x, m, v) => Math.exp(-((x - m) ** 2) / (2 * v)) / Math.sqrt(2 * Math.PI * v);
const points = (w) => { let p = [0]; for (const u of w) p = p.flatMap((x) => [x - u, x + u]); const s = Math.sqrt(a / w.reduce((t, u) => t + u * u, 0)); return p.map((x) => x * s); };
const blurred = (p) => (x) => p.reduce((t, m) => t + phi(x, m, b), 0) / p.length;
// Divergence of the sum of the first t/h pieces from its normal distribution, for one sign and eight pieces.
const k = 8, h = 1 / k, tot = 1 + h, beta = tot * b / (1 + h * a), lam = tot / (1 + h * a);
const D = (t) => { if (t === 0) return 0; const m = lam * Math.sqrt(a) * t / tot, v = t * (tot - t) / tot + beta * (t / tot) ** 2; let s = 0;
  for (let x = -8; x <= 8; x += 0.002) { const q = (phi(x, m, v) + phi(x, -m, v)) / 2; if (q > 1e-300) s += q * Math.log(q / phi(x, 0, t)) * 0.002; } return s; };
const share = Array.from({ length: k + 1 }, (_, i) => D((i + 1) * h) - D(i * h)), mean = D(tot) / (k + 1);

export default figure({ alt: "Top: a nonce coordinate made from one sign is two points, and blurred by the honest noise it is far from a Gaussian. From four signs it is sixteen points, and the blur comes close. Bottom: the Gaussian is cut into eight pieces as wide as the rescaled shift, and that shift is a ninth. Each piece shows more of the gap than the one before, so the shift shows at least the average." }, (f) => {
  const panel = (x, title, w) => { const p = points(w), L = x + 14, R = x + 288, B = 214, A = 66, px = (u) => L + (R - L) * (u + 3.2) / 6.4, py = (y) => B - (B - A) * y / 0.85, P = (q) => q.map(([u, y]) => [px(u), py(y)]);
    f.panel(x, 12, 302, 236); f.text(x + 16, 36, title, { weight: 600 });
    f.poly(P([[-3.2, 0], ...curve(blurred(p), -3.2, 3.2, 200), [3.2, 0]]), { fill: "shared", sw: 0, opacity: 0.2 });
    f.poly(P(curve(blurred(p), -3.2, 3.2, 200)), { open: true, stroke: "shared", sw: 2.5 });
    f.poly(P(curve((u) => phi(u, 0, 1), -3.2, 3.2)), { open: true, stroke: "ink", sw: 1.8, dash: "5 4" });
    f.line([L, B], [R, B], { stroke: "ink3" });
    for (const m of p) f.circle(px(m), B + 12, 3.2, { fill: "shared" });
    return { px, py }; };
  const one = panel(12, "1 sign: 2 nonces", [1]), four = panel(326, "4 signs: 16 nonces", [1, 0.85, 0.62, 0.4]);
  f.text(one.px(1.5), one.py(0.62), T`$\mathbf{x} + \boldsymbol{\zeta}$`, { tone: "shared", weight: 600 });
  f.note(four.px(0), four.py(0.6), "dashed: the Gaussian", { anchor: "middle" });

  const Y = 262, L = 40, w = 60, B = Y + 190, H = 130, top = Math.max(...share);
  f.panel(12, Y, 616, 258); f.text(28, Y + 24, "What each piece shows of the gap, given those before it", { weight: 600 });
  share.forEach((s, i) => { const last = i === k, x = L + i * (w + 3), hh = Math.max(2, H * s / top);
    f.rect(x + 8, B - hh, w - 16, hh, { fill: last ? "secret" : "public", r: 2, opacity: 0.85 });
    f.rect(x, B + 8, w, 22, { fill: f.tone(last ? "secret" : "public").fill, stroke: last ? "secret" : "public", sw: 1.2, r: 3 }); });
  f.line([L, B], [L + (k + 1) * (w + 3) - 3, B], { stroke: "ink3" });
  const ym = B - H * mean / top; f.line([L, ym], [L + (k + 1) * (w + 3) - 3, ym], { stroke: "ink", sw: 1.6, dash: "5 4", layer: "top" });
  f.note(L + 2, ym - 8, "average: a ninth of the gap", { v: "bottom", color: "ink" });
  f.note(L + k * (w + 3) / 2, B + 38, "the response, cut into 8 pieces", { anchor: "middle", v: "top", tone: "public" });
  f.note(L + k * (w + 3) + w, B + 38, "rescaled shift", { anchor: "end", v: "top", tone: "secret", weight: 600 });
  f.text(L + k * (w + 3) + 2, B - H + 6, "the leak", { tone: "secret", weight: 600, anchor: "end" });
});
