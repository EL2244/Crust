import { figure } from "./kit.mjs";
const T = String.raw;

// Two pieces x and y. Both panels keep the width of x given y at 1. Tangent lines x + y = const cut the axis at the width of the sum.
export default figure({ alt: "What the adversary does not know about two pieces. Without an estimate the uncertainty is a disc, and the sum of the pieces is 1.41 times as wide as one piece. With pieces twice as wide and a noisy estimate of their sum it is a tilted ellipse: one piece given the other keeps its width, and the sum is only 1.07 times as wide." }, (f) => {
  const R = 58, cy = 190;
  const panel = (cx, title, prior, noise) => {
    const a = 1 / prior + 1 / noise, along = Math.sqrt(a / (1 / prior + 2 / noise)), across = Math.sqrt(a * prior), sum = Math.SQRT2 * along;
    f.panel(cx - 144, 14, 288, 372); f.text(cx, 38, title, { weight: 600, anchor: "middle" });
    const P = (x, y) => [cx + R * x, cy - R * y], L = 2.15;
    f.line(P(-L - 0.15, 0), P(L + 0.15, 0), { stroke: "ink3", sw: 1 }); f.line(P(0, -L), P(0, L), { stroke: "ink3", sw: 1 });
    const pts = Array.from({ length: 90 }, (_, i) => { const t = 2 * Math.PI * i / 90, u = along * Math.cos(t), v = across * Math.sin(t); return P((u - v) / Math.SQRT2, (u + v) / Math.SQRT2); });
    f.poly(pts, { fill: f.tone("secret").fill, stroke: "secret", sw: 2 });
    for (const s of [1, -1]) { const lo = Math.max(-L, s * sum - L), hi = Math.min(L, s * sum + L); f.line(P(lo, s * sum - lo), P(hi, s * sum - hi), { stroke: "ink2", sw: 1.3, dash: "5 4" }); }
    f.line(P(-1, 0), P(1, 0), { stroke: "secret", sw: 5, cap: "butt" });
    f.text(...P(L + 0.12, 0.2), T`$x$`, { anchor: "end", color: "ink2" }); f.text(...P(0.14, L - 0.08), T`$y$`, { color: "ink2" });
    const yb = cy + R * L + 14;
    f.line([cx - R, yb], [cx + R, yb], { stroke: "secret", sw: 5, cap: "butt" }); f.text(cx + R * 1.5 + 4, yb, "1", { size: 15, weight: 600, tone: "secret" });
    f.line([cx - R * sum, yb + 26], [cx + R * sum, yb + 26], { stroke: "ink2", sw: 5, cap: "butt" }); f.text(cx + R * 1.5 + 4, yb + 26, sum.toFixed(2), { size: 15, weight: 600 });
  };
  panel(166, "No estimate", 1, Infinity); panel(474, T`With an estimate of $x + y$`, 4, 4 / 3);
  f.line([24, 412], [52, 412], { stroke: "secret", sw: 5, cap: "butt" }); f.note(62, 412, T`width of $x$ given $y$, which MLWE needs`);
  f.line([24, 438], [52, 438], { stroke: "ink2", sw: 5, cap: "butt" }); f.note(62, 438, T`width of $x + y$, which rejection must hide`);
});
