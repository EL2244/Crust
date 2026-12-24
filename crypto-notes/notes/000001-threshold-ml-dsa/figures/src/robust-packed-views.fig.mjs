import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// N = 10, f = 3, two secrets in each polynomial, at the slots sigma_0 (t = 0) and sigma_1 (t = -1).
// A group has nine parties, and the masked product has degree 8.
export default figure({ alt: "Three panels with ten parties, three of them corrupt. In the first, nine parties on one transcript send masked points of a product, and one curve through them shows two opened values at two slots that belong to no party. In the second, another group of nine on the same transcript sends points under a fresh mask: the curve differs, but the two values at the slots are the same. In the third, only four honest parties hold a divergent transcript. With the three corrupt points they fix too little, and curves through their points reach any values at the slots, so nothing shows." }, (f) => {
  const bad = [2, 5, 6];
  const panel = (y0, head, sub, curves, senders, labels, upto) => {
    const X = (t) => 90 + (t + 1) * 46, Y = (v) => y0 + 150 - v * 19;
    f.panel(20, y0, 600, 206);
    f.text(36, y0 + 24, head, { weight: 600, size: 16 }); f.text(604, y0 + 24, sub, { anchor: "end", size: 15, color: "ink2" });
    f.line([X(-1.4), Y(0)], [X(10.4), Y(0)], { stroke: "ink3", sw: 1 });
    curves.forEach((g, k) => f.poly(curve(g, -1, upto).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: curves.length > 1 ? 1.6 : 2.25, dash: curves.length > 1 ? ["7 4", "2 5", "12 5"][k] : undefined }));
    for (let i = 1; i <= 10; i++) { const on = senders.includes(i);
      f.party(X(i), Y(0) + 25, String(i), { r: 13, corrupt: bad.includes(i), idle: !on, size: 14 });
      if (on) f.circle(X(i), Y(curves[0](i)), 5.5, { fill: bad.includes(i) ? "ink" : "secret", layer: "top" }); }
    for (const [t, s] of [[-1, labels[1]], [0, labels[0]]]) { curves.forEach((g) => { f.line([X(t), Y(0)], [X(t), Y(g(t))], { stroke: "shared", sw: 1, dash: "3 4" });
        f.rect(X(t) - 7, Y(g(t)) - 7, 14, 14, { fill: "bg", stroke: "shared", sw: 2.25, r: 2, layer: "top" }); });
      f.text(X(t), Y(0) + 25, s, { anchor: "middle", tone: "shared" }); }
  };
  const g1 = (t) => 3.0 + 0.42 * t - 0.045 * t * t;
  const g2 = (t) => g1(t) + 0.005 * t * (t + 1) * (t - 5);
  const h = (t) => 3.3 + 0.15 * t - 0.02 * t * t;
  const W = (t) => [1, 2, 3, 4, 5, 6, 7].reduce((m, i) => m * (t - i), 1);
  const bend = (d0, d1) => { const a = d0 / W(0), b = a - d1 / W(-1); return (t) => h(t) + (a + b * t) * W(t); };
  panel(14, T`one transcript: parties $1$ to $9$ open`, T`two values appear at the slots`, [g1], [1, 2, 3, 4, 5, 6, 7, 8, 9], ["$\\sigma_0$", "$\\sigma_1$"], 10);
  panel(234, T`the same transcript: parties $2$ to $10$`, T`a fresh mask, the same two values`, [g2], [2, 3, 4, 5, 6, 7, 8, 9, 10], ["$\\sigma_0$", "$\\sigma_1$"], 10);
  panel(454, T`another transcript, four honest parties`, T`any values fit: nothing shows`, [h, bend(1.4, -1.2), bend(-1.1, 1.6)], [1, 2, 3, 4, 5, 6, 7], ["?", "?"], 7);
  f.note(36, 686, T`At the slots $\sigma_0$ and $\sigma_1$ the curve holds $x_0y_0 - \tau_0$ and $x_1y_1 - \tau_1$: two products less the targets that the batch dealt.`, { width: 570 });
});
