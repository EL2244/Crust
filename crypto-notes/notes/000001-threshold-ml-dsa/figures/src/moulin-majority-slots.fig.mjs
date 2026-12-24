import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "At 7 of 10 with three corrupt parties, a plain sharing has degree 3 and one secret, and seven parties can multiply. A packed sharing has degree 4 and two secrets, and nine parties can multiply both at once." }, (f) => {
  const lag = (p) => (t) => p.reduce((s, [a, y], i) => s + y * p.reduce((m, [b], j) => (i === j ? m : m * (t - b) / (a - b)), 1), 0);
  const panel = (y0, head, sub, g, m, slots) => {
    const X = (t) => 52 + t * 49, Y = (v) => y0 + 150 - v * 17;
    f.panel(20, y0, 600, 200);
    f.text(36, y0 + 24, head, { weight: 600, size: 16 }); f.text(604, y0 + 24, sub, { anchor: "end", size: 15, color: "ink2" });
    f.line([X(-0.3), Y(0)], [X(11.3), Y(0)], { stroke: "ink3", sw: 1 });
    f.poly(curve(g, 0, slots.length > 1 ? 11 : 10.2).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: 2.25 });
    for (let i = 1; i <= 10; i++) { const on = i <= m, bad = [2, 5, 6].includes(i);
      f.party(X(i), Y(0) + 25, String(i), { r: 13, corrupt: bad, idle: !on, size: 14 });
      if (on) f.circle(X(i), Y(g(i)), 5.5, { fill: bad ? "ink" : "secret", layer: "top" }); }
    for (const [t, s] of slots) { f.line([X(t), Y(0)], [X(t), Y(g(t))], { stroke: "shared", sw: 1, dash: "3 4" });
      f.rect(X(t) - 7, Y(g(t)) - 7, 14, 14, { fill: "bg", stroke: "shared", sw: 2.25, r: 2, layer: "top" });
      f.text(X(t), Y(0) + 25, s, { anchor: "middle", tone: "shared" }); }
  };
  panel(14, T`plain: degree $3$, one secret`, T`a product has degree $6$: seven parties`, lag([[0, 2.2], [3, 4.6], [7, 2.4], [10, 3.4]]), 7, [[0, "$x$"]]);
  panel(228, T`packed: degree $4$, two secrets`, T`a product has degree $8$: nine parties`, lag([[0, 2.2], [2.5, 4.7], [6, 2.6], [9, 3.0], [11, 4.6]]), 9, [[0, "$x_0$"], [11, "$x_1$"]]);
});
