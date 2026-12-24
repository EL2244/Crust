import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Seven parties open a value shared at degree two, and two of them are corrupt. Five honest points lie on one parabola. A second parabola through the two false points can meet at most two honest points, which makes four, and five are needed." }, (f) => {
  const X = (t) => 70 + t * 72, Y = (v) => 300 - v * 24, g = (t) => 3 + 1.9 * t - 0.2 * t * t;
  const lag = (p) => (t) => p.reduce((s, [a, y], i) => s + y * p.reduce((m, [b], j) => (i === j ? m : m * (t - b) / (a - b)), 1), 0);
  const h = lag([[2, g(2)], [3, g(3)], [6, 2.2]]);
  f.line([X(0), 30], [X(0), Y(0)], { stroke: "ink3", sw: 1, dash: "3 4" });
  f.line([X(-0.4), Y(0)], [X(7.5), Y(0)], { stroke: "ink3", sw: 1 });
  f.text(X(0), Y(0) + 24, "$0$", { anchor: "middle", size: 15, color: "ink2" });
  f.poly(curve(g, 0, 7.4).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: 2.25 });
  f.poly(curve(h, 0.05, 6.5).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "ink2", sw: 1.75, dash: "5 4" });
  for (let i = 1; i <= 7; i++) {
    const bad = i === 5 || i === 6;
    f.party(X(i), Y(0) + 26, String(i), { r: 13, corrupt: bad, size: 14 });
    if (bad) { f.circle(X(i), Y(g(i)), 5.5, { fill: "bg", stroke: "shared", sw: 1.75, layer: "top" }); f.arrow([X(i), Y(g(i))], [X(i), Y(h(i))], { gap: 8, color: "ink" }); f.circle(X(i), Y(h(i)), 6, { fill: "ink", layer: "top" }); }
    else f.circle(X(i), Y(g(i)), 6, { fill: "shared", layer: "top" });
  }
  f.circle(X(0), Y(g(0)), 6, { fill: "bg", stroke: "public", sw: 2.25, layer: "top" });
  f.text(X(0) - 12, Y(g(0)), "$x$", { anchor: "end", tone: "public" });
  f.text(X(4.2), Y(g(4.2)) - 44, "**5 points fit:** accepted", { anchor: "middle", size: 15, tone: "shared" });
  f.text(X(4.75), Y(2.4), "at most 4 points fit: refused", { anchor: "end", size: 15, color: "ink2" });
});
