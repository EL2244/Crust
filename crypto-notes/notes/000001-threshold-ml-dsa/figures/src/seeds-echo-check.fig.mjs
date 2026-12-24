import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Seven parties, of which two may be corrupt. A false polynomial W, wrong at zero, meets the true curve at two points only, so at most two honest parties echo it, and delivery needs three." }, (f) => {
  const x0 = 70, dx = 72, y0 = 250, sc = 9;
  const X = (t) => x0 + dx * t, Y = (v) => y0 - sc * v;
  const tru = (t) => 6 + 0.55 * (t - 3.2) * (t - 3.2), bad = (t) => tru(t) + 0.85 * (t - 2) * (t - 5);
  const curve = (g, a, b) => Array.from({ length: 60 }, (_, i) => { const t = a + (b - a) * i / 59; return [X(t), Y(g(t))]; });
  f.line([X(-0.3), y0], [X(7.4), y0], { stroke: "ink3" }); f.line([X(0), y0 + 6], [X(0), Y(23)], { stroke: "ink3" });
  f.poly(curve(tru, 0, 7.2), { open: true, stroke: "shared", sw: 2.4 });
  f.poly(curve(bad, 0, 6.75), { open: true, stroke: "obstacle", sw: 2, dash: "6 4" });
  for (let t = 1; t <= 7; t++) {
    f.circle(X(t), Y(tru(t)), 5.5, { fill: "shared", stroke: "bg", layer: "top" });
    f.text(X(t), y0 + 18, String(t), { anchor: "middle", size: SIZE.small });
    const hit = t === 2 || t === 5;
    f.text(X(t), y0 + 44, hit ? "echo" : "refuse", { anchor: "middle", size: SIZE.min, color: hit ? "ink" : "ink2", weight: hit ? 600 : 400 });
  }
  f.text(X(0), y0 + 18, "$0$", { anchor: "middle", size: SIZE.small });
  f.circle(X(0), Y(tru(0)), 5, { fill: "bg", stroke: "shared", sw: 2, layer: "top" });
  f.circle(X(0), Y(bad(0)), 5, { fill: "bg", stroke: "obstacle", sw: 2, layer: "top" });
  f.text(X(0) + 16, Y(bad(0)) - 6, T`false claim $W(0)$`, { size: SIZE.small });
  f.text(X(0) + 14, Y(tru(0)) + 44, "true value", { size: SIZE.small, tone: "shared" });
  f.text(X(3.5), Y(13.5), T`each party computes the true curve at its own point`, { anchor: "middle", size: SIZE.small, tone: "shared", width: 210 });
  f.text(X(7.3), y0 + 70, T`verdicts on the false $W$: at most $f = 2$ honest echoes, and delivery needs $f + 1$`, { anchor: "end", size: SIZE.small, color: "ink2" });
});
