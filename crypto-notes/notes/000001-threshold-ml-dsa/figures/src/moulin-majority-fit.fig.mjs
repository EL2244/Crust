import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Three signers open a shared value. With two corrupt signers any three points fit a parabola, and a false share moves the opened value unseen. With one corrupt signer the two honest points fix a line, and a false share is off it." }, (f) => {
  const panel = (x0, head, g, h, corrupt, falseAt, verdict, seen) => {
    const w = 290, top = 56, H = 250, X = (t) => x0 + 44 + t * 66, Y = (v) => top + H - 26 - v * 21;
    f.panel(x0, 14, w, H + 112);
    f.text(x0 + w / 2, 36, head, { anchor: "middle", weight: 600, size: 16 });
    f.line([X(0), top + 6], [X(0), Y(0)], { stroke: "ink3", sw: 1, dash: "3 4" });
    f.line([X(-0.35), Y(0)], [X(3.5), Y(0)], { stroke: "ink3", sw: 1 });
    f.text(X(0), Y(0) + 22, "$0$", { anchor: "middle", size: 15, color: "ink2" });
    f.poly(curve(g, 0, 3.4).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "shared", sw: 2.25 });
    if (h) f.poly(curve(h, 0, 3.25).map(([t, v]) => [X(t), Y(v)]), { open: true, stroke: "ink2", sw: 1.75, dash: "5 4" });
    for (const i of [1, 2, 3]) {
      f.party(X(i), Y(0) + 24, String(i), { r: 13, corrupt: corrupt.includes(i), size: 14 });
      if (i === falseAt.i) {
        f.circle(X(i), Y(g(i)), 5.5, { fill: "panel", stroke: "shared", sw: 1.75, layer: "top" });
        f.arrow([X(i), Y(g(i))], [X(i), Y(falseAt.v)], { gap: 8, color: "ink" });
        f.circle(X(i), Y(falseAt.v), 6, { fill: "ink", layer: "top" });
      } else f.circle(X(i), Y(g(i)), 6, { fill: "shared", layer: "top" });
    }
    f.circle(X(0), Y(g(0)), 6, { fill: "panel", stroke: "public", sw: 2.25, layer: "top" });
    f.text(X(0) - 11, Y(g(0)), "$x$", { anchor: "end", tone: "public" });
    if (h) { f.circle(X(0), Y(h(0)), 6, { fill: "panel", stroke: "ink", sw: 2, layer: "top" }); f.text(X(0) - 11, Y(h(0)), "$x'$", { anchor: "end" }); }
    f.text(x0 + w / 2, top + H + 42, verdict, { anchor: "middle", size: 15, width: w - 30, weight: seen ? 600 : 400 });
  };
  const lag = (p) => (t) => p.reduce((s, [a, y], i) => s + y * p.reduce((m, [b], j) => (i === j ? m : m * (t - b) / (a - b)), 1), 0);
  panel(20, T`two corrupt: degree $2$`, lag([[1, 4.6], [2, 5.4], [3, 4.4]]), lag([[1, 4.6], [2, 5.4], [3, 8.2]]), [2, 3], { i: 3, v: 8.2 }, "any three points fit, so a false value opens", false);
  panel(330, T`one corrupt: degree $1$`, (t) => 2 + 1.3 * t, null, [3], { i: 3, v: 9.2 }, "two honest points fix the line, and the lie shows", true);
});
