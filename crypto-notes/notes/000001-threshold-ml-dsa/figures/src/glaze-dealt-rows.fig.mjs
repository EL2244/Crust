import { figure } from "./kit.mjs";
import { ring } from "./charts.mjs";
const T = String.raw;
// The five sums y + r x modulo p for the weights r = -2..2, in turns of the ring. The box is drawn wide.
const BOX = 0.085, sums = (y, x) => [-2, -1, 0, 1, 2].map((r) => ({ r, at: (((y + r * x) % 1) + 1) % 1 }));
const inside = (t) => t < BOX || t > 1 - BOX;
export default figure({ alt: "Three rings modulo p, each with a small box at the top and the five sums for the five weights on one value x. If x is short, all five lie in the box. If 3x is short, two do, three weights apart. If 12x is long, at most one does." }, (f) => {
  const cases = [[110, 0, 0.025, T`$x$ short`, "five pass"], [320, 1 / 3 - 0.008, 1 / 3 + 0.016, T`$3x$ short`, "two pass"], [530, -0.19, 0.2, T`$12x$ long`, "one at most"]];
  for (const [cx, y, x, name, verdict] of cases) {
    const g = ring(f, { cx, cy: 118, r: 66, arcs: [{ from: -BOX, to: BOX, role: "public" }], label: name });
    for (const s of sums(y, x)) { const q = g.at(s.at, 66), on = inside(s.at);
      f.circle(q[0], q[1], 5.5, { fill: on ? "secret" : "bg", stroke: on ? "bg" : "secret", sw: 1.6, layer: "top" }); }
    f.text(cx, 214, verdict, { size: 15, weight: 600, anchor: "middle" });
  }
  f.text(110, 30, T`the box for $z$`, { size: 15, tone: "public", anchor: "middle" });
  const g = (t, R) => [320 + R * Math.sin(2 * Math.PI * t), 118 - R * Math.cos(2 * Math.PI * t)];
  f.text(g(-0.012, 0)[0] - 10, 30, T`$r = -1$`, { size: 15, anchor: "end" });
  f.text(g(0.024, 0)[0] + 14, 30, T`$r = 2$`, { size: 15, anchor: "start" });
  f.text(530, 30, T`$r = 1$`, { size: 15, anchor: "middle" });
  f.note(320, 250, T`the sums $z = y + rx$ modulo $p$ for $r = -2, \dots, 2$`, { anchor: "middle" });
});
