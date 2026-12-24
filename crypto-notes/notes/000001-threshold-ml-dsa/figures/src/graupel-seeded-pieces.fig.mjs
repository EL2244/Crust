import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

// N = 4, f = e = 1: one seed for each single party, held by the other three. g_B(x) = 1 - x/j for B = {j}.
const M = [0.3, -0.2, 0.6, -0.2], LIE = 0.8;
const P = (x) => M.reduce((s, m, j) => s + m * (1 - x / (j + 1)), 0);

export default figure({ alt: "Four parties and four seeds, one for each single party, held by the other three. Each holder of a seed computes the same message. Below, the points of the three honest parties lie on one line, whose value at zero is a public term plus the sum of the messages. The point of a corrupt party lies off the line and is decoded away." }, (f) => {
  const x0 = 200, dx = 108, cols = [0, 1, 2, 3].map((i) => x0 + 40 + i * dx);
  f.panel(20, 20, 600, 272, { tone: "seed" });
  f.note(36, 44, "seeds, and who holds them", { weight: 600 });
  cols.forEach((cx, i) => f.party(cx, 84, String(i + 1), i === 3 ? { corrupt: true, r: 15 } : { r: 15 }));
  f.note(cols[3] - 22, 84, "corrupt", { anchor: "end" });
  for (let j = 0; j < 4; j++) {
    const cy = 130 + j * 38;
    f.text(x0 - 36, cy, T`$k_{\lbrace ${j + 1} \rbrace}$`, { anchor: "end" });
    cols.forEach((cx, i) => {
      if (i === j) f.rect(cx - 30, cy - 14, 60, 28, { stroke: "ink3", dash: "3 3", r: 6 });
      else f.value(cx, cy, T`$m_{${j + 1}}$`, "seed", { w: 60, h: 28, size: 15 });
    });
  }
  f.note(36, 274, "each holder of a seed computes the same message", { color: "ink2" });

  const top = 312, h = 226, px = (t) => 86 + 118 * t, py = (v) => top + 62 + 110 * (0.5 - v);
  f.panel(20, top, 600, h, { tone: "public" });
  f.note(36, top + 24, "points of one polynomial of degree 1", { weight: 600 });
  f.line([px(0), top + 44], [px(0), top + h - 16], { stroke: "ink3", sw: 1 });
  f.poly(curve(P, 0, 4.12).map(([t, v]) => [px(t), py(v)]), { open: true, stroke: "public", sw: 2.2 });
  for (let i = 1; i <= 4; i++) {
    const v = P(i) + (i === 4 ? LIE : 0);
    if (i === 4) { f.line([px(i), py(P(i))], [px(i), py(v)], { stroke: "ink", sw: 1.6, dash: "2 3" }); f.party(px(i), py(v), "", { corrupt: true, r: 9 }); }
    else f.circle(px(i), py(v), 6, { fill: "public", stroke: "bg", sw: 1.2, layer: "top" });
    f.note(px(i) + 16, i === 4 ? py(P(i) + LIE) : py(P(i)) + 16, T`$x_{${i}}$`, {});
  }
  f.circle(px(0), py(P(0)), 6.5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(px(0) + 16, py(P(0)) - 14, T`value at 0: $m_0 + \sum_B m_B$`, { size: 15, weight: 600 });
  f.note(px(4) - 16, py(P(4) + LIE), "off the line", { anchor: "end" });
});
