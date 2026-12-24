import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Seven dealers' pieces are added in three pairs, and the pair sums and the last piece feed two outputs. Four corrupt dealers leave three honest pieces, which make both outputs uniform." }, (f) => {
  const xs = [55, 135, 505, 585, 230, 310, 408];
  const bad = [0, 2, 3, 5];
  const p = xs.map((x, i) => f.value(x, 50, T`$\xi_{${i + 1}}$`, bad.includes(i) ? "public" : "secret"));
  const g = [95, 545, 270].map((x) => f.step(x, 140, "+"));
  g.forEach((s, i) => { f.arrow(p[2 * i].bottom, s.top); f.arrow(p[2 * i + 1].bottom, s.top); });
  const b = f.value(170, 270, T`$\xi_1 + \xi_2 - \xi_5 - \xi_6 + \xi_7$`, "shared");
  const a = f.value(480, 270, T`$\xi_3 + \xi_4 + \xi_5 + \xi_6 + \xi_7$`, "shared");
  f.arrow(g[0].bottom, [b.cx - 60, b.t]);
  f.arrow(g[2].bottom, [b.cx + 30, b.t], { dash: true });
  f.arrow(g[1].bottom, [a.cx + 65, a.t]);
  f.arrow(g[2].bottom, [a.cx - 90, a.t]);
  f.arrow(p[6].bottom, [a.cx - 20, a.t]);
  f.arrow(p[6].bottom, [b.cx + 100, b.t]);
  f.legend(20, 320, 600, [["secret", "honest dealer's piece"], ["public", "known to the adversary"], ["shared", "output"]]);
});
