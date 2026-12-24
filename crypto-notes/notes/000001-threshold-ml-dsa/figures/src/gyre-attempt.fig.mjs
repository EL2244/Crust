import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One attempt in time. Before the message, three rounds draw the random values, one round opens D and six rounds compute the shared part E, all with products. After the message the parties open E, then psi and psi prime, and run the tests in public. On a pass they open the mask m, and on a failure they open nothing more." }, (f) => {
  const X = 196, w = 300; let y = 40;
  f.panel(20, 14, 600, 190);
  const off = [[T`draw $\xi$, $\mathbf{R}$, their bits, $\mathbf{m}, \mathbf{m}', \mathbf{u}$`, "3 rounds"], [T`form $\mathbf{x}$, open $\mathbf{D} = \mathbf{x} - \mathbf{R}$`, "1 round"], [T`compare, and compute $\mathbf{E}$`, "6 rounds"]]
    .map(([s, r], i) => { const b = f.step(X, 48 + i * 60, s, { w, tone: "shared", size: 15 }); f.note(b.r + 14, b.cy, r); return b; });
  f.text(606, 108, "all products,\nno secret key,\nno message", { anchor: "end", size: 15, weight: 600, tone: "shared" });
  f.line([20, 226], [620, 226], { stroke: "ink", sw: 2, dash: "1 6" }); f.text(470, 226, "the message arrives", { anchor: "middle", weight: 600, size: 15, halo: true });
  const e = f.value(X, 268, T`open $\mathbf{E}$; hash $\mathbf{w}_1$`, "public", { w, size: 15 }), p = f.value(X, 328, T`open $\psi$ and $\psi'$`, "public", { w, size: 15 });
  const g = f.gate(X, 390, "public tests", { tone: "public", w: 200, size: 15 }), o = f.value(X, 462, T`open $\mathbf{m}$; form $\mathbf{z}$, $\mathbf{h}$`, "public", { w, size: 15 });
  for (const b of [e, p, o]) f.note(b.r + 14, b.cy, "1 round");
  const chain = [...off, e, p, g]; chain.slice(1).forEach((b, i) => f.arrow(chain[i].bottom, b.top));
  f.arrow(g.bottom, o.top, { label: "pass: 0.185" });
  const s = f.step(510, 390, T`stop: $\mathbf{m}$ stays shut`, { size: 15, dash: "4 3" });
  f.arrow(g.right, s.left, { label: "fail" });
  f.text(606, 298, "openings alone", { anchor: "end", size: 15, weight: 600, tone: "public" });
});
