import { figure } from "./kit.mjs";
const T = String.raw;
export default figure({ alt: "With one merge the reduction extracts an accepted inner proof, soundness makes its digest true, and the trapdoor decodes a signature. With two merges soundness says only that accepted children exist, and such a child may be false." }, (f) => {
  const L = 165, Rr = 475, W = 250;
  f.panel(20, 16, 290, 452); f.panel(330, 16, 290, 452);
  f.head(L, 42, "one merge", { anchor: "middle" }); f.head(Rr, 42, "two merges", { anchor: "middle" });
  const col = (x, rows) => { let prev; rows.forEach(([y, draw, lab, o]) => { const b = draw(x, y); if (prev) f.arrow(prev.bottom, b.top, { label: lab, side: "right", ...o }); prev = b; }); };
  const step = (s, o) => (x, y) => f.step(x, y, s, { w: W, ...o });
  const val = (s, r, o) => (x, y) => f.value(x, y, s, r, { w: W, ...o });
  col(L, [
    [90, step("outer proof", { tone: "stock" })],
    [186, step("accepted **inner** proof", { tone: "stock" }), "extract", { sw: 2.25, color: "ink" }],
    [290, val("its digest is true", "public"), "soundness", { sw: 2.25, color: "ink" }],
    [420, val(T`a signature of $j^\ast$`, "public"), "decode", { sw: 2.25, color: "ink" }],
  ]);
  col(Rr, [
    [90, step("outer proof", { tone: "stock" })],
    [186, step("accepted **middle** proof", { tone: "stock" }), "extract", { sw: 2.25, color: "ink" }],
    [290, val("accepted children *exist*", "public"), "soundness", { sw: 2.25, color: "ink" }],
    [420, step("a false child, unseen", { dash: "5 4" }), "no oracle here", { dash: true }],
  ]);
});
