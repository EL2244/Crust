import { figure } from "./kit.mjs";
const T = String.raw;
export default figure({ alt: "The opened value arrives with a label. Tables are walked along its digits, one row each. The last key uncovers one output row, which gives the seed that opens the response or the seed that opens the next attempt." }, (f) => {
  const v = f.value(90, 40, T`$v$ and $K + v\Delta$`, "public", { size: 14 });
  f.text(176, 40, "sums of local products, round 2", { size: 14, color: "ink2" });
  const cols = [[70, 3, 1, T`$v \bmod 3$`], [200, 5, 3, T`next digit, mod 5`], [330, 7, 2, T`top digit $d$, mod 7`]];
  const y0 = 118, h = 22, w = 84; let prev = null;
  cols.forEach(([x, n, hot, s], c) => {
    f.text(x, y0 - 20, s, { size: 14, anchor: "middle" });
    let b;
    for (let i = 0; i < n; i++) { const r = f.rect(x - w / 2, y0 + i * (h + 4), w, h, { fill: i === hot ? f.tone("public").fill : "panel", stroke: i === hot ? "public" : "ink3", r: 4 }); if (i === hot) b = r; else f.sign(x, r.cy, "encrypted", 4.5); }
    if (prev) f.arrow(prev.right, b.left, { tone: "public" }); else f.arrow(v.bottom, [v.cx, y0 - 34], { tone: "public" });
    prev = b;
  });
  f.text(500, y0 - 20, T`rows $\sigma^0 + b_d\Delta'$`, { size: 14, anchor: "middle" });
  let row;
  for (let i = 0; i < 7; i++) { const r = f.rect(440, y0 + i * (h + 4), 120, h, { fill: i === 2 ? f.tone("shared").fill : "panel", stroke: i === 2 ? "shared" : "ink3", r: 4 }); if (i === 2) row = r; else f.sign(500, r.cy, "encrypted", 4.5); }
  f.arrow(prev.right, row.left, { tone: "public" });
  const a = f.step(170, 356, T`$b = 0$: open the next attempt`, { w: 250, h: 38, size: 14 });
  const z = f.step(460, 356, T`$b = 1$: open $\mathbf{z}$, reclaim the rest`, { w: 250, h: 38, size: 14, tone: "public" });
  f.arrow(row.right, z.right, { via: [[612, row.cy], [612, z.cy]], tone: "shared" });
  f.arrow([612, 318], a.top, { via: [[a.cx, 318]], tone: "shared" });
  f.text(135, 282, "tables of one garbler, one row each", { size: 14, color: "ink2", anchor: "middle" });
});
