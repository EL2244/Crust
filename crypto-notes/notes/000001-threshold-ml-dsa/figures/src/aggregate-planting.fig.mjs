import { figure } from "./kit.mjs";
const T = String.raw;

// Two lists, with the victim's key at two places. Above, the planted matrix travels with the key. Below, it stays at one position.
export default figure({ alt: "With registration each key brings its own matrices, so the planted one follows the victim into any list. Without registration the matrices belong to positions, so the plant catches the victim only at the guessed position." }, (f) => {
  const n = 6, x0 = 150, dx = 66, cw = 54;
  const key = (i, y, victim) => f.value(x0 + i * dx, y, victim ? T`$\mathsf{pk}_u$` : "pk", victim ? "public" : "stock", { sign: false, w: cw, h: 30, size: 15, weight: victim ? 600 : 400, sw: victim ? 2.2 : 1.1 });
  const mat = (i, y, planted) => { const c = f.tone("encrypted"), b = f.rect(x0 + i * dx - cw / 2, y - 14, cw, 28, { fill: planted ? c.line : c.fill, stroke: c.line, sw: 1.1, r: 7 });
    f.text(b.cx, b.cy, planted ? "1" : "0", { size: 15, anchor: "middle", weight: planted ? 700 : 400, color: planted ? c.on : "ink" }); return b; };
  const verdict = (y, ok) => f.text(x0 + n * dx - 18, y, ok ? "decodes" : "misses", { size: 15, weight: 600, tone: ok ? "public" : undefined, color: ok ? undefined : "ink2" });

  f.panel(14, 12, 612, 222);
  f.head(28, 34, "By address");
  f.note(612, 34, "the matrix follows the key", { anchor: "end" });
  for (const [row, at, y] of [["list A", 1, 76], ["list B", 4, 164]]) {
    f.text(28, y + 16, row, { size: 15, weight: 600 });
    for (let i = 0; i < n; i++) { key(i, y, i === at); mat(i, y + 34, i === at); }
    verdict(y + 16, true);
  }

  f.panel(14, 248, 612, 222);
  f.head(28, 270, "By position");
  f.note(612, 270, "one table for all lists", { anchor: "end" });
  const w = 1;
  f.text(28, 378, "table", { size: 15, weight: 600 });
  for (let i = 0; i < n; i++) mat(i, 378, i === w);
  for (const [row, at, y] of [["list A", 1, 318], ["list B", 4, 438]]) {
    f.text(28, y, row, { size: 15, weight: 600 });
    for (let i = 0; i < n; i++) { const b = key(i, y, i === at); f.line(y < 378 ? [b.cx, b.b + 2] : [b.cx, b.t - 2], y < 378 ? [b.cx, 362] : [b.cx, 394], { stroke: i === w ? "encrypted" : "ink3", sw: i === w ? 2.2 : 1 }); }
    verdict(y, at === w);
  }
  f.legend(24, 480, 600, [["public", "the victim's key"], ["encrypted", "matrices, with the bit that they encrypt"]]);
});
