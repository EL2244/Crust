import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Left, the residues modulo 13 fall into three classes of four by their fourth power, and each class is two pairs of opposite residues. With the errors plus and minus 1, zero must share its value only with the class of 2. Right, 234 classes modulo 419,329 lie on a circle. Sixteen of them share the value zero, and a table is free on the other 109 opposite pairs." }, (f) => {
  // Modulo 13: three classes, each two pairs.
  f.text(150, 22, T`modulo 13, by the class $M^4$`, { size: 15, anchor: "middle", weight: 600 });
  const rows = [[1, [[1, 12], [5, 8]]], [3, [[2, 11], [3, 10]]], [9, [[4, 9], [6, 7]]]];
  rows.forEach(([u, pairs], i) => {
    const y = 70 + 62 * i, merged = u === 3;
    f.rect(62, y - 22, 176, 44, { fill: merged ? f.tone("public").fill : "panel", stroke: merged ? "public" : "ink3", sw: 1.4, r: 8, layer: "back" });
    pairs.forEach(([a, b], j) => {
      const x = 106 + 88 * j, hot = (a === 1) || (a === 2);
      f.rect(x - 34, y - 14, 68, 28, { fill: "bg", stroke: hot ? (a === 1 ? "encrypted" : "public") : "ink3", sw: hot ? 2 : 1, r: 14 });
      f.text(x, y, a + ", " + b, { size: 14, anchor: "middle", weight: hot ? 700 : 400 });
    });
    f.text(248, y, T`$\to ${u}$`, { size: 15 });
  });
  f.circle(30, 132, 14, { fill: "bg", stroke: "public", sw: 2 });
  f.text(30, 132, "0", { size: 14, anchor: "middle", weight: 700 });
  f.line([44, 132], [62, 132], { stroke: "public", sw: 2 });
  f.text(24, 244, T`errors $\pm 1$`, { size: 14, tone: "encrypted", weight: 600 });
  f.text(24, 266, T`their differences: 0 and $\pm 2$, one class`, { size: 14, tone: "public", weight: 600 });

  // Modulo 419,329: 234 classes on a circle.
  const cx = 476, cy = 146, r = 92, J = [28, 60, 91, 92, 147, 170, 183, 198];
  f.text(cx, 22, T`modulo 419,329, by $M^{1792}$`, { size: 15, anchor: "middle", weight: 600 });
  const at = (k, R) => [cx + R * Math.sin(2 * Math.PI * k / 234), cy - R * Math.cos(2 * Math.PI * k / 234)];
  const dead = new Set(J.flatMap((j) => [j, (j + 117) % 234]));
  for (let k = 0; k < 234; k++) {
    if (dead.has(k)) f.line(at(k, r - 16), at(k, r + 8), { stroke: "public", sw: 2, dash: J.includes(k) ? undefined : "3 2" });
    else f.line(at(k, r - 5), at(k, r + 3), { stroke: "encrypted", sw: 1 });
  }
  f.text(cx, cy - 12, "16 classes and 0\ngive the value 0", { size: 14, anchor: "middle", tone: "public" });
  f.text(cx, cy + 26, "109 free pairs", { size: 14, anchor: "middle", tone: "encrypted" });
  f.text(cx, 266, "1,792 residues per class, 16 errors", { size: 14, anchor: "middle", color: "ink2" });
});
