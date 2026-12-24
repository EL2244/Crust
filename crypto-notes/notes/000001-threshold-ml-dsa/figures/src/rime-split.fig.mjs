import { figure } from "./kit.mjs";
const T = String.raw;

// The side of a square is the fraction of a piece that a signer carries, so its area is the squared length.
export default figure({ alt: "How three signers of 3 of 5 divide ten pieces. Handed out whole and balanced, the pieces give shares of squared length 4, 3 and 3. Split evenly among holders, each signer carries one whole piece, four halves and one third, of squared length 2.11." }, (f) => {
  const sets = []; for (let a = 1; a <= 5; a++) for (let b = a + 1; b <= 5; b++) sets.push([a, b]);
  const x0 = 58, cw = 48, rh = 46, side = 38, S = [1, 2, 3], X = (j) => x0 + cw * (j + 0.5);
  const table = (y, title, part) => {
    f.text(20, y, title, { weight: 600 });
    S.forEach((i, r) => { const cy = y + 24 + rh * (r + 0.5); let e = 0; f.party(36, cy, String(i), { r: 14 });
      sets.forEach((U, j) => { const w = U.includes(i) ? 0 : part(i, S.filter((m) => !U.includes(m)), U); e += w * w;
        f.rect(X(j) - side / 2, cy - side / 2, side, side, { stroke: "rule", sw: 1, r: 3, layer: "back" });
        if (w) f.rect(X(j) - side * w / 2, cy - side * w / 2, side * w, side * w, { fill: "secret", r: 3 * w }); });
      f.text(616, cy, Number.isInteger(e) ? String(e) : e.toFixed(2), { weight: 600, tone: "secret", anchor: "end" }); });
    return y + 24 + 3 * rh;
  };
  f.note(x0 + 5 * cw, 22, T`piece $\mathbf{s}_U$, by its set $U$`, { anchor: "middle" }); f.note(616, 34, "squared\nlength", { anchor: "end", size: 14 });
  sets.forEach((U, j) => f.text(X(j), 48, U.join(","), { size: 15, anchor: "middle", color: "ink2" }));
  const to = { "1,2": 3, "1,3": 2, "1,4": 2, "1,5": 3, "2,3": 1, "2,4": 3, "2,5": 1, "3,4": 1, "3,5": 2, "4,5": 1 };
  const y = table(82, "Each piece whole, balanced among the signers", (i, h, U) => (i === to[U.join(",")] ? 1 : 0));
  table(y + 30, "Each piece split evenly among its holders", (i, h) => 1 / h.length);
});
