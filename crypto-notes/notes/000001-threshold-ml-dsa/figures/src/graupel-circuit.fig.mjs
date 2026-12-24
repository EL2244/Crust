import { figure } from "./kit.mjs";
const T = String.raw;

// Each row is a value with the bits of ciphertext modulus left.
const ROWS = [
  ["seed", 780], [T`122,880 residues mod $P$`, 754], ["numbers of the arcs", 508], [T`small integers mod $P^4$`, 252],
  [T`$\mathbf{x}$, $E$, $r$`, 195], [T`$7 \times (\mathbf{x}, \mathbf{u}, E + r, \text{bits})$`, 167],
];
const STEPS = [
  ["inner products"], ["look-up, degree 767", true], ["lift, signs", true], ["mix; squares for $E$"], [T`times $\mathbf{s}^\ast$, switch, split`],
];

export default figure({ alt: "The evaluation of one block, from the encrypted seed to seven encrypted nonces. The ciphertext modulus falls from 780 to 167 bits. The look-up and the lift, the two deep nonlinear steps, spend about 250 bits each." }, (f) => {
  const cx = 128, y0 = 66, dy = 92, bx = 262, bw = 358, Y = (i) => y0 + i * dy, W = (bits) => bw * bits / ROWS[0][1];
  f.text(bx, 26, "modulus left, bits", { size: 15, weight: 600 });
  const enc = f.tone("encrypted");
  const boxes = ROWS.map(([s], i) => f.value(cx, Y(i), s, "encrypted", { w: 216, h: 38, size: 15 }));
  ROWS.forEach(([, bits], i) => {
    if (i) f.poly([[bx, Y(i - 1) + 11], [bx + W(ROWS[i - 1][1]), Y(i - 1) + 11], [bx + W(bits), Y(i) - 11], [bx, Y(i) - 11]], { fill: enc.fill, sw: 0, layer: "back" });
    f.rect(bx, Y(i) - 11, W(bits), 22, { fill: "encrypted", r: 2 });
    f.text(bx + 8, Y(i), String(bits), { size: 14, weight: 600, color: enc.on });
  });
  STEPS.forEach(([s, deep], i) => { const m = (Y(i) + Y(i + 1)) / 2;
    f.arrow([44, boxes[i].b], [44, boxes[i + 1].t], { sw: deep ? 2.6 : 1.5, color: deep ? "ink" : "ink2" });
    f.text(58, m, s, { size: 15, weight: deep ? 600 : 400 }); });
});
