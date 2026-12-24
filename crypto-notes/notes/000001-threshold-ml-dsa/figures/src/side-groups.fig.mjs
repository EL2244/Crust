import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Three signers and three pairs. Each pair knows one piece with two values in a row, and writes it as two entries in the columns of its members and a zero in the third. Each signer adds its column and sends one value. The coordinator reads two values from three. Signer 2 is corrupt and misses the piece of signers 0 and 1." }, (f) => {
  f.panel(20, 16, 600, 250);
  const X = [330, 440, 550], Y = [104, 150, 196], P = [[0, 1], [0, 2], [1, 2]];
  X.forEach((x, i) => f.party(x, 50, String(i), { corrupt: i === 2, r: 16 }));
  f.note(40, 50, "each pair solves for its piece", { weight: 600 });
  f.rect(32, Y[0] - 21, 576, 42, { stroke: "public", sw: 2.2, r: 8 });
  Y.forEach((y, g) => {
    f.text(44, y, T`pair ${P[g][0]}, ${P[g][1]}: two values`);
    X.forEach((x, i) => P[g].includes(i) ? f.sign(x, y, "secret", 8) : f.text(x, y, "$0$", { anchor: "middle" }));
  });
  f.line([300, 220], [585, 220], { stroke: "ink3" });
  f.text(44, 244, "each signer sends its sum");
  X.forEach((x, i) => f.text(x, 244, T`$x_${i}$`, { anchor: "middle" }));

  f.panel(20, 282, 600, 120);
  f.note(40, 306, "the coordinator reads", { weight: 600 });
  f.value(180, 358, T`$v_0 = x_0 + x_1 + x_2$`, "public", { w: 250 });
  f.value(460, 358, T`$v_1 = x_0 + Yx_1 + Y^2x_2$`, "public", { w: 270 });
});
