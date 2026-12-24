import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One coefficient of the response on a line. A short message reaches four points, and the nonces that lead to them under all keys cover twelve, so at most a third of attempts pass. A longer message reaches sixteen points, the nonces cover twenty-four, and two thirds pass." }, (f) => {
  const step = 22, x0 = 56;
  const row = (y, size, head, foot) => {
    const a = 12 - size / 2;
    f.text(x0 - 20, y - 58, head, { size: 15, weight: 600, width: 580 });
    f.line([x0 - 20, y], [x0 + 24 * step + 4, y], { stroke: "ink2" });
    f.rect(x0 + (a - 4) * step - 9, y + 14, (size + 7) * step + 18, 14, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.3, r: 3 });
    for (let i = 0; i < size; i++) f.circle(x0 + (a + i) * step, y, 6, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
    f.note(x0 + (a + size / 2 - 0.5) * step, y - 14, T`responses $z$ that the message can reach`, { anchor: "middle", v: "bottom", tone: "public" });
    f.note(x0 + (a + size / 2 - 0.5) * step, y + 34, foot, { anchor: "middle", v: "top", tone: "secret" });
  };
  row(84, 4, "A message of 2 bits", T`nonces $z - cs$ over all keys: 12 points, so $p \le 4/12$`);
  row(226, 16, "A message of 4 bits", T`24 points, so $p \le 16/24$`);
});
