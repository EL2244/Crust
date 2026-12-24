import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Four parties and four committees, each with one seed and all parties but one. Party 4 is corrupt and misses committee 4. Party 1 derives three commitments itself, takes the fourth on two equal tags, and so reaches the one challenge of this message and attempt." }, (f) => {
  f.panel(20, 16, 600, 232);
  const X = [250, 350, 450, 550], Y = [92, 134, 176, 218];
  X.forEach((x, i) => f.party(x, 48, String(i + 1), { corrupt: i === 3, r: 16 }));
  f.note(40, 48, "who holds which seed", { weight: 600 });
  f.rect(32, Y[3] - 19, 576, 38, { stroke: "public", sw: 2.2, r: 8 });
  Y.forEach((y, j) => {
    f.text(44, y, T`committee ${j + 1}, seed $k_${j + 1}$`);
    X.forEach((x, i) => i === j ? f.circle(x, y, 8, { stroke: "ink3", dash: "3 3" }) : f.sign(x, y, "secret", 8));
  });

  const y0 = 264; f.panel(20, y0, 600, 236);
  f.note(40, y0 + 22, "what party 1 does with a message", { weight: 600 });
  const own = f.value(170, y0 + 72, T`$\mathbf{w}^{(2)}, \mathbf{w}^{(3)}, \mathbf{w}^{(4)}$`, "secret", { w: 200 });
  f.note(170, own.b + 16, T`derived from seeds and $\mu$`, { anchor: "middle" });
  const got = f.value(470, y0 + 72, T`$\mathbf{w}^{(1)}$`, "public", { w: 200 });
  f.note(470, got.b + 16, "taken on two equal tags", { anchor: "middle" });
  const c = f.value(320, y0 + 160, T`one sum, one $c$`, "public", { sw: 2.4 });
  f.arrow([own.cx + 60, own.b + 30], [c.l + 20, c.t]); f.arrow([got.cx - 60, got.b + 30], [c.r - 20, c.t]);
  f.note(320, y0 + 210, "Nobody chooses a value, so a copy can only repeat itself.", { anchor: "middle" });
});
