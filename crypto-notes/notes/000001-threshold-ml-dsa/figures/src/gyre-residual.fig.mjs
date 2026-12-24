import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "An observer of a rejected attempt guesses which coefficients wrapped and computes a residual from the three opened values. Without masks the residual is zero for the right guess alone, which shows the wraps. With masks it is the MLWE sample A m minus m prime for the right guess, and looks as random as for a wrong one." }, (f) => {
  const vals = [[200, T`$\mathbf{w}_1$`], [320, T`$\psi$`], [440, T`$\psi'$`]].map(([x, s]) => f.value(x, 34, s, "public", { w: 84 }));
  const s = f.step(320, 112, T`guess the wraps, then compute the residual`+"\n"+T`$\mathbf{A}\lfloor \psi/8 \rfloor - c\mathbf{t} - 2\gamma_2\mathbf{w}_1 - \lfloor (\psi' + \mathbf{w}_1)/16 \rfloor$`, { w: 440, size: 15 });
  vals.forEach((v) => f.arrow(v.bottom, [v.cx, s.t]));
  let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  const cell = (x, y, flat, tone, label) => {
    f.panel(x, y, 232, 92);
    const mid = y + 38; f.line([x + 12, mid], [x + 220, mid], { stroke: "ink3", sw: 1 });
    for (let i = 0; i < 26; i++) { const px = x + 16 + i * 8;
      if (flat) f.circle(px, mid, 2.2, { fill: "ink" }); else f.line([px, mid], [px, mid - (rnd() * 2 - 1) * 27], { stroke: tone, sw: 3.4, cap: "butt" }); }
    f.text(x + 116, y + 78, label, { anchor: "middle", size: 15 });
  };
  const X = [132, 388], Y = [206, 310];
  f.text(X[0] + 116, 186, "no masks", { anchor: "middle", weight: 600 }); f.text(X[1] + 116, 186, "with masks", { anchor: "middle", weight: 600 });
  f.text(20, Y[0] + 46, "right guess", { size: 15, weight: 600 }); f.text(20, Y[1] + 46, "wrong guess", { size: 15, weight: 600 });
  cell(X[0], Y[0], true, "ink", "zero"); cell(X[0], Y[1], false, "ink3", "noise");
  cell(X[1], Y[0], false, "shared", T`$\mathbf{A}\mathbf{m} - \mathbf{m}'$`); cell(X[1], Y[1], false, "ink3", "noise");
  f.note(X[0] + 116, Y[1] + 102, "the wraps show", { anchor: "middle", v: "top" }); f.note(X[1] + 116, Y[1] + 102, "no guess stands out", { anchor: "middle", v: "top" });
});
