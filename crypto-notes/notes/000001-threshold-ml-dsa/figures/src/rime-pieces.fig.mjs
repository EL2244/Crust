import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Replicated pieces. At 2 of 3 each piece lies on an edge of a triangle and is held by the two parties at its ends, so a corrupt party misses the opposite piece. At 3 of 5 a table shows which party holds which of ten pieces, and two corrupt parties miss exactly one column." }, (f) => {
  f.head(20, 28, "2 of 3");
  const P = { 1: [320, 52], 2: [170, 196], 3: [470, 196] };
  const mid = (a, b) => [(P[a][0] + P[b][0]) / 2, (P[a][1] + P[b][1]) / 2];
  f.line(P[1], P[2], { stroke: "ink3", sw: 3, layer: "back" }); f.line(P[1], P[3], { stroke: "ink3", sw: 3, layer: "back" }); f.line(P[2], P[3], { stroke: "secret", sw: 4, layer: "back" });
  f.value(...mid(1, 2), T`$\mathbf{s}_{\lbrace 3 \rbrace}$`, "stock"); f.value(...mid(1, 3), T`$\mathbf{s}_{\lbrace 2 \rbrace}$`, "stock");
  const h = f.value(...mid(2, 3), T`$\mathbf{s}_{\lbrace 1 \rbrace}$`, "secret", { sw: 2.2 });
  f.party(...P[1], "1", { corrupt: true, r: 19 }); f.party(...P[2], "2", { r: 19 }); f.party(...P[3], "3", { r: 19 });
  f.note(P[1][0] + 30, P[1][1] - 4, "corrupt: sees two pieces");
  f.text(h.cx, h.b + 8, "hidden piece", { size: 15, weight: 600, tone: "secret", anchor: "middle", v: "top" });

  const y0 = 282; f.line([20, y0 - 14], [620, y0 - 14], { stroke: "rule", sw: 1 });
  f.head(20, y0 + 14, "3 of 5");
  const sets = []; for (let a = 1; a <= 5; a++) for (let b = a + 1; b <= 5; b++) sets.push([a, b]);
  const x0 = 122, cw = 49, top = y0 + 62, rh = 40, X = (j) => x0 + cw * (j + 0.5), Y = (i) => top + rh * (i - 0.5);
  f.note(x0 + 5 * cw, y0 + 14, T`piece $\mathbf{s}_U$, by its set $U$`, { anchor: "middle" });
  f.rect(20, top, 600, 2 * rh, { fill: "panel", r: 8, layer: "back" });
  f.rect(X(0) - 21, top - 30, 42, 5 * rh + 32, { fill: f.tone("secret").fill, stroke: "secret", sw: 2, r: 8, layer: "back" });
  sets.forEach((U, j) => { f.text(X(j), top - 14, U.join(","), { size: 15, anchor: "middle", weight: j ? 400 : 700, tone: j ? undefined : "secret", color: "ink2" });
    for (let i = 1; i <= 5; i++) { if (U.includes(i)) f.line([X(j) - 4, Y(i)], [X(j) + 4, Y(i)], { stroke: "ink3", sw: 1.5 });
      else f.circle(X(j), Y(i), 8, { fill: j ? "ink3" : "secret", opacity: j && i > 2 ? 0.55 : undefined }); } });
  for (let i = 1; i <= 5; i++) { f.party(101, Y(i), String(i), { r: 14, corrupt: i <= 2 }); }
  f.note(28, top + rh, "corrupt", { size: 14 });
  f.text(X(0) - 21, top + 5 * rh + 18, "hidden piece", { size: 15, weight: 600, tone: "secret" });
  f.circle(400, top + 5 * rh + 18, 7, { fill: "ink3" }); f.note(413, top + 5 * rh + 18, "held");
  f.line([476, top + 5 * rh + 18], [484, top + 5 * rh + 18], { stroke: "ink3" }); f.note(493, top + 5 * rh + 18, "not held");
});
