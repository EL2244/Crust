import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Repair at 3 of 5. Party 5 held six pieces. Each of them is also held by at least one of the helpers 1, 2 and 3, who send the seeds to the new machine under ML-KEM. The old machine keeps its pieces." }, (f) => {
  const sets = []; for (let a = 1; a <= 5; a++) for (let b = a + 1; b <= 5; b++) sets.push([a, b]);
  const x0 = 126, cw = 49, top = 66, rh = 40, order = [5, 4, 1, 2, 3], X = (j) => x0 + cw * (j + 0.5), Y = (i) => top + rh * (order.indexOf(i) + 0.5), yn = Y(3) + 74;
  f.note(x0 + 5 * cw, 24, T`piece $\mathbf{s}_U$, by its set $U$`, { anchor: "middle" });
  f.rect(20, top + 2 * rh, 600, 3 * rh, { fill: "panel", r: 8, layer: "back" });
  sets.forEach((U, j) => { const need = !U.includes(5), from = [1, 2, 3].find((i) => !U.includes(i));
    f.text(X(j), top - 14, U.join(","), { size: 15, anchor: "middle", color: need ? "ink" : "ink3", weight: need ? 600 : 400 });
    if (need) { f.arrow([X(j), Y(from)], [X(j), yn - 11], { tone: "encrypted", sw: 1.6, layer: "back", gap: 2 }); f.circle(X(j), yn, 9, { fill: "secret" }); }
    for (const i of order) {
      if (U.includes(i)) { if (!need || i > 3 || i < from) f.line([X(j) - 4, Y(i)], [X(j) + 4, Y(i)], { stroke: "ink3", sw: 1.5 }); }
      else if (i === 5) f.circle(X(j), Y(i), 8, { fill: "bg", stroke: "secret", sw: 2, dash: "3 2.5" });
      else f.circle(X(j), Y(i), 8, need && i <= 3 ? { fill: "secret" } : { fill: "ink3", opacity: 0.55 }); } });
  for (const i of order) f.party(104, Y(i), String(i), { r: 14, idle: i > 3 });
  f.note(28, Y(5), "old", { size: 14 }); f.note(28, Y(4), "absent", { size: 14 }); f.note(28, Y(2), "helpers", { size: 14 });
  f.party(104, yn, "5", { r: 14, tone: "secret" }); f.note(28, yn, "new", { size: 14 });
  const yl = yn + 40;
  f.arrow([24, yl], [54, yl], { tone: "encrypted", gap: 0 }); f.note(62, yl, "a seed under ML-KEM");
  f.circle(268, yl, 7, { fill: "bg", stroke: "secret", sw: 2, dash: "3 2.5" }); f.note(282, yl, "still good on the old machine");
});
