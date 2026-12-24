import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A line of honest votes: a degree-f sharing opens at the first, BLS and our seeds at f + 1." }, (f) => {
  const n = 8, x0 = 60, dx = 30, X = (k) => x0 + dx * k, y = 150;
  f.rect(X(0.5), y - 26, X(n + 0.5) - X(0.5), 52, { fill: f.tone("budget").fill, r: 4, layer: "back" });
  f.rect(X(n + 1.5), y - 26, X(2 * n + 1.5) - X(n + 1.5), 52, { fill: f.hatch(), r: 4, layer: "back", opacity: 0.55 });
  f.arrow([X(0) - 16, y], [X(2 * n + 1) + 34, y], { color: "ink3", gap: 0 });
  for (let k = 1; k <= 2 * n + 1; k++) f.circle(X(k), y, 5, { fill: "bg", stroke: "ink2", sw: 1.6, layer: "top" });
  for (const [k, s] of [[1, "1"], [n, T`$f$`], [n + 1, T`$f+1$`], [2 * n + 1, T`$2f+1$`]]) f.text(X(k) + (k === n ? -6 : k === n + 1 ? 10 : 0), y + 40, s, { anchor: "middle" });
  f.note(X(n + 1) + 10, y + 66, "honest votes in the view", { anchor: "middle", v: "top" });
  f.arrow([X(1), y - 62], [X(1), y - 10], { color: "ink2" });
  f.text(X(1) - 26, y - 70, T`degree-$f$ sharings open`, { v: "bottom", width: 150 });
  f.marker(X(n + 1), y, "seed", { r: 10 });
  f.arrow([X(n + 1), y - 62], [X(n + 1), y - 14], { tone: "seed" });
  f.text(X(n + 1), y - 70, "BLS, Varve and split seed open", { v: "bottom", anchor: "middle", width: 170, tone: "seed", weight: 600 });
  f.brace([X(0.5), y + 92], [X(n + 0.5), y + 92], "a corrupt leader can read the seed and swap its block", { width: 230, tone: "budget" });
  f.brace([X(n + 1.5), y + 92], [X(2 * n + 1.5), y + 92], T`no seed stays hidden: $f$ corrupt shares complete a quorum`, { width: 230 });
});
