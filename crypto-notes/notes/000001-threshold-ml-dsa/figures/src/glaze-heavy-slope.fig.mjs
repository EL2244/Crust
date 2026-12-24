import { figure } from "./kit.mjs";
// The rounding error of a key as a function of the digit, for a sample whose noise is 0.35 of a cell, on 32 digits.
export default figure({ alt: "The error of a key against the verifier's digit, for a noise of 0.35 cells and 32 digits. The points form a staircase. Eleven of them lie on one line of slope one third, and a line of slope one half holds only four." }, (f) => {
  const n = 32, fr = 0.35, th = 0.3, e = (d) => Math.floor(d * fr + th);
  const x0 = 60, w = 550, y0 = 300, h = 270, X = (d) => x0 + (w * d) / (n - 1), Y = (v) => y0 - (h * v) / 12;
  const best = (u, q) => { let top = []; for (let d = 0; d < n; d++) { const on = []; for (let t = 0; t < n; t++) if (q * (e(t) - e(d)) === u * (t - d)) on.push(t); if (on.length > top.length) top = on; } return top; };
  const heavy = best(1, 3), light = best(1, 2);
  f.line([x0 - 14, y0 + 14], [x0 + w + 10, y0 + 14], { stroke: "ink3", sw: 1.4 });
  f.line([x0 - 14, y0 + 14], [x0 - 14, Y(12)], { stroke: "ink3", sw: 1.4 });
  const through = (s, slope, more) => [[X(s[0] - more), Y(e(s[0]) - more * slope)], [X(s.at(-1) + more), Y(e(s.at(-1)) + more * slope)]];
  f.line(...through(heavy, 1 / 3, 0.6), { stroke: "secret", sw: 2 });
  f.line(...through(light, 1 / 2, 3), { stroke: "ink2", sw: 1.6, dash: "6 5" });
  for (let d = 0; d < n; d++) f.circle(X(d), Y(e(d)), heavy.includes(d) ? 5.5 : 4, heavy.includes(d) ? { fill: "secret", stroke: "none", layer: "top" } : { fill: light.includes(d) ? "ink2" : "bg", stroke: "ink2", sw: 1.3, layer: "top" });
  f.note(x0 + w, y0 + 36, "value of $\\Delta$", { anchor: "end" });
  f.note(x0 - 6, 20, "key less $\\Delta w$", { anchor: "start" });
  f.text(X(21.5), Y(5.2), "slope $1/3$: " + heavy.length + " values, **the heavy slope**", { anchor: "start", width: 165 });
  f.note(X(light.at(-1)) + 22, Y(e(light.at(-1))) - 40, "slope $1/2$: " + light.length + " values", { anchor: "end" });
});
