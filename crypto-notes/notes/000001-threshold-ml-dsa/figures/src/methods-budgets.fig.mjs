import { figure } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";
const T = String.raw;

// Pass chances for Gaussian responses under the ML-DSA-65 verifier. Lines are formulas; dots come from code/calc/methods/budgets.py.
const dots = [[4096, 0.99], [8192, 0.97], [10000, 0.94], [11585, 0.88], [13777, 0.777], [16384, 0.557], [19484, 0.28], [23170, 0.081], [27554, 0.009]];
// erfc for x >= 0: the series of erf below 2, the continued fraction above.
const erfc = (x) => {
  const bell = Math.exp(-x * x) / Math.sqrt(Math.PI);
  if (x >= 2) { let f = x; for (let k = 60; k >= 1; k--) f = x + k / 2 / f; return bell / f; }
  let term = x, sum = x; for (let k = 1; k < 40; k++) { term *= 2 * x * x / (2 * k + 1); sum += term; }
  return 1 - 2 * bell * sum;
};
const binomial = (n, p, k) => { let t = (1 - p) ** n, s = t; for (let i = 1; i <= k; i++) { t *= (n - i + 1) / i * p / (1 - p); s += t; } return s; };
const on = (g) => curve((e) => g(2 ** e), 8.7, 18.6, 240).map(([e, p]) => [2 ** e, p]);
const norm = on((s) => (1 - erfc(524091.5 / (s * Math.SQRT2))) ** 1280);
const hints = on((s) => binomial(1536, Math.min(0.9, Math.sqrt(2 / Math.PI) * Math.hypot(s, 16553.8) / 523776), 55));

export default figure({ alt: "Pass chance of the verifier's tests against the standard deviation of a Gaussian response." }, (f) => {
  const p = plot(f, { x: 20, y: 16, w: 600, h: 330, left: 44, X: { min: 2 ** 8.7, max: 2 ** 18.6, log: true, ticks: [10, 12, 14, 16, 18].map((e) => 2 ** e), format: (v) => "$2^{" + Math.log2(v) + "}$", label: "standard deviation of one coefficient" },
    Y: { min: 0, max: 1.08, ticks: [0, 0.5, 1], label: "chance that the verifier's test passes" },
    lines: [{ points: norm, family: "shared", sw: 2.5 }, { points: hints, family: "budget", sw: 2.5 }] });
  for (const [s, v] of dots) f.circle(p.px(s), p.py(v), 3.6, { fill: "bg", stroke: "budget", sw: 1.8, layer: "top" });
  f.text(p.px(12500), p.py(0.62), T`$\mathbf{z}'$: at most` + "\n55 hints", { anchor: "end", tone: "budget", weight: 600, size: 15, halo: true });
  f.text(p.px(125000), p.py(0.33), T`$\mathbf{z}$: norm under` + "\n" + T`$\gamma_1 - \beta$`, { anchor: "end", tone: "shared", weight: 600, size: 15, halo: true });
  f.line([p.px(680), p.py(0)], [p.px(680), p.py(0.3)], { stroke: "secret", sw: 2.5 });
  f.text(p.px(680) + 8, p.py(0.17), "length of each half of the shift:\n" + T`$\lVert c\mathbf{s}_1\rVert \approx 650,\; \lVert c\mathbf{s}_2\rVert \approx 710$`, { tone: "secret", size: 15, halo: true });
  f.arrow([p.px(14500) + 8, p.py(0.75)], [p.px(140000) - 6, p.py(0.75)], { both: true, label: T`$\times 10$` });
});
