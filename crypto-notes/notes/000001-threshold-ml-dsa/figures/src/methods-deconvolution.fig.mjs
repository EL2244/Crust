import { figure } from "./kit.mjs";
const T = String.raw;

// A discrete Gaussian of standard deviation 6, rescaled to be uniform modulo 9, is a mixture of nine-wide boxes.
const s = 6, R = 60, D = (x) => Math.exp(-x * x / (2 * s * s)), cls = (x) => ((x % 9) + 9) % 9;
const p = Array(9).fill(0); for (let x = -R; x <= R; x++) p[cls(x)] += D(x);
const W = (x) => (Math.abs(x) > R ? 0 : D(x) / (9 * p[cls(x)]));
const nu = (y) => { let t = 0; const x = -Math.abs(y) - 4; for (let k = 0; k < 12; k++) t += W(x - 9 * k) - W(x - 1 - 9 * k); return 9 * t; };

export default figure({ alt: "A discrete Gaussian drawn as a stack of boxes nine values wide." }, (f) => {
  const M = 19, bw = 15, x0 = 320 - bw / 2, base = 300, H = 230 / W(0), pick = { 0: "stock", "-6": "seed", 5: "budget" };
  const used = {};
  const ys = Array.from({ length: 2 * M + 9 }, (_, i) => i - M - 4).sort((a, b) => (a in pick ? Math.abs(a) - 99 : Math.abs(a)) - (b in pick ? Math.abs(b) - 99 : Math.abs(b)));
  for (const y of ys) for (let x = y - 4; x <= y + 4; x++) {
    if (Math.abs(x) > M) continue;
    const h = nu(y) / 9 * H, b = used[x] ?? 0; used[x] = b + h;
    const t = pick[y];
    f.rect(x0 + x * bw, base - b - h, bw - 1.5, h, { fill: t ? f.tone(t).line : "panel", stroke: t ? undefined : "ink3", sw: 0.5, r: 0 });
  }
  f.poly(Array.from({ length: 8 * M + 1 }, (_, i) => { const x = -M + i / 4; return [x0 + x * bw + bw / 2 - 0.7, base - D(x) / (9 * p[0]) * H]; }), { open: true, stroke: "ink2", sw: 1.5 });
  f.line([20, base], [620, base], { stroke: "ink3" });
  Object.entries(pick).sort((a, b) => a[0] - b[0]).forEach(([y, t]) => { const yy = base + (+y ? 4 : 48); f.brace([x0 + (+y - 4) * bw, yy], [x0 + (+y + 5) * bw - 1.5, yy], +y ? "$[-4, 4] " + (y > 0 ? "+ " : "- ") + Math.abs(y) + "$" : "$[-4, 4]$", { tone: t }); });
  f.text(30, 60, T`$D_\sigma \approx U[-4,4] + \nu$`, { size: 18 });
  f.note(30, 88, T`ratio about $1 \pm 2e^{-2\pi^2\sigma^2/81}$`);
});
