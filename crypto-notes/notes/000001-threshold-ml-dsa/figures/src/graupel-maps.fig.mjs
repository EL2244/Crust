import { figure } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";
const T = String.raw;

// The two odd maps on residues mod P: zero up to size DEAD, then runs of equal values. MIX entries are mixed by a sign matrix,
// and an entry sums PAIRS look-ups in each map.
const P = 769, DEAD = 16, MIX = 20480, PAIRS = 2;
const MAPS = [
  { runs: [36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], values: [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137] },
  { runs: [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16], values: [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140] },
];
const DEGREES = [4, 6, 8, 10, 12];

// Exact cumulants of an odd map of a uniform residue, from integer moments.
const K = 12, choose = (n, k) => { let c = 1n; for (let i = 1; i <= k; i++) c = c * BigInt(n - k + i) / BigInt(i); return c; };
function cumulants(counts) {
  const N = BigInt(P), u = [0n], k = [0n];
  for (let n = 1; n <= K; n++) { let m = 0n; if (n % 2 === 0) for (const [v, c] of counts) m += 2n * BigInt(c) * BigInt(v) ** BigInt(n); u.push(m * N ** BigInt(n - 1)); }
  for (let n = 1; n <= K; n++) { let s = u[n]; for (let m = 1; m < n; m++) s -= choose(n - 1, m - 1) * k[m] * u[n - m]; k.push(s); }
  return k;
}
// log2 of the normalized Hermite coefficients of a sum of n independent entries under signs, scaled to variance 1.
function hermite(k, n) {
  const fact = [1]; for (let i = 1; i <= K; i++) fact.push(fact[i - 1] * i);
  const a = k.map((x, j) => (j > 2 ? Number(x) / Number(k[2]) ** (j / 2) * n ** (1 - j / 2) / fact[j] : 0)), e = [1];
  for (let j = 1; j <= K; j++) { let s = 0; for (let i = 3; i <= j; i++) s += i * a[i] * e[j - i]; e.push(s / j); }
  return DEGREES.map((d) => [d, Math.log2(Math.abs(e[d]) * Math.sqrt(fact[d]))]);
}
const add = (ks, times) => ks[0].map((_, j) => BigInt(times) * ks.reduce((s, k) => s + k[j], 0n));
const tuned = add(MAPS.map((m) => cumulants(m.values.map((v, i) => [v, m.runs[i]]))), PAIRS);
const plain = add([cumulants(Array.from({ length: (P - 1) / 2 }, (_, i) => [i + 1, 1]))], 2 * PAIRS);

const steps = (m) => { let x = DEAD; const out = [[0, 0], [x, 0]]; m.runs.forEach((w, i) => { out.push([x, m.values[i]]); x += w; out.push([x, m.values[i]]); }); return out; };
const law = (m) => [[0, 2 * DEAD + 1], ...m.values.flatMap((v, i) => [[v, m.runs[i]], [-v, m.runs[i]]])];
const convolve = (a, b) => { const m = new Map(); for (const [x, c] of a) for (const [y, d] of b) m.set(x + y, (m.get(x + y) || 0) + c * d); return m; };
let entry = new Map([[0, 1]]);
for (let i = 0; i < PAIRS; i++) for (const m of MAPS) entry = convolve(entry, law(m).map(([v, c]) => [v, c / P]));
const BIN = 41, SPAN = 470, bins = new Map(); let variance = 0;
for (const [x, w] of entry) { const j = Math.round(x / BIN); bins.set(j, (bins.get(j) || 0) + w); variance += w * x * x; }

export default figure({ alt: "Two odd step maps send residues mod 769 to small integers. The sum of two look-ups in each map is close to normal, since its Hermite coefficients of degree 4 and 6 nearly vanish. Mixing 20,480 entries shrinks the coefficients of high degree. Tuning and mixing together leave each coefficient of degree 4 to 12 of one coordinate under 2 to the power minus 52." }, (f) => {
  plot(f, { x: 20, y: 20, w: 322, h: 232, left: 38,
    X: { min: 0, max: 384, ticks: [0, 128, 256, 384], label: "residue" }, Y: { min: 0, max: 220, ticks: [0, 100, 200], label: "two odd step maps" },
    lines: [{ points: steps(MAPS[1]), family: "encrypted", label: "second", at: 17, dx: -22, dy: -26 }, { points: steps(MAPS[0]), color: "ink", label: "first", at: 21, dx: 14, dy: -14 }] });
  const sd = Math.sqrt(variance), normal = (x) => BIN * Math.exp(-x * x / (2 * variance)) / (sd * Math.sqrt(2 * Math.PI));
  const h = plot(f, { x: 366, y: 20, w: 254, h: 232, left: 4,
    X: { min: -SPAN, max: SPAN, ticks: [-400, 0, 400], label: "value", format: (v) => String(v).replace("-", "\u2212") }, Y: { min: 0, max: 0.14, ticks: [], label: "sum of four look-ups, normal curve" } });
  for (const [j, w] of bins) if (Math.abs(j) * BIN < SPAN - BIN / 2) f.rect(h.px((j - 0.5) * BIN) + 0.6, h.py(w), h.px(BIN) - h.px(0) - 1.2, h.py(0) - h.py(w), { fill: f.tone("encrypted").fill, stroke: "encrypted", sw: 1, r: 0 });
  f.poly(curve(normal, -SPAN, SPAN).map(([x, y]) => [h.px(x), h.py(y)]), { open: true, stroke: "ink", sw: 1.8 });

  const A = hermite(tuned, 1), B = hermite(plain, MIX), C = hermite(tuned, MIX);
  const p = plot(f, { x: 20, y: 284, w: 600, h: 330, left: 52,
    X: { min: 3.5, max: 12.5, ticks: DEGREES, label: "degree of the Hermite coefficient (zero for a normal value)" },
    Y: { min: -96, max: 0, ticks: [0, -32, -64, -96], label: "size of the coefficient, one coordinate", format: (v) => (v ? T`$2^{${v}}$` : "1") },
    lines: [
      { points: A, color: "ink2", dash: "5 4", label: "tuned maps, not mixed", at: 3, dy: -18, anchor: "middle" },
      { points: B, color: "ink2", dash: "1 5", label: "plain residues, mixed", at: 4, dx: 8, dy: 22, anchor: "end" },
      { points: C, family: "encrypted", sw: 2.6, label: "tuned and mixed", at: 1, dy: 24, anchor: "middle" },
    ] });
  for (const [pts, fill] of [[A, "ink2"], [B, "ink2"], [C, "encrypted"]]) for (const [d, v] of pts) f.circle(p.px(d), p.py(v), 3.6, { fill, stroke: "bg", sw: 1, layer: "top" });
});
