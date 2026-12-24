import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
const T = String.raw;

// Sums of |c(zeta)|^2 over random challenges, at the 128 pairs of roots, until one sum would pass the budget.
function run(B) {
  let seed = 7; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  const cos = Array.from({ length: 512 }, (_, k) => Math.cos(Math.PI * k / 256)), sum = new Float64Array(128), snap = {}; let n = 0;
  for (;;) {
    const p = Array.from({ length: 256 }, (_, i) => i), c = [];
    for (let i = 0; i < 49; i++) { const j = i + Math.floor(rnd() * (256 - i)); [p[i], p[j]] = [p[j], p[i]]; c.push([p[i], rnd() < 0.5 ? -1 : 1]); }
    const add = Array.from({ length: 128 }, (_, j) => { let re = 0, im = 0; for (const [k, g] of c) { const a = k * (2 * j + 1); re += g * cos[a % 512]; im += g * cos[(a + 384) % 512]; } return re * re + im * im; });
    if (add.some((v, j) => sum[j] + v > B)) return { sum, n, snap };
    add.forEach((v, j) => (sum[j] += v)); n++; snap[n] = Float64Array.from(sum);
  }
}
// The largest count of sessions that a tail bound allows for this budget, at failure chance 2^-192 over 2^40 keys.
function counted(B) { const L = Math.log(2) * 239; let n = 0;
  const need = (N) => { let b = Infinity; for (let i = 1; i < 4000; i++) { const t = i / 4000 / 49; b = Math.min(b, (-N * Math.log(1 - 49 * t) + L) / t); } return b; };
  while (need(n + 1) <= B) n++; return n; }

export default figure({ alt: "The ledger of one key: 128 bars, one for each pair of complex roots, rise with each signature. A signer that only counts sessions must stop early, to leave room for a tail bound. A signer that adds up the bars goes on until the tallest one meets the budget." }, (f) => {
  const B = 27100, r = run(B), k = counted(B), early = r.snap[k];
  const p = plot(f, { x: 20, y: 10, w: 600, h: 320, left: 66,
    X: { min: -1, max: 128, label: T`root $\zeta_j$ of $X^{256}+1$`, ticks: [0, 32, 64, 96, 127] },
    Y: { min: 0, max: 32000, label: T`$\sum \lvert c(\zeta_j)\rvert^2$ over the challenges answered`, ticks: [0, 10000, 20000, 30000], format: (v) => v ? v / 1000 + "k" : "0" } });
  const bw = (p.px(1) - p.px(0)) * 0.72;
  for (let j = 0; j < 128; j++) {
    f.rect(p.px(j) - bw / 2, p.py(r.sum[j]), bw, p.py(early[j]) - p.py(r.sum[j]), { fill: "budget", r: 0, opacity: 0.38 });
    f.rect(p.px(j) - bw / 2, p.py(early[j]), bw, p.py(0) - p.py(early[j]), { fill: "budget", r: 0 });
  }
  f.line([p.area.l, p.py(B)], [p.area.r, p.py(B)], { stroke: "ink", sw: 2.25, layer: "top" });
  f.text(p.area.r - 4, p.py(B) - 6, T`budget $B$`, { size: 15, weight: 600, anchor: "end", v: "bottom" });
  f.text(p.area.cx, p.py(4300), "a count stops here: " + k + " signatures", { size: 15, weight: 600, anchor: "middle", halo: true });
  f.text(p.area.cx, p.py(17000), "the ledger stops here: " + r.n + " signatures", { size: 15, weight: 600, anchor: "middle", halo: true });
});
