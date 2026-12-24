import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";

// 17 of 25. Signer sets that the coordinator runs, the last one included, beside j cheaters.
const choose = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
const J = [0, 1, 2, 3, 4, 5, 6, 7, 8], m = 8;
const search = J.map((j) => [j, choose(25, 17) / choose(25 - j, 17)]);
const names = J.map((j) => [j, j + 1]);
const pairs = J.map((j) => { const a = Math.min(m - j, j); return [j, a + choose(j - a + 2, 2)]; });
const decode = J.map((j) => { const b = 2 * j - m; return [j, 1 + (j <= 4 ? j : 5 + m - j + choose(b + 2, 2) - 1)]; });
const tick = (v) => v.toLocaleString("en-US");

export default figure({ alt: "Signer sets that a coordinator runs at 17 of 25 against the number of cheaters. Random search climbs to 1,081,575. ROAST needs at most 9, and verdicts on pairs at most 45 or 50." }, (f) => {
  const p = plot(f, { x: 20, y: 18, w: 600, h: 400, left: 84,
    X: { min: -0.3, max: 8.9, ticks: J, label: "cheaters among 25 parties" },
    Y: { min: 0.7, max: 3e6, log: true, ticks: [1, 10, 100, 1e3, 1e4, 1e5, 1e6], format: tick, label: "signer sets run, the last one included" },
    lines: [{ points: search, color: "ink2", dash: "5 4", label: "no evidence: random sets, mean", at: 6, dx: -14, dy: -18, anchor: "end" },
      { points: decode, family: "moulin", label: "with pairs, at most", at: 7, dx: 24, dy: -26, anchor: "end" },
      { points: pairs, family: "graupel" },
      { points: names, color: "ink2", label: "ROAST, at most", at: 7, dx: 30, dy: 24, anchor: "end" }],
    points: [...search.slice(1, 8).map(([x, y]) => ({ x, y, family: "dead", hollow: true })),
      { x: 8, y: search[8][1], family: "dead", label: "1,081,575", side: "left", dx: -4 },
      { x: 8, y: decode[8][1], family: "moulin", hollow: true, label: "50", side: "right", dy: -9 },
      { x: 8, y: pairs[8][1], family: "graupel", hollow: true, label: "45", side: "right", dy: 10 },
      { x: 8, y: 9, family: "classical", label: "9", side: "right" }] });
  f.legend(20, p.b + 12, 600, [["moulin", "Majority Moulin"], ["graupel", "Graupel with disputes"]]);
});
