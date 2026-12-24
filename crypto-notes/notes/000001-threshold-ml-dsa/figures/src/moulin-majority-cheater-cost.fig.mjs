import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";

// 17 of 25, batches of four attempts. The bound counts failed sets; a set costs about 3.2 MB and the last one 3.1 MB.
const failed = (j, f = 8, e = 8) => { const j0 = Math.floor(Math.min(f, e) / 2), b = 2 * j - e; return j <= j0 ? j : j0 + 1 + (b <= 0 ? j : e - j + (b + 2) * (b + 1) / 2 - 1); };
// The search draws sets at random, with repetition: 3.698 MB for each of C(25, 17) / C(25 - j, 17) draws, and 0.181 MB for the rest (code/calc/moulin/majority-swap.py).
const choose = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; };
const search = [0, 1, 2, 3, 4, 5, 6, 7, 8].map((j) => [j, 0.181e6 + 3.698e6 * choose(25, 17) / choose(25 - j, 17)]);
// Means of ten runs of code/moulin/majority (bench group cheaters): each cheater flips one bit at one random step of every batch or online phase.
const runs = [3.14, 5.31, 7.58, 11.4, 12.3, 16, 20.4, 25.6, 30.2].map((v, j) => [j, v * 1e6]);
const packed = [1.1, 2.28, 3.25, 4.27, 6.71, 7.34, 11.7, 15.1, 21.3].map((v, j) => [j, v * 1e6]);
const bound = [0, 1, 2, 3, 4, 5, 6, 7, 8].map((j) => [j, 3.1e6 + 3.2e6 * failed(j)]);
const unit = (v) => ({ 6: "1 MB", 7: "10 MB", 8: "100 MB", 9: "1 GB", 10: "10 GB", 11: "100 GB", 12: "1 TB", 13: "10 TB" })[Math.round(Math.log10(v))];

export default figure({ alt: "Bytes until a first signature at 17 of 25 against the number of cheaters. Random draws of signer sets climb to 4.0 TB. With identification the measured mean reaches 30 MB, or 21 MB on packed batches, and the bound on failed sets corresponds to about 160 MB." }, (f) => {
  const p = plot(f, { x: 20, y: 18, w: 600, h: 400, left: 66,
    X: { min: -0.3, max: 8.4, ticks: [0, 1, 2, 3, 4, 5, 6, 7, 8], label: "cheaters among 25 parties" },
    Y: { min: 5e5, max: 1e13, log: true, format: unit, label: "bytes sent by a party until a first signature" },
    lines: [{ points: search, color: "ink2", dash: "5 4", label: "random draws of a set", at: 6, dx: -22, dy: -16, anchor: "end" },
      { points: bound, family: "moulin", dash: "5 4", sw: 1.6, label: "bound on failed sets", at: 6, dx: -14, dy: -20, anchor: "middle" },
      { points: runs, family: "moulin" },
      { points: packed, family: "moulin", sw: 1.4, label: "random cheaters: plain, packed", at: 5, dx: 6, dy: 30, anchor: "middle" }],
    points: [...search.map(([x, y]) => ({ x, y, family: "dead", hollow: true })).slice(1), ...runs.map(([x, y]) => ({ x, y, family: "moulin" })), ...packed.map(([x, y]) => ({ x, y, family: "moulin" })),
      { x: 8, y: bound[8][1], family: "moulin", hollow: true, label: "160 MB", side: "above" },
      { x: 8, y: search[8][1], family: "dead", hollow: true, label: "4.0 TB", side: "left", dx: -6, dy: -4 }, { x: 4, y: search[4][1], family: "dead", hollow: true, label: "668 MB", side: "left", dx: -6, dy: -6 }, { x: 8, y: 30.2e6, family: "moulin", label: "30 MB", side: "left", dx: -4, dy: -13 }, { x: 8, y: 21.3e6, family: "moulin", label: "21 MB", side: "below" }] });
  f.legend(20, p.b + 12, 600, [["filled", "measured mean"], ["hollow", "computed"]]);
});
