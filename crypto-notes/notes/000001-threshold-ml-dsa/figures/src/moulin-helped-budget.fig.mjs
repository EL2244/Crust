import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";
const T = String.raw;

// Bytes that the busiest party sends for one signature at N = 25, T = f + 1, batches of 32, FIPS 204's key (p = 0.58), from code/calc/moulin/majority-costs.py.
const packed = [[3, 210e3, 10], [4, 231e3, 9], [5, 251e3, 8], [6, 284e3, 7], [7, 323e3, 6], [8, 379e3, 5], [9, 451e3, 4], [10, 580e3, 3], [11, 816e3, 2]];
const plain = [[1, 736e3], [2, 985e3], [3, 1110e3], [4, 1184e3], [5, 1234e3], [6, 1270e3], [7, 1297e3], [8, 1318e3], [9, 1335e3], [10, 1349e3], [11, 1360e3], [12, 1370e3]];
// Unaided Moulin at 7 and at 17 signers.
const unaided = [[6, 3350000], [16, 3440000]];

export default figure({ alt: "Bytes for one signature against the number of corrupt parties tolerated at N = 25: packed batches climb from 0.21 MB at f = 3 to 0.82 MB at f = 11, a plain batch costs 1.4 MB at f = 12, and unaided Moulin costs 3.4 MB." }, (f) => {
  const p = plot(f, { x: 20, y: 14, w: 600, h: 400,
    X: { min: 0, max: 17, ticks: [1, 3, 5, 8, 10, 12, 14, 16], label: T`corrupt parties tolerated, $f$, among $N = 25$` },
    Y: { min: 1.2e5, max: 4.6e6, log: true, ticks: [2e5, 5e5, 1e6, 2e6, 4e6], format: bytes, label: "bytes sent by the busiest party for one signature" },
    bands: [{ x0: 12.5, x1: 17, y0: 1.2e5, y1: 4.6e6, barred: true, label: "no honest majority to prepare", width: 120 }],
    lines: [
      { points: unaided, family: "moulin", dash: "2 5", sw: 1.8 },
      { points: plain, family: "moulin", dash: "6 4", sw: 1.8, label: T`plain, $2f + 1$ parties`, at: 3, anchor: "middle", dy: -22 },
      { points: packed.map((r) => [r[0], r[1]]), family: "moulin", label: "packed, all 25 parties", at: 4, anchor: "start", dx: 6, dy: 30 },
    ],
    points: [
      ...packed.map((r) => ({ x: r[0], y: r[1], family: "moulin", hollow: true })),
      { x: 12, y: 1370e3, family: "moulin", hollow: true },
      ...unaided.map((r) => ({ x: r[0], y: r[1], family: "moulin", hollow: true, label: r[0] === 6 ? "Unaided Moulin" : undefined, side: "left" })),
    ] });
  for (const [x, y, k] of packed.filter((r) => [3, 8, 11].includes(r[0]))) f.note(p.px(x) - 4, p.py(y) - 20, T`$\kappa = ${k}$`, { anchor: "end", halo: true });
  f.legend(20, p.b + 12, 600, [["hollow", "computed"], ["hatch", "closed to honest-majority preprocessing"]]);
});
