import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Bytes that the busiest party sends for one signature against committee size. Unpacked, the cost rises from 725 kB at 3 of 5 to 1.45 MB at 86 of 128. Packed, it falls from 0.70 MB at 7 of 10 to 0.17 MB at 86 of 128." }, (f) => {
  const plain = [[5, 725e3], [10, 1091e3], [25, 1298e3], [100, 1434e3], [128, 1451e3]], packed = [[10, 698e3, 2], [25, 363e3, 5], [100, 187e3, 16], [128, 171e3, 22]];
  plot(f, { x: 20, y: 16, w: 600, h: 380, X: { min: 4, max: 170, log: true, ticks: [5, 10, 25, 50, 100], label: T`committee size $N$, with $T \approx 2N/3$` },
    Y: { min: 1e5, max: 2.2e6, log: true, ticks: [1e5, 2e5, 5e5, 1e6, 2e6], format: bytes, label: "bytes sent by the busiest party for one signature" },
    lines: [{ points: plain, color: "ink2", dash: "5 4", label: "unpacked", at: 2, dy: -20, anchor: "middle" }, { points: packed.map((p) => p.slice(0, 2)), family: "moulin", label: "packed", at: 1, dx: 74, dy: 12, anchor: "start" }],
    points: [...plain.map(([x, y]) => ({ x, y, family: "moulin", hollow: true })),
      ...packed.map(([x, y, k], i) => ({ x, y, family: "moulin", hollow: true, label: T`$\kappa = ` + k + "$", side: i === 3 ? "below" : i === 2 ? "left" : "left", dy: i === 3 ? 0 : 10 }))] });
});
