import { figure, SIZE } from "./kit.mjs";
import { plot } from "./charts.mjs";

const choose = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; };
const tries = (f) => choose(25, 17) / choose(25 - f, 17), show = (v) => Math.round(v).toLocaleString("en-US");

export default figure({ alt: "The expected number of random signer sets to try before one holds no cheater, at 17 of 25. It is 41 with three cheaters, 949 with five and 1,081,575 with eight. With nine or more no clean set exists." }, (f) => {
  const xs = [0, 1, 2, 3, 4, 5, 6, 7, 8];
  const p = plot(f, { x: 20, y: 20, w: 600, h: 380, left: 70, bottom: 54,
    X: { min: -0.4, max: 10.4, ticks: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], label: "cheaters among 25 parties" },
    Y: { min: 0.6, max: 4e6, log: true, ticks: [1, 100, 1e4, 1e6], format: show, label: "random sets of 17 to try, on average, until one is clean" },
    bands: [{ x0: 8.5, x1: 10.4, label: "no clean set exists", width: 86 }],
    lines: [{ points: xs.map((x) => [x, tries(x)]), family: "moulin" }],
    points: xs.map((x) => ({ x, y: tries(x), family: "moulin", hollow: true, label: [3, 5, 8].includes(x) ? show(tries(x)) : undefined, side: "left", dy: -6 })) });
});
