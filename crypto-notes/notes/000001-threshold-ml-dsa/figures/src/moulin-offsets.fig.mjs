import { figure, SIZE } from "./kit.mjs";
import { plot } from "./charts.mjs";

// Share of attempts that need 20, 21, ..., 90 hints at 17 signers, with no offset and with the best offset:
// the output of python3 code/calc/moulin/rates.py --figure.
const none = [0,0,0,0,0,0,0,0,0,0.00001,0.00001,0.00002,0.00004,0.00007,0.00012,0.00021,0.00034,0.00054,0.00084,0.00129,0.00192,0.00279,0.00397,0.00551,0.00747,0.00989,0.0128,0.01618,0.02001,0.0242,0.02864,0.03318,0.03765,0.04185,0.04561,0.04875,0.05113,0.05264,0.05322,0.05287,0.05162,0.04955,0.04677,0.04343,0.03968,0.03567,0.03156,0.02749,0.02357,0.0199,0.01655,0.01356,0.01095,0.00871,0.00684,0.00529,0.00404,0.00304,0.00226,0.00167,0.00121,0.00087,0.00062,0.00043,0.0003,0.00021,0.00014,0.0001,0.00006,0.00004,0.00003];
const pick = [0,0,0.00001,0.00002,0.00005,0.0001,0.00021,0.0004,0.00072,0.00127,0.00213,0.00344,0.00535,0.00801,0.01155,0.01606,0.02154,0.02789,0.03492,0.04227,0.04953,0.0562,0.06178,0.06585,0.0681,0.06835,0.06662,0.06309,0.05808,0.052,0.04531,0.03843,0.03175,0.02556,0.02007,0.01537,0.01149,0.00838,0.00598,0.00416,0.00284,0.00189,0.00123,0.00079,0.00049,0.0003,0.00018,0.00011,0.00006,0.00003,0.00002,0.00001,0.00001,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
export default figure({ alt: "The number of hints that an attempt needs. With no offset the mean is 58.7 and 34 percent of attempts stay within the limit of 55. With the best of 8,192 public offsets the mean is 44.9 and 96 percent stay within the limit." }, (f) => {
  const steps = (h) => h.flatMap((v, i) => [[19.5 + i, v], [20.5 + i, v]]);
  const p = plot(f, { x: 20, y: 20, w: 600, h: 320, left: 14, bottom: 56,
    X: { min: 20, max: 90, ticks: [20, 30, 40, 50, 60, 70, 80, 90], label: "hints that the attempt needs" },
    Y: { min: 0, max: 0.088, ticks: [], label: "share of attempts" },
    bands: [{ x0: 55.5, x1: 90 }],
    lines: [{ points: steps(none).slice(1, -1), color: "ink2", area: true, dash: "5 3" }, { points: steps(pick).slice(1, -1), family: "public", area: true, sw: 2.25 }] });
  const { px, py, area } = p;
  f.line([px(55.5), area.t], [px(55.5), area.b], { stroke: "ink", sw: 2.25 });
  f.text(px(55.5) + 10, area.t + 14, "over $\\omega = 55$: no signature", { size: SIZE.small, weight: 600 });
  f.text(px(38.5), py(0.066), "best offset: 96% within the limit", { tone: "public", size: SIZE.small, weight: 600, anchor: "end", width: 130 });
  f.text(px(66), py(0.052), "no offset: 34% within the limit", { color: "ink2", size: SIZE.small, weight: 600, width: 130 });
});
