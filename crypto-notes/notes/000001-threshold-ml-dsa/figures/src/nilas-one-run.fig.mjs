import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A grid of parties against keys. Each key is made by three parties. The reduction guesses the instance of one honest signer under the forged key and plants the challenge there. Every other instance holds real secrets, so the adversary may corrupt those parties at any time." }, (f) => {
  const x0 = 132, dx = 96, y0 = 74, dy = 56, sets = [[0, 1, 3], [1, 2, 4], [0, 2, 3], [1, 3, 4], [0, 2, 4]], bad = new Set([0, 3]), hit = [2, 2];
  sets.forEach((S, k) => { const cx = x0 + k * dx;
    f.panel(cx - 38, y0 - 28, 76, 5 * dy - 2, k === hit[0] ? { tone: "budget" } : {});
    f.text(cx, 24, k === hit[0] ? "forged key" : "key " + (k + 1), { size: 15, weight: k === hit[0] ? 600 : 400, anchor: "middle", color: k === hit[0] ? "ink" : "ink2" });
    for (const i of S) { const cy = y0 + i * dy;
      if (k === hit[0] && i === hit[1]) { f.rect(cx - 30, cy - 17, 60, 34, { fill: "bg", stroke: "ink", sw: 2.25, dash: "5 3", r: 7 }); f.text(cx, cy, "MLWE", { size: 15, weight: 600, anchor: "middle" }); }
      else f.value(cx, cy, "real", "secret", { size: 14, w: 62, h: 30, sign: false }); } });
  for (let i = 0; i < 5; i++) f.party(50, y0 + i * dy, String(i + 1), { corrupt: bad.has(i) });
  const y = y0 + 5 * dy + 4;
  f.text(20, y, T`The planted share is a standard secret plus the reduction's own noise, $\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2 + \bar{\mathbf{A}}\nu$.`, { size: 15, color: "ink2", v: "top", width: 600 });
});
