import { figure } from "./kit.mjs";
const T = String.raw;

// Each strip shows summed lock coordinates modulo 2^11, with 0 at mid height. The points are drawn from a fixed seed.
const DATA = { modulus: 2048, band: 400, bits: 3, noise: 17.5, first: 44, second: 24 };

export default figure({ alt: "Three cases of an attempt, and what the coordinator sees in the two locks. On a true report and an accepted attempt the first lock's values sit on the grid of symbols and the second lock is uniform. On a true report and a rejected attempt the first lock is uniform and all 24 values of the second lie near zero. On a false report or a spoiled share of the lock both are uniform, and a dispute may follow." }, (f) => {
  let seed = 19; const u = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  const normal = () => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
  const x0 = 132, w1 = 226, x1 = x0 + w1 + 14, w2 = 134, x2 = x1 + w2 + 14, h = 112, top = 84, dy = h + 22, M = DATA.modulus;
  f.text(x0 + w1 / 2, 26, "first lock", { weight: 600, anchor: "middle" });
  f.text(x0 + w1 / 2, 54, "opens on a true pass", { size: 15, anchor: "middle", tone: "encrypted" });
  f.text(x1 + w2 / 2, 26, "second lock", { weight: 600, anchor: "middle" });
  f.text(x1 + w2 / 2, 54, "on a true rejection", { size: 15, anchor: "middle", tone: "encrypted" });
  const strip = (x, y, w, count, open, grid) => {
    const py = (v) => y + h / 2 - (h - 12) * ((((v + M / 2) % M) + M) % M - M / 2) / M;
    f.rect(x, y, w, h, { fill: open ? f.tone("public").fill : "panel", stroke: open ? "public" : "rule", sw: open ? 1.6 : 1, r: 6, layer: "back" });
    if (grid) for (let k = -3; k <= 4; k++) f.line([x + 5, py(k * M / 8 - M / 16)], [x + w - 5, py(k * M / 8 - M / 16)], { stroke: open ? "public" : "ink3", sw: 0.8, opacity: open ? 0.55 : 0.4 });
    else for (const v of [-DATA.band, DATA.band]) f.line([x + 5, py(v)], [x + w - 5, py(v)], { stroke: open ? "public" : "ink3", sw: 1, dash: "3 3" });
    for (let i = 0; i < count; i++) {
      const v = !open ? u() * M : (grid ? Math.floor(u() * 8) * M / 8 - M / 16 : 0) + DATA.noise * normal();
      f.circle(x + 9 + (w - 18) * i / (count - 1), py(v), 2.7, { fill: open ? "public" : "encrypted", layer: "top" });
    }
  };
  const rows = [
    ["true report, accepted", true, false, "**signed**", "strings read"],
    ["true report, rejected", false, true, "**rejected**", "next attempt"],
    ["false report, or a spoiled lock share", false, false, "**missed**", "a dispute\nmay follow"],
  ];
  rows.forEach(([name, a, b, verdict, then], i) => {
    const y = top + i * dy;
    f.text(20, y + h / 2, name, { size: 15, width: 104 });
    strip(x0, y, w1, DATA.first, a, true); strip(x1, y, w2, DATA.second, b, false);
    if (b) f.text(x1 + w2 / 2, y + 19, T`within $\pm 400$`, { size: 14, anchor: "middle", tone: "public" });
    f.text(x2, y + h / 2 - 11, verdict); f.note(x2, y + h / 2 + 3, then, { v: "top" });
  });
  const yb = top + 3 * dy - 16;
  f.brace([x0, yb], [x0 + w1, yb], "unlock strings, 3 bits per value"); f.brace([x1, yb], [x1 + w2, yb], "24 values, no string");
});
