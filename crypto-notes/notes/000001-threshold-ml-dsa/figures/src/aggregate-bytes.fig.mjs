import { figure, SIZE } from "./kit.mjs";

// The parts of the outer proof and the folded claim, with lower bounds on the mean size of an opening of this kind.
export default figure({ alt: "Of about 61 kB of the outer proof and the folded claim, 51 kB open the commitment: Merkle paths, rows, the last polynomial, samples and round messages. All other messages take 10 kB. In the mean, openings of this kind cannot go under 39.5 kB on the Johnson bound, or under 20.9 kB on any analysis." }, (f) => {
  const x0 = 24, k = 592 / 61.4, y = 78, h = 54, t = f.tone("stock");
  const parts = [["Merkle paths", 24.1, 1], ["opened rows", 16.0, 1], ["last polynomial, samples, folds", 11.1, 1], ["Keccak layers", 7.5, 0], ["rest", 2.7, 0]];
  let at = 0;
  for (const [name, v, open] of parts) {
    const x = x0 + at * k, w = v * k - 3;
    f.rect(x, y, w, h, { r: 4, fill: open ? t.line : t.fill, stroke: t.line, sw: 1.3 });
    if (w > 30) f.text(x + w / 2, y + h / 2, v.toFixed(1), { anchor: "middle", weight: 600, color: open ? t.on : "ink" });
    f.note(x + w / 2, y + h + 8, w > 30 ? name : name + " **" + v.toFixed(1) + "**", { anchor: "middle", v: "top", width: w > 30 ? Math.max(w + 8, 60) : 34, size: SIZE.min });
    at += v;
  }
  f.brace([x0, y - 8], [x0 + 51.2 * k - 3, y - 8], "the opening: **51 kB**", { flip: true });
  f.brace([x0 + 51.2 * k, y - 8], [x0 + 61.4 * k - 3, y - 8], "all else: **10 kB**", { flip: true });
  const floor = (yy, v, label) => {
    f.rect(x0, yy, v * k, 20, { r: 4, fill: f.hatch(), opacity: 0.55 });
    f.rect(x0, yy, v * k, 20, { r: 4, stroke: "ink2", sw: 1.3 });
    f.text(x0 + v * k + 10, yy + 10, label, { size: SIZE.small });
  };
  f.text(x0, 206, "lower bounds on the mean size of an opening", { weight: 600, size: SIZE.small });
  floor(224, 39.5, "**39.5 kB**, Johnson bound");
  floor(254, 20.9, "**20.9 kB**, any analysis");
});
