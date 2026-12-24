import { figure } from "./kit.mjs";
const T = String.raw;

// One coefficient of the key, as seen by a reader who takes T - 1 shares in each of four epochs.
export default figure({ alt: "One coefficient of the key over four epochs. With short pieces, each epoch confines the coefficient to a window of nine values, and the windows intersect until one value is left. With uniform shares, every value stays possible in every epoch." }, (f) => {
  const lo = -7, hi = 11, c = 19, x0 = 92, y0 = 96, dy = 52, h = 24, key = 2;
  const px = (v) => x0 + (v - lo) * c;
  const missing = [3, -2, 4, -4];
  const rx = 486, rw = 134, bottom = y0 + 4 * dy + 34;
  f.panel(x0 - 12, 14, (hi - lo + 1) * c + 24, bottom - 14);
  f.panel(rx - 12, 14, rw + 24, bottom - 14);
  f.head(x0 + (hi - lo + 1) * c / 2, 34, "short pieces", { anchor: "middle", v: "middle" });
  f.note(x0 + (hi - lo + 1) * c / 2, 60, T`key less one piece in $[-4, 4]$`, { anchor: "middle", v: "middle" });
  f.head(rx + rw / 2, 34, "uniform shares", { anchor: "middle", v: "middle" });
  f.note(rx + rw / 2, 60, T`too few points`, { anchor: "middle", v: "middle" });
  let a = lo, b = hi;
  missing.forEach((p, e) => {
    const y = y0 + e * dy, l = key - p - 4, r = key - p + 4;
    a = Math.max(a, l); b = Math.min(b, r);
    f.note(70, y + h / 2, "epoch " + (e + 1), { anchor: "end", v: "middle" });
    for (let v = lo; v <= hi; v++) {
      const seen = v >= l && v <= r, left = v >= a && v <= b;
      if (left) f.rect(px(v) + 1, y, c - 2, h, { fill: "secret", stroke: "secret", sw: 1.2, r: 3 });
      else if (seen) f.rect(px(v) + 1, y, c - 2, h, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.2, r: 3 });
      else f.rect(px(v) + 1, y, c - 2, h, { fill: "none", stroke: "rule", sw: 1, r: 3 });
    }
    f.rect(rx, y, rw, h, { fill: "shared", stroke: "shared", sw: 1.2, r: 3 });
  });
  const yb = y0 + 4 * dy - 8;
  f.arrow([px(key) + c / 2, yb + 6], [px(key) + c / 2, yb - 16]);
  f.text(px(key) + c / 2, yb + 10, "one value is left", { anchor: "middle", v: "top", size: 15, weight: 600, tone: "secret" });
  f.text(rx + rw / 2, yb + 10, "all values stay", { anchor: "middle", v: "top", size: 15, weight: 600, tone: "shared" });
  const yl = bottom + 22;
  f.rect(x0, yl - 8, 16, 16, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.2, r: 3 });
  f.note(x0 + 24, yl, "fits this epoch", { v: "middle" });
  f.rect(x0 + 170, yl - 8, 16, 16, { fill: "secret", stroke: "secret", sw: 1.2, r: 3 });
  f.rect(x0 + 190, yl - 8, 16, 16, { fill: "shared", stroke: "shared", sw: 1.2, r: 3 });
  f.note(x0 + 214, yl, "fits all epochs so far", { v: "middle" });
});
