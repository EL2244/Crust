import { figure, SIZE } from "./kit.mjs";

// Areas are to scale: one square unit stands for the same number of bytes in both objects.
export default figure({ alt: "One BLS certificate of 48 bytes beside a list of 17 ML-DSA signatures, drawn to scale." }, (f) => {
  const N = 25, set = [0, 1, 2, 4, 5, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 22, 24], k = 1.55, s = Math.sqrt(3309) * k, b = Math.sqrt(48) * k;
  const x0 = 22, step = s + 12, c = 599 / N, y1 = 46, y2 = y1 + c + 14;
  f.text(x0, 26, "a list of votes", { weight: 600 }); f.note(x0 + 132, 26, "17 of 25 validators, 56 kB"); f.note(617, 26, "bitmap, enlarged", { size: SIZE.min, anchor: "end" });
  for (let i = 0; i < N; i++) f.rect(x0 + i * c, y1, c - 4, c - 4, { fill: set.includes(i) ? "stock" : "bg", stroke: set.includes(i) ? "stock" : "ink3", sw: 1.1, r: 3 });
  set.forEach((v, i) => { const x = x0 + (i % 6) * step, y = y2 + Math.floor(i / 6) * step;
    f.rect(x, y, s, s, { fill: f.tone("stock").fill, stroke: "stock", sw: 1.2, r: 3 });
    f.text(x + s / 2, y + s / 2 - (i ? 0 : 10), String(v + 1), { size: SIZE.small, anchor: "middle", color: "ink2" });
    if (!i) f.text(x + s / 2, y + s / 2 + 12, "3,309 B", { size: SIZE.small, anchor: "middle", weight: 600 }); });
  const x = x0 + 5 * step + s / 2, y = y2 + 2 * step;
  f.rect(x - b / 2, y + 20, b, b, { fill: "ink", r: 1.5 });
  f.text(x, y + 52, "BLS", { size: SIZE.small, anchor: "middle", color: "ink2" }); f.text(x, y + 72, "48 B", { size: SIZE.small, anchor: "middle", weight: 600 });
});
