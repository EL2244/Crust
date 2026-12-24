import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two runs of a resharing to 25 parties with the same first half: 8 parties are kept late until the old parties stop. In the honest run 8 others then crash, and the remaining 9 sign with the 8 late ones. In the attack the 9 are corrupt and play the 8 late ones from public data on one machine, and the same signature comes out." }, (f) => {
  const x0 = 150, D = 330, x1 = 520, h = 20;
  const bar = (a, b, y, tone, o = {}) => f.rect(a, y - h / 2, b - a, h, { fill: o.empty ? "none" : f.tone(tone).fill, stroke: tone, sw: 1.3, r: 4, dash: o.dash });
  const cross = (x, y) => { for (const s of [1, -1]) f.line([x - 7, y - s * 7], [x + 7, y + s * 7], { stroke: "ink", sw: 2.2, layer: "top" }); };
  const run = (y0, title, attack) => {
    f.panel(10, y0, 620, 186);
    f.head(24, y0 + 22, title);
    const ys = [y0 + 56, y0 + 90, y0 + 124, y0 + 158];
    ["old parties", T`$F$: 8 parties`, T`$Z$: 9 parties`, T`$L$: 8 parties`].forEach((s, i) => f.text(24, ys[i], s, { size: SIZE.small, color: attack && i === 2 ? "ink" : "ink2", weight: attack && i === 2 ? 600 : 400 }));
    bar(x0, D - 4, ys[0], "shared"); bar(x0, D - 4, ys[1], "shared"); bar(x0, D - 4, ys[2], "shared");
    bar(x0, D - 4, ys[3], "ink3", { empty: true, dash: "4 4" });
    ["deal shares", "receive shares", "receive shares"].forEach((s, i) => f.text((x0 + D) / 2, ys[i], s, { size: SIZE.small, anchor: "middle" }));
    f.text((x0 + D) / 2, ys[3], "late", { size: SIZE.small, anchor: "middle", color: "ink2" });
    f.line([D, y0 + 36], [D, y0 + 176], { stroke: "ink", sw: 1.4, dash: "2 3" });
    f.note(D + 10, ys[0], "have stopped");
    if (attack) {
      f.note(D + 10, ys[1], "not asked");
      f.rect(D + 6, ys[2] - 18, x1 - D, ys[3] - ys[2] + 36, { fill: "none", stroke: "secret", sw: 2, r: 7 });
      bar(D + 14, x1 - 2, ys[2], "shared"); bar(D + 14, x1 - 2, ys[3], "public");
      f.text((D + x1 + 12) / 2, ys[2], "true shares", { size: SIZE.small, anchor: "middle" });
      f.text((D + x1 + 12) / 2, ys[3], "played on public data", { size: SIZE.small, anchor: "middle" });
    } else {
      cross(D + 18, ys[1]); f.note(D + 34, ys[1], "crash");
      bar(D + 14, x1 - 2, ys[2], "shared"); bar(D + 14, x1 - 2, ys[3], "public");
      f.text((D + x1 + 12) / 2, ys[2], "true shares", { size: SIZE.small, anchor: "middle" });
      f.text((D + x1 + 12) / 2, ys[3], "read public data", { size: SIZE.small, anchor: "middle" });
    }
    const v = f.value(584, (ys[2] + ys[3]) / 2, T`$\mathsf{sig}$`, "stock");
    f.arrow([x1 + 10, (ys[2] + ys[3]) / 2], v.left);
  };
  run(8, "An honest run: 17 parties must sign", false);
  run(206, "The attack: 9 parties forge, on one machine", true);
});
