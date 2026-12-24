import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Four coefficients near the edge of a cell, one per row, each with two possible cuts. Pattern A picks a cut that lies on a value and fails. Pattern B picks cuts far from all values, has the lower score, and passes." }, (f) => {
  const gap = 150, strip = 9, rows = [[-95, -90], [-40, 70], [-120, -30], [-65, 140]], A = [0, 0, 1, 1], B = [1, 0, 0, 0];
  const panel = (cx, pick, head, foot, tone) => {
    f.text(cx, 22, head, { anchor: "middle", size: 15, weight: 600 });
    f.line([cx, 40], [cx, 40 + rows.length * 46 + 4], { stroke: "ink3", sw: 1, dash: "4 4" });
    rows.forEach(([l, v], i) => {
      const y = 64 + i * 46, s = 0.82, xs = [cx + l * s, cx + (l + gap) * s];
      f.line([cx - 138, y], [cx + 138, y], { stroke: "ink2" });
      xs.forEach((x, k) => k === pick[i]
        ? (f.rect(x - strip, y - 13, 2 * strip, 26, { fill: f.tone("public").fill, stroke: "public", sw: 1.3, r: 2 }), f.line([x, y - 13], [x, y + 13], { stroke: "public", sw: 2 }))
        : f.line([x, y - 8], [x, y + 8], { stroke: "ink3", sw: 1.5 }));
      f.circle(cx + v * s, y, 6, { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" });
    });
    f.note(cx, 64 + rows.length * 46 - 12, foot, { anchor: "middle", v: "top", tone, weight: 600 });
  };
  panel(165, A, "pattern A", "a value lies at a cut: high score", "secret");
  panel(475, B, "pattern B", "all values clear: low score, chosen", "public");
});
