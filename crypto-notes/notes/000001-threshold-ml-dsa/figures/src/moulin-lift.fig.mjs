import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Shares modulo P sum to the value plus an unknown multiple of P. Scaling by q over P maps the ruler of length P onto the ruler of length q, so each multiple of P lands on a multiple of q and vanishes. Each party adds a dither and rounds." }, (f) => {
  const x0 = 40, wP = 186, wq = 124, x1 = 320 - 1.5 * wq, yP = 96, yq = 268, val = 0.2, k = 2;
  const ruler = (x, y, w, names, tone) => { for (let i = 0; i < 3; i++) f.rect(x + i * w, y - 13, w, 26, { fill: i % 2 ? "panel" : "bg", stroke: "ink3", sw: 1, r: 0, layer: "back" });
    names.forEach((s, i) => { f.line([x + i * w, y - 19], [x + i * w, y + 19], { stroke: "ink", sw: 2 }); }); };
  ruler(x0, yP, wP, [0, 1, 2, 3]); ruler(x1, yq, wq, [0, 1, 2, 3]);
  ["$0$", "$P$", "$2P$", "$3P$"].forEach((s, i) => f.text(x0 + i * wP, yP - 25, s, { anchor: "middle", v: "bottom" }));
  ["$0$", "$q$", "$2q$", "$3q$"].forEach((s, i) => f.text(x1 + i * wq, yq + 25, s, { anchor: "middle", v: "top" }));
  for (let i = 0; i < 4; i++) f.line([x0 + i * wP, yP + 19], [x1 + i * wq, yq - 19], { stroke: "ink3", sw: 1.2, dash: "4 4" });
  const dot = (x, y, hollow) => f.circle(x, y, 6.5, hollow ? { fill: "bg", stroke: "shared", sw: 2, layer: "top" } : { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" });
  const a = x0 + val * wP, b = x0 + (k + val) * wP, c = x1 + val * wq, d = x1 + (k + val) * wq;
  dot(a, yP, true); dot(b, yP); dot(c, yq, true); dot(d, yq);
  f.text(a + 8, yP - 25, "$\\Lambda x$", { tone: "shared", anchor: "middle", v: "bottom" });
  f.text(b + 50, yP - 25, "$\\Lambda x + 2P$", { tone: "shared", anchor: "middle", v: "bottom" });
  f.note(b + 50, yP - 50, "what the shares sum to", { tone: "shared", anchor: "middle", v: "bottom" });
  f.arrow([b, yP + 8], [d, yq - 34], { tone: "shared", sw: 2 });
  f.text(319, (yP + yq) / 2 - 14, "each party scales by $q/P$, dithers and rounds", { size: SIZE.small, anchor: "middle", width: 136, weight: 500 });
  const bell = (cx) => { const pts = Array.from({ length: 41 }, (_, i) => { const t = -3 + i * 0.15; return [cx + 7 * t, yq - 13 - 20 * Math.exp(-t * t / 2)]; });
    f.poly(pts, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.4 }); };
  bell(d);
  f.text(d + 28, yq - 30, "dithers", { tone: "secret", size: SIZE.small, weight: 600 });
  f.arrow([d, yq + 52], [c, yq + 52], { tone: "shared", sw: 2, gap: 0 });
  f.line([d, yq + 8], [d, yq + 52], { stroke: "shared", sw: 1.2, dash: "3 3" }); f.line([c, yq + 8], [c, yq + 46], { stroke: "shared", sw: 1.2, dash: "3 3" });
  f.text((c + d) / 2, yq + 60, "multiples of $q$ vanish, which leaves $y \\approx x/2g$", { tone: "shared", size: SIZE.small, weight: 600, anchor: "middle", v: "top" });
});
