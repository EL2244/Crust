import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Four games in a column, with two exits to ML-DSA itself." }, (f) => {
  const X = 190, W = 300, ys = [44, 160, 276, 392];
  const g = [
    f.step(X, ys[0], T`**real protocol**: parties hold $\mathbf{s}$`, { w: W, tone: "secret" }),
    f.step(X, ys[1], T`**simulated**: only $\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2$`, { w: W, tone: "public" }),
    f.step(X, ys[2], T`**no key**: $\mathbf{t}$ uniform`, { w: W, tone: "public" }),
    f.step(X, ys[3], "**SelfTargetMSIS** solved", { w: W, tone: "stock" }),
  ];
  f.arrow(g[0].at(0.16, 1), g[1].at(0.16, 0), { sw: 3, color: "ink" });
  f.text(g[0].l + 66, (ys[0] + ys[1]) / 2, T`**1** program $H$, hide rejections` + "\n*differs for each design*", { size: 15 });
  f.arrow(g[1].at(0.16, 1), g[2].at(0.16, 0));
  f.text(g[0].l + 66, (ys[1] + ys[2]) / 2, "**2** MLWE at the key's distribution", { size: 15 });
  f.arrow(g[2].at(0.16, 1), g[3].at(0.16, 0));
  f.text(g[0].l + 66, (ys[2] + ys[3]) / 2, "**3** the verifier's three checks", { size: 15 });
  const s = f.step(540, (ys[0] + ys[1]) / 2, T`**ML-DSA** forged, $\mathbf{t}_0$ public`, { w: 150, tone: "stock" });
  f.arrow(g[0].right, s.top, { via: [[s.cx, ys[0]]], dash: true });
  f.note(g[0].r + 12, ys[0] - 6, "standard key and nonce", { v: "bottom" });
  f.arrow(g[1].right, s.bottom, { via: [[s.cx, ys[1]]], dash: true });
  f.note(g[1].r + 12, ys[1] + 6, "standard key", { v: "top" });
  f.brace([g[0].r + 14, ys[1] + 44], [g[0].r + 14, ys[3] + 20], "one lemma for all designs", { width: 190 });
});
