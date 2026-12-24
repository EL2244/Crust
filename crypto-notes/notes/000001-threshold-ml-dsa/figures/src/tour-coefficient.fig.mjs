import { figure, OBSTACLE as O } from "./kit.mjs";
import { rings } from "./tour-parts.mjs";
const T = String.raw;

export default figure({ alt: "A Schnorr nonce is uniform on the whole circle, and a shift leaves it uniform. An ML-DSA nonce fills one eighth of the circle modulo q; shifted by the key it sticks out at one end, so the signer rejects both ends." }, (f) => {
  const { ring, arc, turn, box, ends, X0, X1 } = rings(f);
  const cy = 118, r = 62;
  f.head(160, 24, "Schnorr", { anchor: "middle" }); f.head(470, 24, "ML-DSA", { anchor: "middle" });
  const a = ring(160, cy, r); arc(a, 0, 1, "public");
  f.text(160, cy, "uniform,\nshifted or not", { size: 15, anchor: "middle", color: "ink2" });
  turn(a, 0.13, 0.34, "ink"); a.dot(0.13, "secret"); a.dot(0.34, "public");
  a.label(0.13, T`$y$`, 30); a.label(0.34, T`$z$`, 30); a.label(0.235, T`$+\,cs$`, 30);
  const b = ring(470, cy, r); arc(b, -1 / 16, 1 / 16, "secret");
  f.text(470, cy - 4, T`$\mathbf{y}$ fills $1/8$` + "\n" + T`of the circle mod $q$`, { size: 15, anchor: "middle", color: "ink2", width: 104 });

  // The arc, unrolled. All rows share one axis.
  const y1 = 256, y2 = 336, y3 = 378, y4 = 452, d = 34;
  for (const [t, x] of [[-1 / 16, X0], [1 / 16, X1]]) { const p = b.at(t, r + 6); f.path("M" + p + "C" + [p[0], p[1] + 30] + " " + [x, y1 - 60] + " " + [x, y1 - 17], { stroke: "ink3", sw: 1, dash: "3 3" }); }
  for (const x of [X0, X1]) f.line([x, y1 + 16], [x, y3 + 15], { stroke: "ink3", sw: 1, dash: "3 3" });
  for (const x of [X0 + d, X1 - d]) f.line([x, y2 - 15], [x, y4 - 15], { stroke: "public", sw: 1.3, dash: "3 3", layer: "top" });
  box(y1, 0, "secret"); f.text(320, y1, T`nonce $\mathbf{y}$`, { anchor: "middle" });
  f.note(X0 - 8, y1, T`$-2^{19}$`, { anchor: "end" }); f.note(X1 + 8, y1, T`$2^{19}$`);
  for (const [y, k, s] of [[y2, 1, T`$\mathbf{y} + c\mathbf{s}_1$ under one key`], [y3, -1, "and under another"]]) {
    box(y, k * d, "secret"); f.rect(k > 0 ? X1 - d : X0 - d, y - 15, 2 * d, 30, { fill: "secret", r: 0 });
    f.text(320, y, s, { anchor: "middle" });
    f.arrow(k > 0 ? [X0, y] : [X1, y], k > 0 ? [X0 + d, y] : [X1 - d, y], { gap: 1, color: "ink", sw: 1.6 });
  }
  f.text(X1 + d, y2 - 21, "the ends show the key", { size: 15, weight: 600, tone: "secret", anchor: "end", v: "bottom", halo: true });
  ends(y4, d, d); f.text(320, y4, T`accepted $\mathbf{z}$: the same under every key`, { anchor: "middle" });
  f.badge(X0 - d - 18, y4, O.reject);
  for (const x of [X0, X1]) f.note(x, y4 + 22, "reject", { anchor: "middle", v: "top", weight: 600, color: "ink" });
  f.note(320, y4 + 22, T`shift drawn large: at most $\beta = 196$, beside $2^{19} = 524{,}288$`, { anchor: "middle", v: "top" });
});
