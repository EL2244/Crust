import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One signing attempt of Schnorr beside one of ML-DSA, with a line where the message arrives. ML-DSA adds short values, a rounded commitment and a rejection test." }, (f) => {
  const A = 196, B = 450, y0 = 62, dy = 58, gap = 26, Y = (i) => y0 + 24 + i * dy + (i >= 4 ? gap : 0), H = 8 * dy + gap + 40;
  f.panel(108, y0 - 44, 176, H); f.panel(300, y0 - 44, 320, H);
  f.head(A, y0 - 20, "Schnorr", { anchor: "middle" }); f.head(B + 8, y0 - 20, "ML-DSA", { anchor: "middle" });
  ["key", "nonce", "commit", "rounding", "challenge", "respond", "test", "output"].forEach((s, i) => f.note(20, Y(i), s, { weight: 600 }));

  const chain = (bs) => bs.slice(1).forEach((b, i) => f.arrow(bs[i].bottom, b.top));
  f.value(A, Y(0), T`$s$ uniform`, "secret");
  chain([
    f.value(A, Y(1), T`$y$ uniform`, "secret"),
    f.value(A, Y(2), T`$W = yG$`, "public"),
    f.value(A, Y(4), T`$c = H(W, \mu)$`, "public"),
    f.value(A, Y(5), T`$z = y + cs$`, "public"),
    f.value(A, Y(7), T`$(c, z)$`, "public"),
  ]);
  const s = f.value(B, Y(0), T`$\mathbf{s}_1, \mathbf{s}_2$ short`, "secret");
  const y = f.value(B, Y(1), T`$\mathbf{y}$ short`, "secret"), w = f.value(B, Y(2), T`$\mathbf{w} = \mathbf{A}\mathbf{y}$`, "secret");
  const w1 = f.value(B, Y(3), T`$\mathbf{w}_1 = \mathsf{HighBits}(\mathbf{w})$`, "public"), c = f.value(B, Y(4), T`$c = H(\mu, \mathbf{w}_1)$`, "public");
  const z = f.value(B, Y(5), T`$\mathbf{z} = \mathbf{y} + c\mathbf{s}_1$`, "secret");
  const g = f.gate(B, Y(6), T`$\mathbf{z}$ and $\mathbf{w}_0 - c\mathbf{s}_2$ small?`, { hard: true }), out = f.value(B, Y(7), T`$(\tilde{c}, \mathbf{z}, \mathbf{h})$`, "public");
  chain([y, w, w1, c, z, g]); f.arrow(g.bottom, out.top);
  f.note(out.r + 12, out.cy, "pass");
  f.arrow(g.right, y.right, { via: [[604, g.cy], [604, y.cy]], dash: true });
  f.note(596, w.cy - 2, "fail: about\n4 in 5", { anchor: "end" });
  for (const [b, k, d] of [[s, O.short, 20], [y, O.short, 20], [w1, O.rounding, 20], [g, O.reject, 16], [out, O.rounding, 20]]) f.badge(b.l - d, b.cy, k, { under: "panel" });

  // The line at which the message arrives, as a group sees it.
  const m = (Y(3) + Y(4)) / 2;
  f.line([20, m], [620, m], { stroke: "ink", sw: 2, dash: "1 6" });
  f.text(292, m, T`the message $\mu$ arrives`, { size: 15, weight: 600, anchor: "middle", halo: true });
  const L = f.legend(20, y0 - 44 + H + 12, 600, [["secret", "stays secret"], ["public", "may open"], [O.short, "short values"], [O.reject, "rejection"], [O.rounding, "rounding, hints"]], { gap: 16 });
  f.note(20, L.b + 14, T`FIPS 204 derives $\mathbf{y}$ once it has the message. A group prepares it ahead.
$\mathbf{w}_0$ is the low part of $\mathbf{w}$, $\tilde{c}$ the hash that gives $c$, and $\mathbf{h}$ the hint.`, { v: "top", width: 600 });
});
