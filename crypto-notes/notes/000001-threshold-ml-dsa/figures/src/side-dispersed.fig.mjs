import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Under encryption the signature is added to a stream from a short wrap key. The wrapped words become the top coefficients of a polynomial whose low coefficient is uniform. Each holder sends one noisy point, and windows of neighbouring points return the words. Tokens from T approvers give the wrap key, which opens the signature." }, (f) => {
  f.panel(20, 16, 600, 76, { tone: "encrypted" });
  const s = f.value(96, 54, T`$\mathsf{sig}$`, "encrypted");
  f.text(160, 54, T`$\oplus$`, { size: 20, anchor: "middle" });
  const k = f.value(262, 54, T`stream of $\mathsf{wk}$`, "encrypted");
  const x = f.value(500, 54, T`words $x_0, x_1, \dots$`, "encrypted");
  f.arrow(k.right, x.left);
  // The polynomial and its noisy points.
  const X = (a) => 220 + 82 * a, Y = (a) => 292 - 17 * a * a - 14 * a;
  const poly = f.text(220, 132, T`$V(X) = \rho + x_0X + x_1X^2$, with $\rho$ uniform`, { size: 16, anchor: "middle" });
  f.arrow(x.bottom, [poly.r + 6, poly.cy], { via: [[x.cx, poly.cy]] });
  const pts = []; for (let a = -2.2; a <= 2.21; a += 0.1) pts.push([X(a), Y(a)]);
  f.poly(pts, { stroke: "shared", sw: 1.8, open: true });
  const jitter = { 0: -7, 1: 6, 2: -5 };
  for (let a = -2; a <= 2; a++) {
    const on = a in jitter;
    if (on) { f.line([X(a), Y(a) - 14], [X(a), Y(a) + 14], { stroke: "public", sw: 7, opacity: 0.3 }); f.circle(X(a), Y(a) + jitter[a], 5, { fill: "public", stroke: "bg", sw: 1.4, layer: "top" }); }
    f.party(X(a), 346, String(a).replace("-", "\u2212"), { corrupt: a === 1, idle: !on });
  }
  f.note(X(0) + 34, Y(0) - 40, "a point and its noise", { anchor: "end" });
  f.brace([X(0) - 14, 372], [X(1) - 3, 372], "window");
  f.brace([X(1) + 3, 372], [X(2) + 14, 372], "window");
  const w = f.value(X(1), 452, T`$x_0, x_1 \bmod p_0$`, "public");
  f.arrow([X(0.4), 409], [X(0.4), w.t]); f.arrow([X(1.6), 409], [X(1.6), w.t]);
  // Tokens.
  const t = f.value(530, 214, T`$T$ tokens`, "secret");
  f.note(530, 184, "32 bytes per approval", { anchor: "middle" });
  const wk = f.value(530, 300, T`$\mathsf{wk}$`, "public");
  f.arrow(t.bottom, wk.top);
  const u = f.step(530, 382, "unwrap");
  f.arrow(wk.bottom, u.top);
  f.arrow(w.right, [u.l + 14, u.b], { via: [[u.l + 14, w.cy]] });
  const out = f.value(570, 452, T`$\mathsf{sig}$`, "stock");
  f.arrow([u.r - 12, u.b], [u.r - 12, out.t]);
});
