import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A tree of views grows from the message. Each returned value extends the view by one step. The true path passes each check and ends in the one signature. A false value starts a side branch whose masks are fresh, and each side branch ends at the next check, before anything opens without a mask." }, (f) => {
  const y0 = 40, X = [72, 205, 320, 435, 562];
  const m = f.value(X[0], y0, T`message $\mu$`, "public");
  const v1 = f.value(X[1], y0, T`$V_1$`, "public");
  const c1 = f.gate(X[2], y0, "check", {});
  const v2 = f.value(X[3], y0, T`$V_2$`, "public");
  const s = f.value(X[4], y0, "signature", "public");
  f.arrow(m.right, v1.left); f.arrow(v1.right, c1.left); f.arrow(c1.right, v2.left); f.arrow(v2.right, s.left);
  f.note(X[4], s.b + 8, "always the same", { anchor: "middle", v: "top" });
  f.note(X[2], c1.b + 8, "passes", { anchor: "middle", v: "top" });
  const yb = y0 + 190;
  const b1 = f.value(X[2], yb, T`$V_1'$`, "public", { dash: "5 3" });
  const x1 = f.gate(X[3], yb, "check", {});
  f.arrow([m.cx, m.b], [b1.l, b1.cy], { via: [[m.cx, b1.cy]], dash: "5 3" });
  f.note(X[0] + 8, yb - 8, "false value", { v: "bottom" });
  f.arrow(b1.right, x1.left, { dash: "5 3" });
  f.note(X[3], x1.b + 8, "fails; nothing opens", { anchor: "middle", v: "top" });
  const yc = y0 + 100;
  const b2 = f.value(X[3], yc, T`$V_2'$`, "public", { dash: "5 3" });
  f.arrow([v1.cx, v1.b], [b2.l, b2.cy], { via: [[v1.cx, b2.cy]], dash: "5 3" });
  f.note(X[1] + 8, yc - 8, "false value", { v: "bottom" });
  f.note(X[3] - 20, b2.b + 8, "fresh masks: a uniform answer", { anchor: "middle", v: "top" });
  const x2 = f.gate(X[4], yc, "check", {});
  f.arrow(b2.right, x2.left, { dash: "5 3" });
  f.note(X[4], x2.b + 8, "fails", { anchor: "middle", v: "top" });
});
