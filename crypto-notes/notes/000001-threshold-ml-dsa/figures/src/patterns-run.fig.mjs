import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One signing run on a time line, cut by the commit point at which the key enters." }, (f) => {
  const y = 136, h = 50, cp = 320, w = 72;
  f.panel(14, 58, cp - 22, 116, { tone: "public" }); f.panel(cp + 8, 58, 626 - cp - 8, 116, { tone: "shared" });
  f.text(26, 82, "**8** on failure: open all, and replay", { size: 15, tone: "public" }); f.text(614, 82, "**8** on failure: decode or prove", { size: 15, tone: "shared", anchor: "end" });
  const a = f.step(64, y, "fix values", { w, h, size: 15 }), b = f.step(160, y, "toss a coin", { w, h, size: 15 }), c = f.gate(258, y, "check", { w: 78, h, size: 15 });
  const d = f.step(380, y, T`open $\mathbf{w}$`, { w, h, size: 15 }), e = f.gate(478, y, "verdict", { w: 82, h, size: 15 }), g = f.step(576, y, T`release $\mathbf{z}$`, { w, h, size: 15 });
  f.arrow(a.right, b.left); f.arrow(b.right, c.left); f.arrow(c.right, d.left); f.arrow(d.right, e.left); f.arrow(e.right, g.left);
  f.line([cp, 42], [cp, 190], { stroke: "ink", sw: 2.4, dash: "1 6" });
  f.text(cp, 24, T`**commit point:** the key enters, as $\mathbf{s}$ less a mask (**1**)`, { size: 15, anchor: "middle" });
  f.brace([a.l, 182], [c.r, 182], "**6** fix first, toss after: one combination checks all", { width: 230 });
  f.brace([d.cx, 182], [g.cx, 182], "**16** the verdict is unseen, so signed can mean released", { width: 230 });
});
