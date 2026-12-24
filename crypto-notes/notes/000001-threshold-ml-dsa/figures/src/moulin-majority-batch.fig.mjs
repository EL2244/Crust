import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The life of a batch: sixteen rounds with no key, the commit point in the seventeenth, two rounds in which the key enters under a mask, and six rounds after the message." }, (f) => {
  const cx = 215, w = 300, h = 40;
  f.panel(20, 14, 600, 176);
  const col = (y, s, o = {}) => f.step(cx, y, s, { w, h, size: 15, ...o });
  const a = col(46, "deal random sharings", { tone: "shared" });
  const b = col(102, "multiply, round, open unchecked", { hard: O.short });
  const c = col(158, "check all products at once", { tone: "shared" });
  f.arrow(a.bottom, b.top, { gap: 1 }); f.arrow(b.bottom, c.top, { gap: 1 });
  f.text(42, 102, "17 rounds", { rotate: -90, anchor: "middle", size: 14, color: "ink2" });
  f.text(392, 80, "**no key here**", { size: 15 });
  f.note(392, 96, "a failure: disclose all randomness, replay, find the cheater", { width: 215, v: "top" });
  f.line([20, 212], [620, 212], { stroke: "ink", sw: 4 });
  f.text(392, 212, "**commit point:** erase, echo", { size: 15, halo: true });
  const d = col(256, T`open $\mathbf{s} - \hat{\mathbf{s}}$`, { tone: "public" });
  f.arrow(c.bottom, d.top, { gap: 1 });
  const k = f.value(480, 256, T`key $[\mathbf{s}]$`, "shared", { size: 15 });
  f.arrow(k.left, d.right);
  f.text(42, 256, "2", { anchor: "middle", size: 14, color: "ink2" });
  f.line([20, 298], [620, 298], { stroke: "ink", sw: 2, dash: "1 6" });
  f.text(392, 298, T`**message** $\mu$ **arrives**`, { size: 15, halo: true });
  const rows = [["agree (echo)", "plain", "1"], [T`open $\mathbf{w}$, hash to $c$`, "public", "2"], [T`open $v = \theta + E + r$`, "public", "1"], [T`open $b$`, "public", "1"], [T`send shares of $\mathbf{z}$`, "public", "1"]];
  let prev = d, y = 340;
  rows.forEach(([s, tone, n], i) => {
    const e = i === 3 ? f.gate(cx, y, s, { w, h, size: 15, tone: "public" }) : col(y, s, tone === "plain" ? {} : { tone });
    f.arrow(prev.bottom, e.top, { gap: 1, ...(i === 4 ? { label: "$b = 1$", side: "right", size: 14 } : {}) });
    f.text(42, y, n, { anchor: "middle", size: 14, color: "ink2" });
    if (i === 3) f.badge(e.r - 11, e.t, O.reject);
    prev = e; y += i === 3 ? 66 : 56;
  });
  f.text(392, 404, "**linear steps alone**", { size: 15 });
  f.note(392, 420, "a failure: disclose nothing, decode the shares, find the point off the curve", { width: 215, v: "top" });
});
