import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One session: join, deal, repair, multiply, and then sign or reshare. Three of the five log entries shown let the session go on only through a gate of T echoes." }, (f) => {
  const cx = 225, w = 290, h = 38, lx = 540;
  f.panel(470, 14, 140, 510);
  f.head(lx, 34, "the log", { anchor: "middle", size: 15 });
  const col = (y, s, o = {}) => f.step(cx, y, s, { w, h, size: 15, ...o });
  const entry = (y, s) => f.value(lx, y, s, "public", { size: 14, w: 100 });
  const gate = (y, from, to, s) => {
    const g = f.step(cx, y, "$T$ echoes", { w: 96, h: 26, size: 14, tone: "public" });
    f.arrow(from.bottom, g.top, { gap: 0, head: false }); f.arrow(g.bottom, to.top, { gap: 1 });
    f.arrow(entry(y, s).left, g.right, { dash: true });
  };
  const a = col(70, "join under a listed life");
  const b = col(126, "deal the share and random values", { tone: "shared" });
  const c = col(212, "repair a cheated member", { tone: "shared", dash: "5 4" });
  const d = col(268, "multiply, or fall back to proofs", { tone: "shared", hard: true });
  const e = col(354, T`sign: open $\mathbf{w}_1$, $\psi$, $\psi'$, then $\mathbf{m}$`, { tone: "public" });
  const g = col(410, "reshare: give the new shares", { tone: "shared" });
  const z = col(496, "open the commitments", { tone: "public" });
  f.arrow(entry(70, "OPEN").left, a.right, { dash: true });
  f.arrow(a.bottom, b.top, { gap: 1 }); f.arrow(c.bottom, d.top, { gap: 1 });
  gate(168, b, c, "DEAL"); gate(310, d, e, "MSG"); gate(452, g, z, "FIX");
  f.arrow(d.left, g.left, { via: [[42, 268], [42, 410]] });
  f.text(42, 340, "or", { anchor: "middle", size: 14, halo: true });
  f.arrow(z.right, entry(496, "CERT").left);
});
