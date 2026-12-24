import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The life of a batch. Parties greet, deal, multiply and check, with no key. Then each party either commits or votes to disclose, and never both. A committed batch is used: one echo of the message and three robust openings give a signature. A disclosed batch shows its seeds to the coordinator, which names a cheater by a missing or false seed, or else by a replay, and starts again without it." }, (f) => {
  const cx = 200, w = 300, h = 38, col = (y, s, o = {}) => f.step(cx, y, s, { w, h, size: 15, ...o });
  f.panel(20, 14, 600, 214);
  const a = col(44, "fresh keys, deal, test degrees", { tone: "shared" });
  const b = col(96, "ten rounds of products, unchecked", { hard: O.rounding });
  const c = col(148, "join all values in one inner product", { tone: "shared" });
  const d = col(200, "echo the transcript, open the check", { tone: "shared" });
  for (const [p, q] of [[a, b], [b, c], [c, d]]) f.arrow(p.bottom, q.top, { gap: 1 });
  f.text(378, 44, "**no key, no message**", { size: 15 });
  f.note(378, 62, "a lie can cost the batch", { width: 230, v: "top" });
  const l = f.gate(cx, 272, "**commit:** erase seeds", { w: 230, h, size: 15 });
  const v = f.gate(490, 272, "**disclose:** show seeds", { w: 240, h, size: 15 });
  f.arrow(d.bottom, l.top, { gap: 1, label: "passes", side: "left", size: 14 });
  f.arrow(d.right, v.top, { via: [[490, 200]], label: "fails", side: "right", size: 14 });
  const r = f.step(490, 340, "identify a cheater by seed or replay, start again", { w: 240, size: 15 });
  f.arrow(v.bottom, r.top, { gap: 1 });
  f.note(490, 392, T`each way needs $T$ of at most $T + f$ members, so no batch ends both ways`, { width: 236, anchor: "middle", v: "top" });
  f.line([20, 318], [352, 318], { stroke: "ink", sw: 2, dash: "1 6" });
  f.text(36, 318, "**message**", { size: 14, halo: true });
  const rows = [["echo the message", {}], [T`open $\mathbf{E}$, hash $\mathbf{w}_1$ to $c$`, { tone: "public" }], [T`open $\psi$ and $\psi'$, test`, { tone: "public", hard: O.reject }], [T`open $\mathbf{m}$ on a pass`, { tone: "public" }]];
  let prev = l, y = 362; const bx = [];
  for (const [s, o] of rows) { const e = col(y, s, { ...o, w: 250 }); f.arrow(prev.bottom, e.top, { gap: 1 }); bx.push(e); prev = e; y += 52; }
  f.arrow(bx[2].left, bx[1].left, { via: [[46, bx[2].cy], [46, bx[1].cy]], dash: true });
  f.note(340, bx[3].cy - 26, "false shares are dropped", { width: 270, v: "top" });
});
