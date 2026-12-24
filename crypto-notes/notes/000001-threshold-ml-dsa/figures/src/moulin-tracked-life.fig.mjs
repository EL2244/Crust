import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A batch runs 17 rounds on a random mask in place of the key. If it fails there, parties reveal their seeds and the coordinator replays them. After the commit round the key enters in one proved message, and each later failure is settled by proofs on committed shares." }, (f) => {
  const cx = 300, top = 14, bot = 346;
  f.panel(20, top + 26, cx - 30, bot - top - 26);
  f.panel(cx + 10, top + 26, 620 - cx - 10, bot - top - 26);
  f.line([cx, top + 26], [cx, bot], { stroke: "ink", sw: 4 });
  f.text(cx, top, "commit round", { weight: 700, anchor: "middle", v: "top" });
  const a = f.step(155, 86, T`nonces and MACs on a mask $\mathbf{r}$`, { w: 230, tone: "shared" });
  f.note(155, 132, "17 rounds, no key", { anchor: "middle" });
  const k = f.step(466, 86, T`open $\mathbf{s} - \mathbf{r}$, with proofs`, { w: 270, tone: "public" });
  f.arrow(a.right, k.left);
  const r = [T`$\mathbf{w}$`, "$v$", T`labels, $\mathbf{z}$`].map((s, i) => f.value([362, 446, 548][i], 160, s, i === 2 ? "encrypted" : "public", { size: SIZE.small }));
  f.arrow([r[0].cx, k.b], r[0].top); f.arrow(r[0].right, r[1].left); f.arrow(r[1].right, r[2].left);
  const e = f.step(155, 260, "**reveal** seeds and **replay**", { w: 230, dash: "5 4" });
  const p = f.step(466, 260, "**prove** on committed shares", { w: 270, dash: "5 4" });
  f.arrow([155, 148], e.top, { dash: true, label: "a check fails", side: "right" });
  f.arrow(r[2].bottom, [r[2].cx, p.t], { dash: true, label: "false labels or response", side: "left" });
  f.note(155, 312, "opened values never meet the key", { anchor: "middle" });
  f.note(466, 312, "nothing opens", { anchor: "middle" });
});
