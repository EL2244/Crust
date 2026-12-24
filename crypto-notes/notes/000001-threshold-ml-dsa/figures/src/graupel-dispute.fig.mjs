import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A dispute on one message of party i. The message is a share, noise and pads. Share and noise were committed before the attempt. Random bit vectors project each part to a masked sum. Three tests follow: the sums fit the message, a proof ties the first sum to the commitments, and partners give equal sums for their common pad. A failed fit or proof names party i, and unequal pad sums mark the pair." }, (f) => {
  const A = 92, B = 256, C = 372, D = 542, V = (B + C) / 2, y1 = 92, y2 = 232, y3 = 352, y4 = 452;
  f.panel(192, 20, 246, 110, { tone: "secret", opacity: 0.45 });
  f.text(V, 40, "committed before the attempt", { size: 15, anchor: "middle", tone: "secret" });
  const m = f.value(A, y1, "message", "public"), sh = f.value(B, y1, "share", "secret"), no = f.value(C, y1, "noise", "secret");
  const pd = f.value(D, y1, T`$\sum_j \pm\mathsf{pad}_{ij}$`, "secret");
  f.text((m.r + 192) / 2, y1, "$=$", { anchor: "middle" }); f.text((sh.r + no.l) / 2, y1, "$+$", { anchor: "middle" }); f.text((438 + pd.l) / 2, y1, "$+$", { anchor: "middle" });

  const pm = f.value(A, y2, T`$\langle\varrho, \text{message}\rangle$`, "public"), v = f.value(V, y2, "$V_i$", "public", { w: 104 }), uu = f.value(D, y2, T`$\sum_j \pm U_{ij}$`, "public");
  const funnel = (l, r, top, to, tone) => f.poly([[l, top], [r, top], [to.cx + 13, to.t - 5], [to.cx - 13, to.t - 5]], { fill: tone, sw: 0, opacity: 0.14, layer: "back" });
  funnel(m.l, m.r, m.b + 5, pm, "public"); funnel(sh.l, no.r, 134, v, "secret"); funnel(pd.l, pd.r, pd.b + 5, uu, "secret");
  f.text(A, 136, T`$\langle\varrho, \cdot\rangle$`, { anchor: "middle", size: 15 });
  f.text(V, 156, T`$\langle\varrho, \cdot\rangle$ + mask`, { anchor: "middle", size: 15 });
  f.text(D, 136, T`$\langle\varrho, \cdot\rangle$ + mask`, { anchor: "middle", size: 15 });
  f.text((pm.r + v.l) / 2, y2, T`$\approx$`, { anchor: "middle", size: 21 }); f.text((426 + uu.l) / 2, y2, "$+$", { anchor: "middle" });

  const F = 124, g1 = f.gate(F, y3, "sums fit?", { size: 15 }), g2 = f.gate(V + 6, y3, "proof holds?", { size: 15 }), g3 = f.gate(D, y3, "$U_{ij} = U_{ji}$?", { size: 15 });
  f.arrow([(pm.r + v.l) / 2, y2 + 16], g1.top, { via: [[(pm.r + v.l) / 2, 296], [F, 296]] });
  f.arrow([V + 6, v.b], g2.top); f.arrow(uu.bottom, g3.top);

  f.arrow(g2.right, [426, 132], { via: [[426, y3]], dash: true, tone: "secret" });
  f.note(20, 20, T`$\varrho$: 33 random bit vectors, opened late`, { v: "top", width: 160 });
  const N = (F + V + 6) / 2, p = f.party(N, y4, "$i$", { corrupt: true, label: "named" });
  f.arrow(g1.bottom, p.left, { via: [[F, y4]], label: "no", side: "left" }); f.arrow(g2.bottom, p.right, { via: [[V + 6, y4]], label: "no", side: "right" });
  const a = f.party(D - 30, y4, "$i$"), b = f.party(D + 30, y4, "$j$");
  f.rect(a.l - 8, a.t - 8, b.r - a.l + 16, a.h + 16, { stroke: "ink", dash: "4 3", r: 24 });
  f.text(D, y4 + 32, "marked: one lied", { size: 15, anchor: "middle", v: "top", color: "ink2" });
  f.arrow(g3.bottom, [D, a.t - 8], { label: "no", side: "right" });
});
