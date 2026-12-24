import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Signatures go into four long inner proofs, each of which states a digest. One short outer proof verifies them. The reduction extracts the digests from the outer proof and decodes one signature." }, (f) => {
  const xs = [70, 174, 278, 382], star = 3, nx = 466, nw = 160, rail = 450;
  const side = (y, head, text) => { const h = f.text(nx, y, head, { size: 16, weight: 600, v: "top" }); f.note(nx, h.b + 2, text, { v: "top", width: nw, size: 14 }); };
  const shift = (i) => (i === star ? -14 : 0);

  // Signatures.
  let victim;
  xs.forEach((x, i) => { for (let k = 0; k < 6; k++) {
    const mine = i === star && k === 4, t = f.tone(mine ? "public" : "stock");
    const b = f.rect(x - 43 + k * 15, 24, 11, 40, { fill: mine ? t.line : t.fill, stroke: t.line, sw: 1.2, r: 2 });
    if (mine) victim = b;
  } });
  side(20, "signers", "standard keys, no interaction");

  // Inner proofs with their digests.
  f.panel(18, 124, 420, 142);
  const inner = xs.map((x) => f.step(x, 164, "", { w: 88, h: 56, size: 15, tone: "stock" }));
  xs.forEach((x) => { f.text(x, 154, "inner", { size: 15, weight: 600, anchor: "middle" }); f.text(x, 175, "1 MB", { size: 15, anchor: "middle" }); });
  const dig = xs.map((x, i) => f.value(x, 230, "$\\mathsf{D}_" + (i + 1) + "$", "encrypted", { size: 16 }));
  xs.forEach((x, i) => { f.arrow([x + shift(i), 68], [x + shift(i), inner[i].t]); f.line([x, inner[i].b], [x, dig[i].t], { stroke: "ink3" }); });
  side(140, "provers", T`hold keys and signatures; proofs under $H_{\mathrm{in}}$`);

  // Outer proof.
  const outer = f.step(228, 358, T`**outer, 78 kB**: runs the inner verifiers and $H_{\mathrm{in}}$`, { w: 412, h: 50, size: 15, tone: "stock" });
  xs.forEach((x, i) => f.arrow([x + shift(i), dig[i].b], [x + shift(i), outer.t]));
  side(328, "aggregator", T`needs no signature; proof under $H_{\mathrm{out}}$`);

  // Verifier.
  const ver = f.gate(228, 452, "check", { size: 16 });
  f.arrow(outer.bottom, ver.top);
  side(430, "verifier", T`holds $\mathsf{id}$ and the messages`);

  // The reduction's way back.
  const o = { tone: "public", sw: 2.25, dash: true }, w = { size: 15, weight: 600, tone: "public" };
  f.arrow([xs[star] + 14, outer.t], [xs[star] + 14, dig[star].b], o);
  f.text(xs[star] + 26, 296, T`1  extract: read queries to $H_{\mathrm{out}}$`, w);
  f.arrow(dig[star].right, victim.bottom, { ...o, via: [[rail, dig[star].cy], [rail, 100], [victim.cx, 100]] });
  f.text(nx, 102, "2  decode: trapdoor", w);
});
