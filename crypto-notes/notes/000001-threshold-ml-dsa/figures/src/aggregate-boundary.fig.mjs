import { figure, OBSTACLE as O, SIZE } from "./kit.mjs";

// One signature's check, three times, with the part that the proof covers.
export default figure({ alt: "ML-DSA verification three times, with the part that a proof covers: nothing for a list, the ring equations for a half-aggregate, and SHAKE too for a full aggregate. The verifier gets 3,309 bytes, 768 bytes or nothing for each signer." }, (f) => {
  const cols = [{ x: 112, head: "list", cut: 0, out: "3,309 B" }, { x: 320, head: "half-aggregate", cut: 1, out: "768 B" }, { x: 528, head: "SHAKE inside", cut: 2, out: "nothing" }];
  for (const c of cols) {
    f.head(c.x, 26, c.head, { anchor: "middle" });
    const inside = (k) => c.cut >= k;
    const z = f.value(c.x, 92, "$\\mathbf{z}, \\mathbf{h}$", inside(1) ? "stock" : "public", { w: 116 });
    const ring = f.step(c.x, 160, "ring equations", { size: SIZE.small, w: 140 });
    const w = f.value(c.x, 232, "$\\mathbf{w}_1$", inside(2) ? "stock" : "public", { w: 88, sw: c.cut === 1 ? 2.4 : 1.3 });
    const h = f.step(c.x, 304, "SHAKE", { size: SIZE.small, w: 140, hard: O.hash });
    const t = f.gate(c.x, 372, "same $c$?", { size: SIZE.small, w: 130 });
    f.arrow(z.bottom, ring.top); f.arrow(ring.bottom, w.top); f.arrow(w.bottom, h.top); f.arrow(h.bottom, t.top);
    if (c.cut) { const b = c.cut === 1 ? 196 : 404; f.rect(c.x - 92, 48, 184, b - 48, { fill: "panel", stroke: "stock", sw: 2, r: 12, layer: "back", dash: "7 4" }); f.note(c.x - 82, 60, "proof", { size: SIZE.min, weight: 600 }); }
    f.text(c.x, 436, c.out, { size: SIZE.title, weight: 700, anchor: "middle", tone: c.cut === 2 ? "stock" : "public" });
  }
  f.line([20, 414], [620, 414], { stroke: "rule", sw: 1 });
  f.note(320, 464, "sent to the verifier for each signer", { anchor: "middle" });
});
