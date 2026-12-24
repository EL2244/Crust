import { figure, OBSTACLE as O, SIZE } from "./kit.mjs";

// One signature's check with the hash left to the verifier: Falcon hashes before the algebra, ML-DSA after it.
export default figure({ alt: "Falcon hashes a salt and the message to a target that the proof takes in, so 40 bytes travel. In ML-DSA the proved equations give w1, which is hashed to the challenge that enters the same equations, so 768 bytes travel." }, (f) => {
  const proof = (x, y, w, h) => { f.rect(x, y, w, h, { fill: "panel", stroke: "stock", sw: 2, r: 12, layer: "back", dash: "7 4" }); f.note(x + 10, y + 14, "proof", { size: SIZE.min, weight: 600 }); };
  const S = { size: SIZE.small };

  { const x = 160;
    f.head(x, 26, "Falcon: hash, then algebra", { anchor: "middle" });
    const salt = f.value(x - 62, 84, "salt", "public", { w: 92, sw: 2.4 }), m = f.value(x + 58, 84, "message", "public", { w: 116 });
    const h = f.step(x, 152, "SHAKE", { ...S, w: 150, hard: O.hash }), t = f.value(x, 218, "target", "public", { w: 104 });
    proof(x - 110, 256, 220, 152);
    const eq = f.step(x, 304, "ring equation", { ...S, w: 150 }), s = f.value(x, 374, "short vector", "stock", { w: 130 });
    f.arrow(salt.bottom, [x - 40, h.t]); f.arrow(m.bottom, [x + 40, h.t]); f.arrow(h.bottom, t.top); f.arrow(t.bottom, eq.top); f.arrow(s.top, eq.bottom);
    f.text(x, 446, "40 B", { size: SIZE.title, weight: 700, anchor: "middle", tone: "public" }); }

  { const x = 484;
    f.head(x - 8, 26, "ML-DSA: algebra, then hash", { anchor: "middle" });
    proof(x - 110, 50, 220, 152);
    const z = f.value(x, 92, "$\\mathbf{z}, \\mathbf{h}$", "stock", { w: 104 }), eq = f.step(x, 162, "ring equations", { ...S, w: 150 });
    const w = f.value(x - 34, 244, "$\\mathbf{w}_1$", "public", { w: 84, sw: 2.4 }), m = f.value(x + 66, 244, "$\\mu$", "public", { w: 70 });
    const h = f.step(x, 314, "SHAKE", { ...S, w: 150, hard: O.hash }), c = f.value(x, 384, "$c$", "public", { w: 70 });
    f.arrow(z.bottom, eq.top); f.arrow([w.cx, eq.b], w.top); f.arrow(w.bottom, [w.cx, h.t]); f.arrow(m.bottom, [x + 46, h.t]); f.arrow(h.bottom, c.top);
    f.arrow(c.left, eq.left, { via: [[x - 136, c.cy], [x - 136, eq.cy]], tone: "public", sw: 2 });
    f.text(x, 446, "768 B", { size: SIZE.title, weight: 700, anchor: "middle", tone: "public" }); }

  f.line([20, 424], [620, 424], { stroke: "rule", sw: 1 });
  f.note(320, 474, "sent beside the proof for each signature", { anchor: "middle" });
});
