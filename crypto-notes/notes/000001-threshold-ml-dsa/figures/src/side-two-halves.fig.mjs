import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The server sends one request to three holders. Each derives the same nonce from the shared seed and the request, computes the same encrypted payload, and sends a different slice of it. Any two slices give the payload back, and the server adds its own response." }, (f) => {
  const xs = [128, 320, 512], top = 150, w = 150, cell = w / 3;
  f.text(24, 34, "server", { weight: 600 });
  const a = f.value(320, 34, T`half $\mathbf{s}^O$, nonce $\bar{\mathbf{y}}^O$`, "secret");
  const r = f.value(320, 96, T`request: message, $\mathbf{w}^O$`, "public");
  f.arrow(a.bottom, r.top);
  xs.forEach((x, i) => {
    f.panel(x - 88, top, 176, 168);
    f.text(x, top + 20, "holder " + (i + 1), { anchor: "middle", weight: 600 });
    f.arrow([320 + (i - 1) * 70, r.b], [x, top], { tone: "public" });
    f.value(x, top + 58, T`half $\mathbf{s}^H$, seed`, "secret", { size: 14 });
    f.text(x, top + 96, "same nonce, same test", { anchor: "middle", size: 14 });
    for (let k = 0; k < 3; k++)
      f.rect(x - w / 2 + k * cell, top + 118, cell, 30, { fill: k === i ? f.tone("encrypted").fill : "bg", stroke: k === i ? "encrypted" : "ink3", sw: k === i ? 2 : 1, r: 2, dash: k === i ? undefined : "3 3" });
    f.sign(x - w / 2 + (i + 0.5) * cell, top + 133, "encrypted");
  });
  const y = top + 236, p = f.value(320, y, T`payload: $c$, $\mathbf{z}^H$`, "public");
  f.arrow([xs[0] - cell, top + 148], p.left, { tone: "encrypted", via: [[xs[0] - cell, y]] });
  f.arrow([xs[1], top + 148], p.top, { tone: "encrypted" });
  f.arrow([xs[2] + cell, top + 148], p.right, { tone: "encrypted", dash: true, via: [[xs[2] + cell, y]] });
  f.text(92, y - 34, "slice, share, tag", { size: 14 });
  f.text(548, y - 34, "not needed", { size: 14, anchor: "end" });
  const s = f.value(320, y + 64, T`own test, then $\mathbf{z} = \mathbf{z}^O + \mathbf{z}^H$`, "public");
  f.arrow(p.bottom, s.top);
  f.text(24, y + 64, "server", { weight: 600 });
});
