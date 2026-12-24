import { figure, SIZE } from "./kit.mjs";
// A token's columns in the protocol (top) and in the proof (bottom), for one row of the gadget.
export default figure({ alt: "In the protocol, hashed digits pick a combination of a token's narrow columns, so each request gives another commitment, which the signer can open. In the proof, a gadget hidden under the columns lets programmed digits move the commitment to any target modulo q." }, (f) => {
  const L = 20, W = 600;
  const token = (y, gadget) => {
    const d = f.value(66, y, "$\\mathbf{D}$", "public", { w: 70, h: 58 });
    f.text(116, y, "$+$", { anchor: "middle" });
    const x0 = 136, cw = 15, n = 12, t = f.tone("public"), s = f.tone("secret");
    for (let i = 0; i < n; i++) {
      f.rect(x0 + i * (cw + 3), y - 29, cw, 58, { fill: t.fill, stroke: t.line, sw: 1.1, r: 3 });
      if (gadget) { const row = Math.floor(i / 2), h = i % 2 ? 8 : 4; f.rect(x0 + i * (cw + 3) + 2, y - 26 + row * 9 + (8 - h) / 2, cw - 4, h, { fill: "ink", r: 1 }); }
    }
    const xe = x0 + n * (cw + 3);
    f.text(xe + 8, y, "$\\cdot$", { anchor: "middle" });
    const u = f.value(xe + 52, y, "$\\mathbf{u}$", "public", { w: 58, h: 58 });
    return { d, u, x0, xe };
  };
  const line = (y) => { f.line([L + 26, y], [L + W - 26, y], { stroke: "ink2" }); f.text(L + 8, y, "$0$", { anchor: "middle", size: SIZE.small, color: "ink2" }); f.text(L + W - 8, y, "$q$", { anchor: "middle", size: SIZE.small, color: "ink2" }); };

  f.panel(8, 10, 624, 222);
  f.head(L, 32, "the protocol");
  const a = token(92, false);
  f.brace([a.x0, 126], [a.xe - 3, 126], "$\\mathbf{E} = \\bar{\\mathbf{A}}\\mathbf{R}$");
  const h = f.step(552, 92, "hash of the request", { size: SIZE.small, w: 128 });
  f.arrow(h.left, a.u.right);
  line(204);
  f.note(L + W - 6, 164, "each request, another point", { anchor: "end" });
  for (const x of [84, 131, 190, 243, 305, 352, 418, 466, 521, 570]) f.circle(x, 204, 4.5, { fill: "public", stroke: "bg", sw: 1.2, layer: "top" });

  f.panel(8, 244, 624, 250);
  f.head(L, 266, "the proof");
  const b = token(326, true);
  f.brace([b.x0, 360], [b.xe - 3, 360], "$\\mathbf{E} = \\bar{\\mathbf{A}}\\mathbf{R} + \\mathbf{G}$");
  const p = f.step(552, 326, "programmed", { size: SIZE.small, w: 128, tone: "stock", weight: 600 });
  f.arrow(p.left, b.u.right);
  const y = 452, x0 = L + 26, step = (W - 52) / 18;
  line(y);
  for (let i = 0; i <= 18; i++) f.line([x0 + i * step, y - 6], [x0 + i * step, y + 6], { stroke: "ink3", sw: 1 });
  const from = x0 + 2 * step, mid = x0 + 11 * step, to = x0 + 14 * step;
  f.circle(from, y, 5.5, { fill: "public", stroke: "bg", sw: 1.2, layer: "top" });
  f.text(from, y + 12, "$\\mathbf{D}$", { anchor: "middle", v: "top", size: SIZE.small });
  f.arrow([from, y - 4], [mid, y - 4], { bend: -0.13, color: "ink", sw: 1.8 });
  f.arrow([mid, y - 4], [to, y - 4], { bend: -0.3, color: "ink", sw: 1.8 });
  f.rect(to - 16, y - 7, 40, 14, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.2, r: 7 });
  f.circle(to + 7, y, 5.5, { fill: "ink", stroke: "bg", sw: 1.2, layer: "top" });
  f.text(to + 7, y + 12, "target, within the noise", { anchor: "middle", v: "top", size: SIZE.small });
  f.note(L + W - 6, 398, "two digits reach any multiple of $\\Gamma$", { anchor: "end" });
});
