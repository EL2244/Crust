import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Share conversion. Each party draws wide integer masks, uses them modulo P inside the MPC and deals them modulo q. The key less the sum of the masks opens as an integer vector. Adding it to the dealt shares gives shares of the key modulo q." }, (f) => {
  const L = 162, R = 478, s = { size: SIZE.small };
  f.panel(20, 84, 284, 318); f.panel(336, 84, 284, 318);
  f.head(36, 106, "modulo $P$", { size: SIZE.label }); f.head(604, 106, "modulo $q$", { size: SIZE.label, anchor: "end" });
  const m = f.value(320, 40, "wide integer masks $\\mathbf{a}^{(i)}$, deviation $2^{36.9}$", "secret", s);
  const mp = f.value(226, 164, "$[\\mathbf{a}]_P$", "shared"), mq = f.value(424, 164, "$[\\mathbf{a}]_q$", "shared");
  f.arrow([mp.cx, m.b], [mp.cx, mp.t - 6], { tone: "secret" }); f.text(mp.cx + 9, 112, "input", s);
  f.arrow([mq.cx, m.b], [mq.cx, mq.t - 6], { tone: "secret" }); f.text(mq.cx + 9, 112, "deal", s);
  const k = f.value(96, 164, "$[\\mathbf{s}_1]_P$", "shared");
  const d = f.value(L, 258, "$\\mathbf{s}_1 - \\mathbf{a}$", "public");
  f.arrow(k.bottom, [d.l + 30, d.t], { tone: "shared" }); f.arrow(mp.bottom, [d.r - 30, d.t], { tone: "shared" });
  f.note(L, 292, "opens as an integer vector, since the masks sum to under $P/2$", { anchor: "middle", v: "top", width: 250 });
  const z = f.value(R + 4, 258, "$[\\mathbf{s}_1]_q = [\\mathbf{a}]_q + (\\mathbf{s}_1 - \\mathbf{a})$", "shared");
  f.arrow(mq.bottom, [mq.cx, z.t - 6], { tone: "shared" }); f.arrow(d.right, z.left, { tone: "public", sw: 2 });
  f.note(R, 292, "21 random combinations test that both sharings agree", { anchor: "middle", v: "top", width: 250 });
  f.text(L, 374, "serves the rejection test", { ...s, weight: 600, anchor: "middle", tone: "shared" });
  f.text(R, 374, "serves the response: $\\mathbf{y} + c\\mathbf{s}_1$", { ...s, weight: 600, anchor: "middle", tone: "shared" });
});
