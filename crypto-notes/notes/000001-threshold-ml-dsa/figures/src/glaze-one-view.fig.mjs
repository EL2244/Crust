import { figure } from "./kit.mjs";
export default figure({ alt: "A cheater binds one direction toward the honest party A and another toward the honest party B. The answers of A and B share a mask, so nothing opens unless A answers, and the reduction reads the cheater only in the view of A." }, (f) => {
  f.panel(218, 16, 406, 126);
  f.note(612, 34, "the reduction reads this view", { anchor: "end" });
  const c = f.party(60, 170, "", { corrupt: true, r: 24, label: "cheater" });
  const a = f.party(290, 84, "A", { r: 22 }), b = f.party(290, 256, "B", { r: 22 });
  f.arrow([84, 156], [266, 92], { tone: "secret", sw: 2 });
  f.arrow([84, 184], [266, 248], { tone: "secret", sw: 2, dash: true });
  f.text(150, 100, "proof on $\\mathbf{a}$", { anchor: "middle", tone: "secret", size: 15, weight: 600 });
  f.text(150, 244, "proof on $\\mathbf{a}'$", { anchor: "middle", tone: "secret", size: 15, weight: 600 });
  f.note(290, 122, "checks with $\\Delta_A$", { anchor: "middle" });
  f.note(290, 296, "checks with $\\Delta_B$", { anchor: "middle" });
  const za = f.value(432, 84, "answer $+$ mask", "secret"), zb = f.value(432, 256, "answer $-$ mask", "secret");
  f.arrow(a.right, za.left); f.arrow(b.right, zb.left);
  const g = f.gate(552, 184, "sum opens");
  f.arrow(za.right, g.top, { via: [[g.cx, 84]] }); f.arrow(zb.right, g.bottom, { via: [[g.cx, 256]] });
  f.note(418, 184, "only with both", { anchor: "middle" });
});
