import { figure } from "./kit.mjs";
const T = String.raw;

// The same game, grouped in two ways.
function view(f, y, outside, title) {
  const A = [120, y + 96], R = [330, y + 58], P = [330, y + 134], L = [530, y + 96];
  f.text(20, y + 8, title, { size: 15, weight: 600, v: "top" });
  const adv = f.party(A[0], A[1], T`$\mathcal{A}$`, { corrupt: true, r: 22, size: 17 });
  const inner = outside === "root" ? ["Nilas's parties", "budget"] : ["the root's parties", "shared"], outer = outside === "root" ? ["the root's game", "shared"] : ["Nilas's game", "budget"];
  f.rect(64, y + 34, 366, 128, { stroke: "ink", sw: 2, dash: "6 4", r: 12 });
  const a = f.step(R[0], R[1], inner[0], { tone: inner[1], size: 15, w: 160 }), b = f.step(P[0], P[1], "approvers", { size: 15, w: 160 }), c = f.step(L[0], L[1], outer[0], { tone: outer[1], size: 15, w: 140, h: 64, weight: 600 });
  f.arrow(adv.right, a.left, { both: true }); f.arrow(adv.right, b.left, { both: true });
  f.arrow([430, L[1]], c.left, { both: true, gap: 1 });
}
export default figure({ alt: "The same game drawn twice. With Nilas's parties and the approvers inside the dashed line, the adversary attacks the root, and a certificate that no approver passed is a forgery. With the root's parties inside, it attacks Nilas, and the approvers' record supplies the vouches." }, (f) => {
  view(f, 4, "root", "A certificate that no approver passed forges against the root");
  view(f, 190, "leaf", "Under a passed certificate, a forgery breaks Nilas");
});
