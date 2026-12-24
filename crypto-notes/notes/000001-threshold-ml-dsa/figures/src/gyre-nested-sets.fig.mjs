import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two sample spaces drawn to scale. On the left are the draws of one attempt, of which 18.5% are accepted. On the right, 3.49 times larger, are standard passes with masks; 19.5% sign, and 27% of those fit. The accepted region and the region that signs and fits have the same area and are joined one to one." }, (f) => {
  const u = 150, k = Math.sqrt(3.492), acc = u * Math.sqrt(0.185), sig = u * Math.sqrt(0.1946 * 3.492), base = 356;
  const L = f.rect(28, base - u, u, u, { fill: "panel", stroke: "ink3", r: 4 }), R = f.rect(612 - u * k, base - u * k, u * k, u * k, { fill: "panel", stroke: "ink3", r: 4 });
  f.text(L.cx, L.t - 10, T`one attempt:`+"\n"+T`$(\xi, \mathbf{m}, \mathbf{m}', \mathbf{u})$`, { anchor: "middle", v: "bottom", size: 15, weight: 600 });
  f.text(R.cx, R.t - 10, "one standard pass, with masks:\n3.49 times larger", { anchor: "middle", v: "bottom", size: 15, weight: 600, width: 280 });
  const a = f.rect(L.r - acc - 14, L.b - acc - 14, acc, acc, { fill: "public", r: 3 });
  const s = f.rect(R.l + 14, R.b - sig - 14, sig, sig, { fill: f.tone("stock").fill, stroke: "stock", sw: 1.5, r: 3 });
  const b = f.rect(s.l, s.b - acc, acc, acc, { fill: "public", r: 3 });
  f.text(L.cx, L.t + 34, "rejected", { anchor: "middle", size: 15, color: "ink2" });
  f.text(R.cx + 30, R.t + 60, "the standard signer rejects", { anchor: "middle", size: 15, color: "ink2" });
  f.text(s.cx, s.t + 24, "signs: 19.5%", { anchor: "middle", size: 15 });
  f.arrow(a.right, b.left, { both: true, tone: "public", sw: 2.2, label: "one to one", labelTone: "public" });
  f.note(a.cx, base + 10, "accepted: 18.5%", { anchor: "middle", v: "top", tone: "public", weight: 600 });
  f.note(b.l, base + 10, "signs and fits: 27% of signatures", { v: "top", tone: "public", weight: 600 });
});
