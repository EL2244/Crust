import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Six online rounds beside three. The echo becomes masks that cancel on one view, the check of the commitment becomes private verdicts, and the opening of the accept bit becomes a cover on the response." }, (f) => {
  const lx = 110, rx = 508, w = 168, rw = 220, h = 40, y = (k) => 66 + 62 * k;
  f.text(lx, 18, "six rounds", { weight: 600, anchor: "middle", size: 14, width: 200 });
  f.text(rx, 18, "three rounds", { weight: 600, anchor: "middle", size: 14, width: 220 });
  const left = [["agree (echo)", null], [T`open $\mathbf{w}$: shares`, "public"], [T`open $\mathbf{w}$: check`, null], [T`open $v$`, "public"], [T`open $b$`, null], [T`shares of $\mathbf{z}$ if $b = 1$`, "public"]]
    .map(([s, tone], k) => f.step(lx, y(k), s, { w, h, size: 14, tone: tone ?? undefined }));
  const right = [T`sum of $\mathbf{w}$`, T`sum of $v$; verdicts $a_j\delta_w$`, T`sum of $\mathbf{z} + \mathbf{a}\delta$`]
    .map((s, k) => f.step(rx, y(2 * k + 1), s, { w: rw, h, size: 14, tone: "public" }));
  left.forEach((b, k) => f.text(8, y(k), String(k + 1), { size: 14, color: "ink2", weight: 600 }));
  right.forEach((b, k) => f.text(626, y(2 * k + 1), String(k + 1), { size: 14, color: "ink2", weight: 600 }));
  const by = ["masks cancel on one view", "private verdicts", "a cover"];
  right.forEach((r, k) => {
    f.arrow(left[2 * k + 1].right, r.left, { color: "ink3" });
    f.arrow(left[2 * k].right, r.top, { via: [[rx, y(2 * k)]], dash: "5 4", tone: "shared" });
    f.text(346, y(2 * k) - 13, by[k], { size: 14, anchor: "middle", tone: "shared", weight: 600 });
  });
  f.legend(20, y(5) + 40, 600, [["public", "an opening that stays"]]);
});
