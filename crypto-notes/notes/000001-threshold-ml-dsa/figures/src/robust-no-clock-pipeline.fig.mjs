import { figure } from "./kit.mjs";

export default figure({ alt: "Three open blocks at seven parties with two corrupt. Two slow parties each hold one block, and the five free parties answer the next round of the third. When a slow party answers, its block moves again." }, (f) => {
  const top = 44, gap = 38, px = 60;
  const P = [];
  for (let i = 0; i < 7; i++) P.push(f.party(px, top + i * gap, String(i + 1), i >= 5 ? { idle: true } : {}));
  f.note(px + 24, P[5].cy + gap / 2, "slow or silent", { v: "middle" });
  const fb = f.brace([px + 24, P[0].t], [px + 24, P[4].b], "free");
  const x0 = 250, w = 54, g = 8, rows = [["block A", 3, "waits for party 6"], ["block B", 1, "waits for party 7"], ["block C", 4, null]];
  const ys = [];
  rows.forEach(([name, done, note], k) => {
    const y = top - 14 + k * 88; ys.push(y + 16);
    f.head(x0, y, name, { v: "middle" });
    const ry = y + 16;
    for (let r = 0; r < 6; r++) {
      const x = x0 + r * (w + g), state = r < done ? "done" : r === done ? "now" : "later", live = k === 2;
      f.rect(x, ry, w, 26, { fill: state === "done" ? "public" : state === "now" && live ? "shared" : "none",
        stroke: state === "later" ? "ink3" : state === "now" ? (live ? "shared" : "ink") : "public", sw: state === "now" ? 2 : undefined,
        dash: state === "later" ? "4 3" : state === "now" && !live ? "5 3" : undefined, opacity: state === "done" ? 0.4 : undefined });
      if (state === "now" && note) f.note(x + w / 2, ry + 34, note, { anchor: "middle", v: "top" });
    }
  });
  const cx = x0 + 4 * (w + g) + w / 2, low = ys[2] + 26 + 26;
  f.arrow([fb.r + 8, fb.cy], [cx, ys[2] + 26], { tone: "shared", via: [[205, fb.cy], [205, low], [cx, low]] });
  f.note(x0, low + 8, "parties 1 to 5 answer its next round", { v: "top", tone: "shared" });
});
