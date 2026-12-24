import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Four validators. One old finalize vote, one corrupt key and one key read late complete a list on a skipped block. A statement signed only after finality has no stray signatures to complete." }, (f) => {
  const ys = [108, 154, 200, 246], C = [128, 236, 350], D = [474, 568], small = { size: SIZE.min, h: 30 };
  f.panel(72, 14, 338, 262); f.panel(422, 14, 198, 262);
  [T`view 1: $Z'$`, T`view 2: $Z$`, "much later"].forEach((s, i) => f.text(C[i], 52, s, { size: SIZE.small, weight: 600, anchor: "middle" }));
  f.note(84, 30, "what happened", { size: SIZE.min }); f.note(434, 30, T`what can be signed on $Z'$`, { size: SIZE.min });
  ["finalize", "attest"].forEach((s, i) => f.text(D[i], 52, s, { size: SIZE.small, weight: 600, anchor: "middle" }));
  ys.forEach((y, i) => f.party(42, y, String(i + 1), { r: 15, corrupt: i === 3 }));
  const v = ys.map((y, i) => i ? f.step(C[0], y, "nullify", { ...small, w: 86 }) : f.step(C[0], y, "finalize", { ...small, w: 86, tone: "stock", weight: 600 }));
  ys.forEach((y) => f.step(C[1], y, "finalize", { ...small, w: 86 }));
  for (const i of [0, 1]) { f.text(C[2] + 8, ys[i], "key erased", { size: SIZE.min, color: "ink2", anchor: "middle" }); for (const s of [1, -1]) f.line([C[2] - 46, ys[i] - s * 6], [C[2] - 34, ys[i] + s * 6], { stroke: "ink2", sw: 2 }); }
  f.value(C[2], ys[2], "key read", "secret", small); f.value(C[2], ys[3], "corrupt", "secret", small);
  const slot = (x, y, kind) => kind === "none" ? f.rect(x - 42, y - 15, 84, 30, { stroke: "ink3", sw: 1.2, r: 4, dash: "3 3" })
    : f.rect(x - 42, y - 15, 84, 30, { fill: kind, r: 4 });
  [["stock", "none", "secret", "secret"], ["none", "none", "secret", "secret"]].forEach((col, j) => col.forEach((k, i) => { slot(D[j], ys[i], k);
    if (k !== "none") f.text(D[j], ys[i], k === "stock" ? "old vote" : "signed late", { size: SIZE.min, weight: 600, anchor: "middle", color: f.tone(k).on }); }));
  f.arrow([v[0].cx + 20, v[0].t], [D[0] - 20, ys[0] - 15], { via: [[v[0].cx + 20, 75], [D[0] - 20, 75]], tone: "stock", sw: 1.5, r: 6, gap: 1 });
  f.text(D[0], 300, "3 of 3", { weight: 700, anchor: "middle" }); f.text(D[1], 300, "2 of 3", { weight: 700, anchor: "middle" });
  f.note(D[0], 322, "passes", { anchor: "middle" }); f.note(D[1], 322, "fails", { anchor: "middle" });
  f.brace([C[0] - 44, 280], [C[0] + 44, 280], "skipped"); f.brace([C[1] - 44, 280], [C[1] + 44, 280], "final");
});
