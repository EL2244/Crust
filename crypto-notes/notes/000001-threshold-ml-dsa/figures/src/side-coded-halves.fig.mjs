import { figure } from "./kit.mjs";

// A vector is a bar of two halves, I shaded and II plain. A stack of halves is their sum, so it is still half a vector long.
export default figure({ alt: "Three signers stand at the corners of a triangle, and each side carries the vector that its two ends know, cut in halves I and II. Each signer sends one sum of halves that it knows, half a vector long. Signers 1 and 3 add up to half I of a + b + d, since half II of d cancels. Signers 2 and 3 add up to half II, since half I of b cancels." }, (f) => {
  const W = 70, H = 36, R = (h) => "$\\rm " + h + "$";
  const tile = (cx, cy, v, half, o = {}) => { const t = f.tone(o.tone ?? "secret");
    const b = f.rect(cx - W / 2, cy - H / 2, W, H, { fill: half === "I" ? t.fill : "bg", stroke: t.line, sw: 1.2, r: 3 });
    const s = "$" + v + "^{\\rm " + half + "}$";
    if (o.sign === undefined) f.text(cx, cy, s, { size: 19, anchor: "middle" });
    else { f.text(cx - 4, cy, s, { size: 19 }); if (o.sign) f.text(cx - 8, cy + 1, "$" + o.sign + "$", { size: 19, anchor: "end" }); }
    return b; };
  const bar = (cx, cy, v, o) => { tile(cx - W / 2, cy, v, "I", o); tile(cx + W / 2, cy, v, "II", o); };
  const P = { 1: [80, 44], 2: [560, 44], 3: [320, 204] }, mid = (a, b) => [(P[a][0] + P[b][0]) / 2, (P[a][1] + P[b][1]) / 2];
  for (const [a, b] of [[1, 2], [2, 3], [3, 1]]) f.line(P[a], P[b], { stroke: "ink3", sw: 3, layer: "back" });
  bar(...mid(1, 2), "a"); bar(...mid(2, 3), "b"); bar(...mid(3, 1), "d");
  const p = {}; for (const i of [1, 2, 3]) p[i] = f.party(...P[i], String(i), { r: 20, size: 17 });

  const y = [272, 272 + H, 272 + 2 * H], stack = (i, rows) => { const cx = P[i][0], k = rows.length;
    const t = rows.map((r, j) => tile(cx, y[3 - k + j], r[1], r[2], { sign: r[0] }));
    return { t, box: f.rect(cx - W / 2, y[2] + H / 2 - k * H, W, k * H, { stroke: "secret", sw: 2.4, r: 3 }) }; };
  const m = { 1: stack(1, [["", "a", "I"], ["+", "d", "I"], ["-", "d", "II"]]), 2: stack(2, [["", "a", "II"], ["-", "b", "I"], ["+", "b", "II"]]), 3: stack(3, [["", "b", "I"], ["+", "d", "II"]]) };
  for (const i of [1, 2, 3]) f.arrow(p[i].bottom, m[i].box.top);
  f.note(P[1][0] + 12, 204, "each sends one sum,\nhalf a vector long");
  f.arrow(m[1].t[2].right, m[3].t[1].left, { both: true, dash: true, label: "cancel", side: "on", labelColor: "ink2" });
  f.arrow(m[3].t[0].right, m[2].t[1].left, { both: true, dash: true, label: "cancel", side: "on", labelColor: "ink2" });

  const z = 440;
  ["a", "b", "d"].forEach((v, k) => bar(320, z + k * H, v, { tone: "public", sign: k ? "+" : "" }));
  const [s1, s2] = [320 - W, 320].map((x) => f.rect(x, z - H / 2, W, 3 * H, { stroke: "public", sw: 2.4, r: 3 }));
  f.arrow(m[1].box.bottom, s1.left, { via: [[m[1].box.cx, s1.cy]] }); f.arrow(m[2].box.bottom, s2.right, { via: [[m[2].box.cx, s2.cy]] });
  f.arrow([310, m[3].box.b], s1.top); f.arrow([330, m[3].box.b], s2.top);
  f.text(166, s1.cy - 7, "1 and 3 give half " + R("I"), { size: 15, anchor: "middle", v: "bottom" });
  f.text(474, s1.cy - 7, "2 and 3 give half " + R("II"), { size: 15, anchor: "middle", v: "bottom" });
  f.text(320, s1.b + 10, "the sum $a + b + d$", { weight: 600, tone: "public", anchor: "middle", v: "top" });
});
