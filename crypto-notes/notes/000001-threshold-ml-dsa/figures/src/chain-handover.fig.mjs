import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A handover in time: a fresh key is posted, the handover is finalized, the member attests it, and on N minus f attestations it erases the old key and enters the new term." }, (f) => {
  const x0 = 92, x1 = 618, draw = 130, post = 172, fin = 304, att = 364, era = 448, ent = 448;
  const yc = 66, bl = (x, o = {}) => f.rect(x - 6, yc - (o.big ? 20 : 13), 12, o.big ? 40 : 26, { fill: o.big ? "ink" : o.fill ?? f.tone("stock").fill, stroke: o.big ? "ink" : o.stroke ?? "ink3", sw: o.sw ?? 1, r: 2 });
  const ys = [176, 240], hh = 26, on = f.tone("secret").on;
  f.rect(draw, ys[0] - hh / 2 - 9, era - draw, ys[1] - ys[0] + hh + 18, { fill: "panel", r: 6, layer: "back" });
  ["chain", "old key", "new key"].forEach((s, i) => f.text(22, [yc, ...ys][i], s, { size: SIZE.small, weight: 600, color: "ink2" }));
  for (let x = fin - 22; x > x0; x -= 22) bl(x, x === post ? { fill: f.tone("public").fill, stroke: "public", sw: 1.6 } : {});
  bl(fin, { big: true });
  for (let x = ent + 14; x < x1; x += 22) bl(x);
  f.text((x0 + fin) / 2, 26, T`term of $K$`, { weight: 600, anchor: "middle" }); f.text((ent + x1) / 2, 26, T`term of $K'$`, { weight: 600, anchor: "middle" });
  f.note(fin + 14, yc, "the handover");
  const win = (a, b, y) => f.rect(a, y - hh / 2, b - a, hh, { fill: f.tone("secret").fill, stroke: "secret", sw: 1.2, r: 4 });
  const use = (a, b, y) => f.rect(a, y - hh / 2, b - a, hh, { fill: "secret", r: 4 });
  win(x0, era, ys[0]); use(x0, fin, ys[0]); use(att - 8, att + 8, ys[0]); win(draw, x1, ys[1]); use(ent, x1, ys[1]);
  f.text((post + fin) / 2, ys[0], "votes", { size: SIZE.small, weight: 600, anchor: "middle", color: on });
  f.text((ent + x1) / 2, ys[1], "votes", { size: SIZE.small, weight: 600, anchor: "middle", color: on });
  f.text((post + fin) / 2, ys[1], "waits", { size: SIZE.small, anchor: "middle", tone: "secret" });
  for (const s of [1, -1]) f.line([era - 9, ys[0] - s * 17], [era + 9, ys[0] + s * 17], { stroke: "ink", sw: 2.6, layer: "top" });
  f.arrow([post, ys[1] - 2], [post, yc + 14], { tone: "public", sw: 1.8, gap: 2, layer: "top" });
  f.circle(post, ys[0], 5, { fill: "bg", stroke: "public", sw: 1.8, layer: "top" }); f.circle(post, ys[1], 4, { fill: "public", layer: "top" });
  f.text(post + 9, 110, "post, signed by\nthe old key", { size: SIZE.min, tone: "public" });
  [[fin, "final", ys[0]], [att, "attest", ys[0]], [era, "erase, enter", ys[1]]].forEach(([x, s, y]) => {
    f.line([x, x === fin ? yc + 22 : 138], [x, y - hh / 2 - 1], { stroke: "ink2", sw: 1, dash: "2 3" });
    f.text(x, 126, s, { size: SIZE.small, weight: 600, anchor: "middle", halo: true }); });
  f.note(ent + 22, ys[0], T`on $N - f$\nattestations`.replace("\\n", "\n"), { size: SIZE.min });
  f.brace([draw, ys[1] + hh / 2 + 12], [era, ys[1] + hh / 2 + 12], "a break-in here takes both keys");
});
