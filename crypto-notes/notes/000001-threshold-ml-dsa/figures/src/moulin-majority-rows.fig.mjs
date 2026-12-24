import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A table of a symmetric polynomial for four new parties. Parties 1 and 2 send their cells 29 and 43 to party 4, which missed the resharing, and the line through them gives its row." }, (f) => {
  const M = (i, j) => 7 + 2 * i + 2 * j + 3 * i * j;
  const k = f.value(88, 40, T`$[s]$`, "shared"), m = f.value(214, 40, T`$[m]$`, "shared");
  f.text(151, 40, T`$-$`, { anchor: "middle" });
  const o = f.value(470, 40, T`offset $s - M(0,0) = -4$`, "public");
  f.arrow([m.r + 8, m.cy], o.left, { label: "opens", tone: "public" });
  f.note(151, 76, T`old committee, $m(0) = M(0,0)$`, { anchor: "middle" });

  const x0 = 150, y0 = 136, w = 76, h = 46, g = 8, gap0 = 18;
  const X = (j) => x0 + j * (w + g) + (j > 0 ? gap0 : 0), Y = (i) => y0 + (i - 1) * (h + g) + (i === 4 ? 40 : 0);
  for (let j = 0; j <= 4; j++) f.note(X(j) + w / 2, y0 - 16, T`$Y = ${j}$`, { anchor: "middle" });
  f.rect(X(0) - 6, y0 - 6, w + 12, Y(4) + h + 6 - (y0 - 6), { fill: f.tone("shared").fill, stroke: "shared", sw: 1.3, r: 9, layer: "back" });
  for (let i = 1; i <= 4; i++) {
    f.party(48, Y(i) + h / 2, String(i), { idle: i === 4 });
    f.note(76, Y(i) + h / 2, T`$M(${i}, Y)$`);
    for (let j = 0; j <= 4; j++) {
      const sent = (j === 4 && i <= 2) || (i === 4 && (j === 1 || j === 2)), late = i === 4;
      f.rect(X(j), Y(i), w, h, { fill: late && !sent ? "bg" : f.tone("secret").fill, stroke: "secret", sw: sent ? 2.25 : 1, r: 5, dash: late && !sent ? "4 3" : undefined });
      f.text(X(j) + w / 2, Y(i) + h / 2, String(M(i, j)), { anchor: "middle", weight: sent ? 700 : 400, color: late && !sent ? "ink2" : "ink" });
    }
  }
  const yb = Y(4) - 20, xr = X(4) + w;
  f.arrow([xr, Y(1) + h / 2], [X(1) + w / 2, Y(4)], { via: [[xr + 30, Y(1) + h / 2], [xr + 30, yb - 8], [X(1) + w / 2, yb - 8]], tone: "secret" });
  f.arrow([xr, Y(2) + h / 2], [X(2) + w / 2, Y(4)], { via: [[xr + 16, Y(2) + h / 2], [xr + 16, yb + 2], [X(2) + w / 2, yb + 2]], tone: "secret" });
  f.brace([X(1), Y(4) + h + 6], [X(4) + w, Y(4) + h + 6], "two cells fix the line, and so the row");
  f.text(X(0) + w / 2, Y(4) + h + 18, "plus the offset: the new shares", { size: SIZE.small, tone: "shared", anchor: "middle", v: "top", width: 130 });
});
