import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "An opened value leaves a window of possible true values. A window inside the passing range decides the test, and its mask stays shut. A window across the bound lies in the band, and its mask opens. Below, the masks hold 39,168 bits against 35,326 to hide, and a full band spends about 2,400." }, (f) => {
  const bx = 170, left = 24, right = 616;
  f.rect(bx, 40, right - bx, 150, { fill: f.tone("public").fill, r: 0, layer: "back", opacity: 0.55 });
  f.text(right - 8, 56, "passes", { anchor: "end", tone: "public" });
  f.text(left + 4, 56, "fails", { color: "ink2" });
  f.line([bx, 30], [bx, 200], { stroke: "ink", sw: 2.4 });
  f.text(bx, 18, "bound", { anchor: "middle" });
  const win = (a, b, y, at, shown) => {
    f.rect(a, y - 9, b - a, 18, { fill: f.tone("shared").fill, stroke: f.tone("shared").line, sw: 1.5, r: 4 });
    f.circle(b, y, 5.5, { fill: "bg", stroke: "public", sw: 2.2, layer: "top" });
    f.circle(at, y, 4.5, shown ? { fill: "public", layer: "top" } : { stroke: "ink3", sw: 1.4, dash: "2 2", layer: "top" });
  };
  win(250, 410, 96, 320, false);
  f.text(424, 96, "decided: stays shut", {});
  win(96, 256, 154, 204, true);
  f.text(270, 154, "in the band: the mask opens", {});
  f.note(410, 72, "opened value", { anchor: "middle" });
  const y0 = 236, x = left, s = (right - left) / 39168, from = 35326;
  f.text(x, y0 - 6, "bits in the masks: 39,168", { v: "middle" });
  f.rect(x, y0 + 12, 39168 * s, 24, { fill: f.tone("shared").fill, stroke: f.tone("shared").line, r: 3 });
  f.rect(x + (39168 - 2400) * s, y0 + 12, 2400 * s, 24, { fill: "budget", r: 3, opacity: 0.85 });
  f.rect(x, y0 + 44, from * s, 24, { fill: f.tone("public").fill, stroke: f.tone("public").line, r: 3 });
  f.text(x + 10, y0 + 56, T`bits to hide, a vector of $R_q^6$: 35,326`, {});
  f.line([x + from * s, y0 + 6], [x + from * s, y0 + 74], { stroke: "ink", dash: "3 3" });
  f.note(right, y0 - 6, "a full band spends about 2,400", { anchor: "end" });
});
