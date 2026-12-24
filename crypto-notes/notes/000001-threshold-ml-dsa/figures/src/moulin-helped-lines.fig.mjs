import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Shares on a line. With three points a false share lies off the line. With two points it defines another line and moves the value at zero." }, (f) => {
  const panel = (x0, title, three) => {
    const w = 290, top = 44, h = 210, px = (x) => x0 + 46 + x * 68, py = (y) => top + h - 30 - y * 30;
    f.panel(x0, 12, w, h + 74);
    f.head(x0 + w / 2, 30, title, { anchor: "middle", size: 17 });
    f.line([px(0), top + 8], [px(0), top + h - 14], { stroke: "ink3" });
    f.line([px(0) - 14, top + h - 14], [px(3.4), top + h - 14], { stroke: "ink3" });
    for (const i of [0, 1, 2, 3]) f.note(px(i), top + h - 2, String(i), { anchor: "middle" });
    const line = (x) => 1 + 0.9 * x, bad = 1.0, other = (x) => line(1) + (bad - line(1)) * (x - 1);
    f.line([px(0), py(line(0))], [px(3.3), py(line(3.3))], { stroke: "shared", sw: 2, dash: three ? undefined : "4 5" });
    f.circle(px(0), py(line(0)), 6, { fill: "bg", stroke: "public", sw: 2.2, layer: "top" });
    f.text(px(0) - 12, py(line(0)), T`$x$`, { anchor: "end" });
    f.circle(px(1), py(line(1)), 6.5, { fill: "shared", layer: "top" });
    if (three) f.circle(px(3), py(line(3)), 6.5, { fill: "shared", layer: "top" });
    else f.circle(px(3), py(line(3)), 6, { fill: "bg", stroke: "ink3", dash: "3 3", layer: "top" });
    f.party(px(2), py(bad), "", { r: 9, corrupt: true });
    if (three) {
      f.arrow([px(2), py(line(2)) + 6], [px(2), py(bad) - 12], { dash: true });
      f.note(x0 + w / 2, top + h + 26, "the false share lies off the line", { anchor: "middle" });
    } else {
      f.line([px(0), py(other(0))], [px(2.9), py(other(2.9))], { stroke: "ink", sw: 2 });
      f.circle(px(0), py(other(0)), 6, { fill: "bg", stroke: "ink", sw: 2.2, layer: "top" });
      f.text(px(0) - 12, py(other(0)), T`$x'$`, { anchor: "end" });
      f.note(px(3), py(line(3)) - 20, "gone", { anchor: "middle" });
      f.note(x0 + w / 2, top + h + 26, "two points always fit a line", { anchor: "middle" });
    }
  };
  panel(20, T`$2f + 1 = 3$ parties open`, true);
  panel(330, T`$T = 2$ signers open`, false);
});
