import { figure, SIZE } from "./kit.mjs";
import { D } from "./designs.mjs";
import { S, xy, end, join, line, dots, point, plane, MORE, SHORT } from "./frontier-parts.mjs";

export default figure({ alt: "Bytes sent by a party for one signature against the number of corrupt parties tolerated, on logarithmic axes. Rime and Mithril climb steeply toward a bound. Under an honest majority Pingo sends 10 to 35 kilobytes, and Frazil and Yedoma on seeds 22 and 46 with eight corrupt. Glaze climbs from about 100 to 670 kilobytes. At weaker goals, Rime on a ramp climbs from 25 kilobytes at three corrupt to 364 at eight, and Glaze on samples sends 2.2 megabytes at 16 corrupt, or 112 kilobytes on ML-DSA-87's verifier. Unaided Moulin and Gyre stay at a few megabytes, Moulin in blocks at 1.9, packed forms get cheaper as the group grows, Frazil for large groups from 112 to 57 kilobytes, Graupel runs from 16 to 80 kilobytes, Nilas stays near five, and FROST sends 96 bytes." }, (f) => {
  const packed = join("moulin-packed", "moulin-helped-packed"), large = S["frazil-large"], ramp = S["rime-majority"], samples = end(S["glaze-samples"]), blocks = point(D["moulin-blocks"]), on87 = point(D["glaze-samples-87"]);
  const p = plane(f, 720, 60, 6e7, [{ points: xy(S.mithril), color: "ink3", sw: 1.5 }, line(S.nilas, "short"), line(S.graupel, "graupel"), line(S.rime, "rime"), line(ramp, "rime", { ...SHORT, sw: 2 }), line(S.pingo, "joint", MORE),
    line(S.glaze, "joint"), line([end(S.glaze), samples], "joint", SHORT), line(S["moulin-unaided"], "moulin"), line(packed, "moulin", MORE), line(large, "moulin", MORE), line(S.gyre, "gyre", MORE), line(S["gyre-helped-packed"], "gyre", MORE)],
    [...dots([samples], "joint"), ...dots(ramp, "rime"), ...dots(S.mithril, "published"), ...dots(S.nilas, "short"), ...dots(S.graupel, "graupel"), ...dots(S.rime, "rime"), ...dots(S.pingo, "joint"), ...dots(S.glaze, "joint"),
      ...dots(S["moulin-unaided"], "moulin"), ...dots(packed, "moulin"), ...dots(large, "moulin"), ...dots(S.gyre, "gyre"), ...dots(S["gyre-helped-packed"], "gyre"), ...dots([blocks], "moulin")]);
  const name = (q, s, tone, dx, dy, o = {}) => p.near(q, s, dx, dy, { tone, weight: 600, ...o });
  // Two signers on seeds stand at eight corrupt, below and above Pingo's last point.
  for (const id of ["frazil", "yedoma"]) f.marker(p.px(8), p.py(D[id].bytes.value), "moulin", { r: 5.5, hollow: D[id].bytes.how !== "measured", edge: "bg" });
  name(point(D.frazil), "Frazil on seeds", "moulin", 26, 44); f.line([p.px(8) + 3, p.py(D.frazil.bytes.value) + 6], [p.px(8) + 21, p.py(D.frazil.bytes.value) + 41], { stroke: "ink3", sw: 1 });
  name(point(D.yedoma), "Yedoma", "moulin", 11, 3);
  name(blocks, "Moulin in blocks", "moulin", 12, 11); name(samples, "Glaze on samples", "joint", 12, -8);
  name(end(S.gyre), "Gyre", "gyre", 0, -20, { anchor: "middle" });
  name(end(S["gyre-helped-packed"]), "Helped Gyre", "gyre", 12, -3); name(end(packed), "Packed Moulin", "moulin", 12, 3);
  // The last point of the ramp lies on a point of packed Moulin, so it is drawn smaller and above it.
  f.circle(p.px(end(ramp).f), p.py(end(ramp).value), 2.7, { fill: "rime", stroke: "bg", sw: 0.8, layer: "top" });
  name(ramp[0], "Rime on a ramp", "rime", -12, -2, { anchor: "end" });
  name(large[2], "Frazil,", "moulin", 0, -33, { size: SIZE.min, halo: false }); name(large[2], "large groups", "moulin", 0, -19, { size: SIZE.min, halo: false });
  name(S.pingo[0], "Pingo", "joint", 10, 12);
  name(S.glaze[0], "Glaze", "joint", -11, 9, { anchor: "end" });
  p.ring(on87, "joint"); name(on87, "on 87", "joint", 0, -21, { anchor: "middle" });
  p.near(end(S.mithril), "Mithril", 0, -18, { anchor: "middle" });
  name(S.rime[2], "Rime", "rime", -16, -4, { anchor: "end" });
  f.text(20, p.foot, "Weaker goals: Rime on a ramp needs an honest majority, and restarts end its key.\nGlaze on samples counts set-ups, and on 87 it takes another verifier.", { size: SIZE.small, color: "ink2", v: "top" });
});
