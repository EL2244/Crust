import { figure, SIZE } from "./kit.mjs";
import { D } from "./designs.mjs";
import { S, xy, end, join, line, dots, point, plane, MORE, SHORT } from "./frontier-parts.mjs";

export default figure({ alt: "Bytes that a party sends for one signature against the number of corrupt parties tolerated, on logarithmic axes. FROST sends 96 bytes. Short-lived keys and plain lists send a few kilobytes, Graupel 16 to 80 kilobytes, our MPC designs tens of kilobytes to a few megabytes, and Quorus far more. Local rejection climbs steeply toward a lower bound." }, (f) => {
  const majority = join("moulin-majority", "moulin-helped"), packed = join("moulin-packed", "moulin-helped-packed"), large = S["frazil-large"], ramp = S["rime-majority"], samples = S["glaze-samples"];
  const blocks = point(D["moulin-blocks"]), on87 = point(D["glaze-samples-87"]), nunatak = point(D.nunatak), quorus = S.quorus.filter((q) => q.value < 1e8);
  const p = plane(f, 780, 50, 1e8, [{ points: xy(S.raccoon), color: "ink3", sw: 1.3 }, { points: xy(quorus), color: "ink3", sw: 1.5 }, { points: xy(S.mithril), color: "ink3", sw: 1.5 }, line(S.nilas, "short"), line(S.graupel, "graupel"), line(S.rime, "rime"), line(ramp, "rime", { ...SHORT, sw: 2 }),
    line(S.glaze, "joint"), line(samples, "joint", SHORT), line(S.pingo, "joint", MORE), line(S["moulin-unaided"], "moulin"), line(majority, "moulin", MORE), line(packed, "moulin", MORE), line(large, "moulin", MORE), line(S.gyre, "gyre", MORE), line(S["gyre-helped-packed"], "gyre", MORE)],
    [...dots(samples, "joint"), ...dots(ramp, "rime"), ...dots(S.mithril, "published"), ...dots(quorus, "published"), ...dots(S.nilas, "short"), ...dots(S.graupel, "graupel"), ...dots(S.rime, "rime"), ...dots(S["moulin-unaided"], "moulin"), ...dots(majority, "moulin"), ...dots(packed, "moulin"), ...dots(large, "moulin"),
      ...dots(S.gyre, "gyre"), ...dots(S["gyre-helped-packed"], "gyre"), ...dots([nunatak], "gyre"), ...dots(S.pingo, "joint"), ...dots(S.glaze, "joint"), ...dots([blocks], "moulin")]);
  const name = (q, s, tone, dx, dy, o = {}) => p.near(q, s, dx, dy, { tone, weight: 600, ...o }), min = { size: SIZE.min };
  name(S.gyre[0], "Gyre", "gyre", -4, 19);
  name(end(S["gyre-helped-packed"]), "Helped Gyre", "gyre", 12, -3); name(end(packed), "Packed Moulin", "moulin", 12, 3);
  name(end(majority), "Moulin, majority or helped", "moulin", 12, 4);
  p.near(end(S.mithril), "Mithril", 0, -18, { anchor: "middle" });
  p.near(quorus[0], "Quorus, first version:\n" + Math.round(S.quorus.find((q) => q.f === 15).value / 1e6) + " MB at $f = 15$", 34, 14, min);
  name(end(samples), "Glaze on samples", "joint", 12, -7, min);
  { const x = p.px(blocks.f) + 128, y = p.py(blocks.value); f.line([p.px(blocks.f), y], [x, y], { stroke: "ink3", sw: 1, dash: "1 4", layer: "back" }); f.text(x + 4, y - 4, "Moulin in blocks", { ...min, tone: "moulin", weight: 600 }); }
  p.ring(on87, "joint"); name(on87, "Glaze on 87", "joint", 8, -20, { ...min, anchor: "middle" });
  name(S.glaze[0], "Glaze", "joint", -11, 6, { ...min, anchor: "end" });
  name(large[2], "Frazil,", "moulin", 0, -33, { ...min, halo: false }); name(large[2], "large groups", "moulin", 0, -19, { ...min, halo: false });
  name(S.pingo[0], "Pingo", "joint", -10, 3, { ...min, anchor: "end" });
  p.near({ f: 8, value: 3e4 }, "on seeds", 23, 0, { ...min, halo: false });
  for (const [id, family, dx] of [["frazil", "moulin", 13], ["serac", "moulin", 17], ["yedoma", "moulin", 28], ["nunatak-cores", "gyre", 39]]) f.marker(p.px(8) + dx, p.py(D[id].bytes.value), family, { r: 4.2, hollow: D[id].bytes.how !== "measured" }); // all four stand at eight corrupt
  name(S.rime[2], "Rime", "rime", -16, -4, { anchor: "end" });
  name(ramp[0], "ramp", "rime", -11, 1, { ...min, anchor: "end" });
  name(nunatak, "Nunatak", "gyre", -14, -19, { ...min, halo: false });
  p.lead(end(S.raccoon), p.py(end(S.raccoon).value) + 8); f.text(p.edge, p.py(end(S.raccoon).value) + 8, "Threshold Raccoon", { ...min, color: "ink2" });
  f.text(20, p.foot, "Weaker goals: Rime on a ramp needs an honest majority, and restarts end its key.\nGlaze on samples (first signatures) counts set-ups; on 87 it takes another verifier.\nThe four points on seeds stand at $f = 8$: Frazil, Serac, Yedoma and Nunatak on cores.", { size: SIZE.small, color: "ink2", v: "top" });
});
