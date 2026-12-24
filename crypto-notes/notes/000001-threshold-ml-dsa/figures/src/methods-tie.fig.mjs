import { figure } from "./kit.mjs";

export default figure({ alt: "The chain from hard problems to a binary, with proved and trusted links." }, (f) => {
  const x = 410, w = 230, o = { w, size: 15 };
  const hard = f.step(x, 36, "MLWE, ML-DSA, ML-KEM\n*assumed*", { ...o, tone: "stock" }), game = f.step(x, 140, "security game", { ...o, tone: "public" }), tr = f.step(x, 250, "Rust, translated to Lean", { ...o, tone: "public" }), rust = f.step(x, 345, "Rust source", o), bin = f.step(x, 430, "binary", o);
  const spec = f.step(120, 36, "the design's specification", { w: 170, size: 15 }), fips = f.step(120, 195, "FIPS 204 in Lean", { w: 170, size: 15, tone: "public" }), std = f.step(120, 345, "FIPS 204 and 202", { w: 170, size: 15, tone: "stock" });
  const P = { tone: "public", sw: 2.4 }, lab = (a, b, s, t) => f.note(x + 14, (a.b + b.t) / 2, s, { tone: t, weight: t ? 600 : undefined });
  f.arrow(hard.bottom, game.top, P); lab(hard, game, "reduction", "public");
  f.arrow(game.at(0.3, 1), tr.at(0.3, 0), P); f.note(game.l + 0.3 * w - 10, (game.b + tr.t) / 2, "refinement", { tone: "public", weight: 600, anchor: "end" }); f.arrow(game.at(0.5, 1), tr.at(0.5, 0), { dash: true }); f.note(x + 14, (game.b + tr.t) / 2, "SHAKE as a random oracle");
  f.arrow(rust.top, tr.bottom, { dash: true }); lab(tr, rust, "Charon, Aeneas, models");
  f.arrow(rust.bottom, bin.top, { dash: true }); lab(rust, bin, "compiler; timing tested");
  f.arrow(spec.right, game.at(0.08, 0), { dash: true }); f.note(spec.r + 18, spec.cy + 52, "read", { anchor: "end" });
  f.arrow(fips.at(1, 0.25), game.at(0, 0.7), P); f.arrow(fips.at(1, 0.75), tr.at(0, 0.3), P);
  f.note(fips.r - 4, fips.t - 14, "same verifier", { anchor: "end", tone: "public" }); f.note(fips.r + 22, fips.b + 40, "same functions", { anchor: "middle", tone: "public" });
  f.arrow(std.top, fips.bottom, { dash: true }); f.note(130, std.t - 22, "read, test vectors");
  f.line([40, 412], [76, 412], { stroke: "public", sw: 2.4 }); f.note(84, 412, "proved in Lean"); f.line([40, 436], [76, 436], { stroke: "ink2", dash: "5 4" }); f.note(84, 436, "trusted or tested");
});
