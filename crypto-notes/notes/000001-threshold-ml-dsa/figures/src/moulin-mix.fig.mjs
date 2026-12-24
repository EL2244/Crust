import { figure, SIZE } from "./kit.mjs";
import { plot } from "./charts.mjs";

// log2 of the normalized Hermite coefficients E[He_k]/sqrt(k!) at degrees 4 to 16, computed in exact rationals
// from the weights of an entry. "Mixed" is a flat sum of 11,264 independent copies.
const deg = [4, 6, 8, 10, 12, 14, 16];
const plain = [-5.68, -9.53, -9.45, -11.44, -12.79, -13.38, -17.66], plainMixed = [-19.14, -36.45, -36.22, -51.74, -52.48, -66.9, -68.21];
const entry = [-33.63, -31.06, -30.32, -22.75, -18.55, -15.44, -13.89], entryMixed = [-47.08, -57.98, -70.7, -76.58, -85.85, -96.19, -108.11];
const zip = (v) => deg.map((d, i) => [d, v[i]]);

export default figure({ alt: "Distance from a Gaussian by degree of the Hermite expansion. A plain sum of 21 signs is off by 2 to the minus 6 at degree 4, and by 2 to the minus 19 after mixing. Matched weights clear degrees 4 to 8, the Hadamard mix clears the higher degrees, and together they bring every degree under 2 to the minus 47." }, (f) => {
  const p = plot(f, { x: 20, y: 20, w: 600, h: 430, left: 52, bottom: 54,
    X: { min: 3.4, max: 16.6, ticks: deg, label: "degree of the Hermite coefficient" },
    Y: { min: -120, max: 0, ticks: [0, -20, -40, -60, -80, -100, -120], format: (t) => (t ? "$2^{" + t + "}$" : "$1$"), label: "size of the coefficient (zero for a Gaussian)" },
    lines: [{ points: zip(plain), color: "ink3", dash: "5 4" }, { points: zip(plainMixed), color: "ink2" },
      { points: zip(entry), family: "shared", dash: "5 4" }, { points: zip(entryMixed), family: "shared", sw: 2.6 }] });
  const { px, py } = p, dots = (v, c) => deg.forEach((d, i) => f.circle(px(d), py(v[i]), 4, { fill: "bg", stroke: c, sw: 1.6, layer: "top" }));
  dots(plain, "ink3"); dots(plainMixed, "ink2"); dots(entry, "shared"); dots(entryMixed, "shared");
  const o = { size: SIZE.small, weight: 600, halo: true };
  f.text(px(10.4), py(-4.6), "plain sum of 21 signs", { ...o, color: "ink2" });
  f.text(px(11.2), py(-28), "one entry, weights matched", { ...o, tone: "shared" });
  f.text(px(12.7), py(-49), "plain sum, mixed", { ...o, color: "ink2" });
  f.text(px(10.6), py(-97), "entry, mixed: one coordinate of $\\mathbf{x}$", { ...o, tone: "shared", anchor: "end", width: 190 });
});
