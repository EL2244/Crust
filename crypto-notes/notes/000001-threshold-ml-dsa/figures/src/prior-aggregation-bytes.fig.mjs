import { figure, SIZE } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";

// Bytes that the verifier receives, against the number of signatures. Sources:
// list: FIPS 204, Table 2. Lower bound: ideas/walls/aggregation-bounds.md. Aerie: ePrint 2026/2501, Table 2, one salt a signature.
// LaBRADOR: ethresear.ch 22282, 74.07 KB of proof and 10,000 salts; it lies on Aerie's line, since salts are most of both. Zhang and Zhang: ePrint 2026/2936, abstract.
// Geode: ePrint 2026/2739, abstract. leanVM: EIP-8292, Aggregation targets. Lemur+: ePrint 2026/2054, Tables 1 and 2.
// Compact certificates: code/calc/published/aggregation.py. Ours: ideas/aggregate/aggregate.md, Table 1, and benchmarks/.
const K = 1024, X0 = 90, X1 = 1.5e6, Y0 = 3.2e4, Y1 = 2.4e7;
const aerie = [101.8, 142.8, 222.9, 384.7, 704.8, 1346.4, 2626.6].map((v, i) => [K * 2 ** i, v * K]);
const lean = [[125, 185 * K], [250, 194 * K], [500, 206 * K], [1000, 227 * K]];
const lemur = [[8192, 53e3], [32768, 54e3], [2 ** 20, 56e3]];
const zz = [[32768, 49.2 * 32768], [32768, 82.7 * 32768]], geode = [[65536, 104.09 * 65536], [65536, 126.89 * 65536]];
const compact = Array.from({ length: 13 }, (_, i) => [2 ** (8 + i), 128 * (3309 + 1952 + 2 * (8 + i) * 32)]);
const flat = [[171, 81900], [683, 93600]], two = [[171, 59200], [683, 60900], [10923, 77900]];
const slope = (b) => [[X0, b * X0], [Y1 / b, Y1]];
const ends = (s, family) => [s[0], s[s.length - 1]].map(([x, y]) => ({ x, y, family }));
const thin = { color: "ink2", sw: 1.5 };

export default figure({ alt: "Size of an aggregate against the number of signatures, on log scales. A list, the lower bound and the Falcon aggregates grow with the count. Published aggregates of stock ML-DSA have megabytes at tens of thousands of signatures. leanVM, Lemur+, compact certificates and our forms stay nearly level." }, (f) => {
  const p = plot(f, { x: 16, y: 14, w: 608, h: 600,
    X: { min: X0, max: X1, log: true, ticks: [100, 1e3, 1e4, 1e5, 1e6], format: (v) => v.toLocaleString("en-US"), label: "signatures" },
    Y: { min: Y0, max: Y1, log: true, ticks: [5e4, 1e5, 3e5, 1e6, 3e6, 1e7], format: bytes, label: "bytes sent to the verifier" },
    lines: [{ points: slope(3309), color: "stock", sw: 2.25 }, { points: slope(767), color: "ink", sw: 1.5 },
      { points: aerie, ...thin }, { points: lean, ...thin }, { points: lemur, ...thin }, { points: zz, ...thin }, { points: geode, ...thin },
      { points: compact, ...thin, dash: "5 4" }, { points: flat, color: "stock", sw: 2 }, { points: two, color: "stock", sw: 2 }],
    points: [...ends(aerie, "published"), ...ends(lean, "published"), ...ends(lemur, "published"), ...ends(zz, "published"), ...ends(geode, "published"),
      { x: 1e4, y: 474070, family: "published" }, ...flat.map(([x, y]) => ({ x, y, family: "aggregate" })), ...two.map(([x, y]) => ({ x, y, family: "aggregate" }))] });
  const at = (n, b) => [p.px(n), p.py(b)], [a, b] = slope(767).map(([n, v]) => at(n, v));
  f.poly([a, b, [b[0] + 13, b[1]], [a[0], a[1] + 16]], { fill: f.hatch(), sw: 0, layer: "back", opacity: 0.6 });
  const tag = (n, v, s, o = {}) => { const [x, y] = at(n, v); f.text(x + (o.dx ?? 0), y + (o.dy ?? 0), s, { size: SIZE.small, weight: o.bold ? 600 : 400, color: o.bold ? "ink" : "ink2", anchor: o.anchor ?? "start", halo: o.halo, width: o.width }); };
  tag(2000, 3309 * 2000, "list, 3,309 B each", { anchor: "end", dx: -12, bold: true });
  tag(22000, 767 * 22000, "SHAKE outside: at least 767 B each", { dx: 34, bold: true, width: 170 });
  tag(65536, 7.5e6, "Geode", { dx: 13, dy: 4 });
  tag(32768, 2.1e6, "Zhang and Zhang", { anchor: "end", dx: -12, width: 80 });
  tag(65536, 2.69e6, "Aerie (Falcon)", { dx: 13 });
  tag(1e4, 474070, "Aardal et al., LaZer run (Falcon)", { dx: 12, dy: 16 });
  tag(2048, 146e3, "Aerie", { dx: 12, dy: 14 });
  tag(2 ** 20, 837e3, "compact certificates", { anchor: "end", dy: -15 });
  tag(1000, 232448, "leanVM", { dx: 11, dy: -5 });
  tag(2 ** 20, 56e3, "Lemur+", { anchor: "end", dx: 8, dy: -19 });
  tag(683, 93800, "flat Moraine", { dx: 10, dy: 11, bold: true });
  tag(10923, 77900, "two-layer Moraine", { dx: 12, bold: true });
  tag(130, 3.9e4, "BLS: 96 B, far below", {});
});
