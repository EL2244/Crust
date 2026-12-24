import { figure } from "./kit.mjs";
// One row of the test, drawn for three committed vectors. The band is the range that the verifier accepts; it is far narrower in use.
export default figure({ alt: "Projections of short integers always land near zero modulo P, those of a short vector over three land near zero one time in three, and those of a long vector land anywhere." }, (f) => {
  let s = 7; const u = () => (s = (s * 1103515245 + 12345) % 2147483648) / 2147483648;
  const nrm = () => Math.sqrt(-2 * Math.log(u() + 1e-9)) * Math.cos(2 * Math.PI * u());
  const x0 = 30, w = 580, X = (t) => x0 + w * (t + 0.5), band = 0.04;
  const row = (y, head, note, draw) => {
    f.head(x0, y, head);
    f.note(x0 + w, y, note, { anchor: "end" });
    f.rect(X(-band), y + 16, w * 2 * band, 52, { fill: "public", opacity: 0.2, stroke: "none", r: 3 });
    f.line([X(-0.5), y + 68], [X(0.5), y + 68], { stroke: "ink3", sw: 1.4 });
    for (let i = 0; i < 48; i++) { const t = draw(i), inside = Math.abs(t) <= band;
      f.circle(X(t), y + 22 + 40 * u(), 2.8, inside ? { fill: "secret", stroke: "none", layer: "top" } : { stroke: "ink2", sw: 1.3, layer: "top" }); }
  };
  const near = () => Math.max(-0.034, Math.min(0.034, 0.014 * nrm()));
  row(20, "short integers $\\mathbf{a}$", "every row passes", () => near());
  row(122, "a short fraction $\\mathbf{a}'/3$", "one row in three passes", (i) => ((i % 3) - 1) / 3 + near());
  row(224, "a long vector", "few rows pass", () => 0.98 * (u() - 0.5));
  for (const [t, l] of [[-0.5, "$-P/2$"], [-1 / 3, "$-P/3$"], [0, "$0$"], [1 / 3, "$P/3$"], [0.5, "$P/2$"]]) {
    f.line([X(t), 292], [X(t), 299], { stroke: "ink3", sw: 1.4 });
    f.note(X(t), 312, l, { anchor: t === -0.5 ? "start" : t === 0.5 ? "end" : "middle" }); }
});
