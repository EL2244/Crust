import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// A fixed pseudorandom sequence, so that both themes draw the same bars.
const rng = (s) => () => ((s = (s * 1664525 + 1013904223) % 4294967296) / 4294967296);
export default figure({ alt: "Four ways to release the response only when the attempt passed. Where nobody can fake the verdict, the parties learn it first and then send the response (majority Moulin) or the last mask (Gyre). Where corrupt parties can fake it, each share carries a term that is zero on a true pass and hides the response otherwise: a cover of one-time MACs (unaided Moulin) or a lock that is an LWE sample (Graupel)." }, (f) => {
  const W = 302, H = 232, X = [12, 326], Y0 = 84;
  const heads = [["Nobody can fake the verdict", "so learn it first, then release"], ["Cheaters can fake the verdict", T`so wire it in: $\delta = 0$ on a true pass`]];
  heads.forEach(([a, b], i) => { f.text(X[i] + W / 2, 28, a, { weight: 600, anchor: "middle" }); f.note(X[i] + W / 2, 54, b, { anchor: "middle" }); });
  const bars = (x, y, w, tall, tone, seed) => { const g = rng(seed); let d = "";
    for (let k = 0; k < 30; k++) { const u = tall ? 2 * g() - 1 : (g() + g() + g() - 1.5) * 0.26; d += "M" + (x + 6 + k * (w - 12) / 29).toFixed(1) + " " + y + "v" + (-u * 17).toFixed(1); }
    f.line([x + 4, y], [x + w - 4, y], { stroke: "ink3", sw: 1 }); f.path(d, { stroke: tone, sw: 1.8, cap: "butt" }); };
  const P = [
    { c: 0, r: 0, verb: "Withhold", chip: ["Majority Moulin", "moulin"], send: T`$[b]$, then $[\mathbf{z}]$ if $b = 1$`, role: "shared", miss: null, by: "redundant shares check $b$" },
    { c: 0, r: 1, verb: "Mask", chip: ["Gyre", "gyre"], send: T`$[\psi]$, then $[\mathbf{m}]$ on a pass`, role: "shared", miss: "public", by: T`anyone tests $\psi$; MLWE hides $\mathbf{m}$` },
    { c: 1, r: 0, verb: "Cover", chip: ["Unaided Moulin", "moulin"], send: T`$[\mathbf{z}] + [\mathbf{a}\,\delta]$`, role: "shared", miss: "shared", by: T`one-time keys $\mathbf{a}$ hide $\mathbf{z}$` },
    { c: 1, r: 1, verb: "Lock", chip: ["Graupel", "graupel"], send: T`$[\mathbf{z}]$ + stream; string + lock$(\delta)$`, role: "encrypted", miss: "encrypted", by: T`an LWE sample hides the string` }];
  P.forEach((p, i) => { const x = X[p.c], y = Y0 + p.r * (H + 12), cx = x + W / 2;
    f.panel(x, y, W, H); f.head(x + 16, y + 26, p.verb); f.chip(x + W - 14, y + 26, p.chip[0], p.chip[1], { anchor: "end" });
    const s = f.value(cx, y + 74, p.send, p.role, { size: 16, stack: false, w: 262 });
    const w = 122, lx = x + 20, rx = x + W - 20 - w, sy = y + 128, sh = 46;
    for (const [bx, lab, tone] of [[lx, "true pass", "public"], [rx, "otherwise", undefined]]) {
      f.rect(bx, sy, w, sh, { fill: "bg", stroke: tone ?? "ink3", sw: 1.2, r: 6, dash: !tone && !p.miss ? "4 3" : undefined });
      f.arrow([bx + 26, s.b], [bx + 26, sy], { tone, gap: 2 }); f.text(bx + 36, (s.b + sy) / 2, lab, { size: SIZE.min, color: "ink2", tone, anchor: "start" }); }
    bars(lx, sy + sh / 2, w, false, "public", 7); if (p.miss) bars(rx, sy + sh / 2, w, true, p.miss === "public" ? "ink2" : p.miss, 11 + i); else f.note(rx + w / 2, sy + sh / 2, "silence", { anchor: "middle" });
    f.text(lx + w / 2, sy + sh + 13, T`$\mathbf{z}$`, { size: SIZE.small, anchor: "middle", tone: "public" }); if (p.miss) f.note(rx + w / 2, sy + sh + 13, "noise", { anchor: "middle", size: SIZE.min });
    f.note(cx, y + H - 20, p.by, { anchor: "middle" }); });
});
