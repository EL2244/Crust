import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "The two halves of identifiable abort in unaided Moulin. Before the final check a run has not touched the key, so after a failure each party opens its replay seed, and the coordinator replays each party. At the check a party signs and erases its seed. After it no seed opens: an attempt gives a signature, a rejection that a second check value confirms, or an audit in which each party proves that its messages fit its committed shares." }, (f) => {
  const cx = 190, w = 300, o = { w, size: SIZE.small }, rx = 510, r = { w: 190, size: SIZE.small };
  f.panel(20, 20, 600, 176, { tone: "budget" });
  f.text(36, 44, "no key yet: open", { tone: "budget", weight: 600, size: SIZE.small });
  const a = f.step(cx, 84, "**preprocessing** from a replay seed", { ...o, tone: "encrypted" });
  const b = f.step(cx, 154, "**commit** to shares and dithers", { ...o, tone: "secret" });
  const rep = f.step(rx, 119, "open the seeds, **replay** each party", { ...r, tone: "public" });
  const g = f.gate(cx, 240, "**final check**: sign, erase the seed", { size: SIZE.small, hard: true, w });
  f.panel(20, 290, 600, 256, { tone: "shared" });
  f.text(36, 314, "key loaded: prove", { tone: "shared", weight: 600, size: SIZE.small });
  const c = f.step(cx, 354, "load the key, then four rounds", { ...o, tone: "shared" });
  const s = f.value(92, 446, "signature", "public", { size: SIZE.small });
  const m = f.value(262, 446, "rejection: $\\delta_0 = 0$", "public", { size: SIZE.small });
  const call = f.step(rx, 416, "**audit**: prove that messages fit the commitments", { ...r, tone: "secret", hard: true });
  f.text(177, 490, "nobody is blamed", { size: SIZE.small, anchor: "middle" });
  const out = f.step(rx, 506, "excludes a cheater or clears the attempt", { ...r, dash: "4 3" });
  f.arrow(a.bottom, b.top); f.arrow(b.bottom, g.top); f.arrow(g.bottom, c.top); f.text(cx + 8, 275, "pass", { size: SIZE.small });
  f.arrow(g.right, rep.bottom, { via: [[rx, 240]] }); f.text(430, 230, "fail", { size: SIZE.small, anchor: "middle" });
  f.arrow([110, c.b], [s.cx, s.t - 6]); f.arrow([250, c.b], [m.cx, m.t - 6]);
  f.arrow(c.right, call.top, { via: [[rx, 354]] }); f.text(430, 344, "suspect", { size: SIZE.small, anchor: "middle" }); f.arrow(call.bottom, out.top);
});
