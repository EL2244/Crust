// The design space in one screen, with a second question under hide and open: who prepares the nonce?
import { figure } from "./kit.mjs";
import { D, B, bytes, time, wall } from "./designs.mjs";

// The rungs in words. A design names what its machinery adds on the far rungs.
const assumes = (d, far) => { const { core, machinery, hash } = d.rung, any = hash === "plain";
  if (far && machinery !== "4b") return far;
  if (core === "classical") return "one-more discrete\nlogarithms";
  const head = core === "1" ? "ML-DSA" + (any ? ", any hash" : "") : core === "2" ? (any ? "ML-DSA, any hash\n+ its own MLWE" : "ML-DSA's MLWE") : "MLWE at\nother sizes";
  if (core === "3" && machinery === "4a") return "MLWE, other sizes\n+ ring-LWE";
  return machinery === "1" || !machinery ? head : machinery === "4b" ? head + far : head + "\n+ ring-LWE"; };

// Forms that meet a weaker goal are outlined.
const SHORT = ["rime-ramp-7", "rime-earned-87", "glaze-samples", "glaze-samples-87"];

export default figure({ alt: "A tree of decisions that starts from what the verifier checks. Under one long-term key a group can skip the rejection test, and the key leaks, or split it among a few signers (Rime), among more under an honest majority (Rime on a ramp), or among many for a short life (Rime with earned responses). To hide or open the test for many signers, someone prepares a nonce that the corrupt parties cannot predict: an honest majority (majority Moulin, Frazil for large groups and Gyre), a majority on seeds (Pingo, Serac, Frazil, Yedoma and Nunatak on cores), three or four parties (Nunatak, Ogive and the stateless signer), helpers (helped Moulin, helped Gyre, Pingo for helpers and Frazil for outside signers), the signers alone (unaided Moulin, Moulin in blocks and Glaze), or an encrypted seed (Graupel). Short-lived keys skip the test safely (Nilas), and signatures under separate keys travel as a list or inside one proof (Moraine). Each row gives corrupt parties, bytes and assumptions, with FROST at 96 bytes on top and its setting marked as empty." }, (f) => {
  const X = [24, 52, 80], CH = 206, FX = 190, CO = 411, BY = 488, AS = 499, SW = 4.5, R = 10, ROW = 38, S = 14;
  let y = 22; const lines = [], panels = [], small = { size: S, color: "ink2", leading: 1.1 };
  const elbow = (x0, y0, x1, y1, tone) => lines.push(() => f.path("M" + x0 + " " + y0 + "V" + (y1 - R) + "Q" + x0 + " " + y1 + " " + (x0 + R) + " " + y1 + "H" + x1, { stroke: tone, sw: SW, layer: "back" }));
  const run = (x0, x1, yy, tone, dash) => lines.push(() => f.line([x0, yy], [x1, yy], { stroke: tone, sw: SW, layer: "back", dash, cap: "butt" }));
  const station = (x, yy, s) => { f.circle(x, yy, 8, { fill: "bg", stroke: "ink", sw: 3, layer: "top" }); f.text(x + 16, yy, s, { size: 16 }); return [x, yy]; };
  const ask = (from, s, gap) => { y += gap; elbow(from[0], from[1], X[1], y, "ink2"); return station(X[1], y, s); };
  const facts = (name, fam, id, note, far) => { const d = D[id]; let r;
    if (fam === "classical") { r = f.rect(CH, y - 13, 72, 26, { fill: "bg", stroke: "ink2", sw: 1.3, dash: "4 3", r: 13 }).r; f.text(CH + 36, y, name, { size: S, weight: 600, anchor: "middle" }); }
    else r = f.chip(CH, y, name, fam, { size: S, h: 26, anchor: "start", soft: SHORT.includes(id) }).r;
    if (Array.isArray(note)) { const two = note[2] ? 8 : 0; const v = f.text(r + 8, y - two, note[0], { size: 15, weight: 700, tone: note[1] }); if (note[3]) f.text(v.r + 6, y - two, note[3], small); if (two) f.text(r + 8, y + two + 1, note[2], small); }
    else if (note) f.text(r + 7, y, note, small);
    if (d.f !== undefined) f.text(CO, y, String(d.f), { size: 15, anchor: "middle", weight: 600 });
    f.text(BY, y, bytes((d.reads ?? d.bytes).value), { size: 15, anchor: "end", weight: 600 });
    f.text(AS, y, assumes(d, far), { size: S, leading: 1.1 }); };
  const branch = (from, s, tone, o = {}) => { y += o.gap ?? ROW; elbow(from[0], from[1], from[0] + 20, y, "ink2"); run(from[0] + 18, CH + (o.stop ? 0 : 8), y, tone, o.dash);
    f.text(from[0] + 24, y, s, { size: 15, halo: "panel" }); return y; };
  const also = (from, yy, s) => f.text(from[0] + 24, yy + 11, s, { ...small, v: "top", width: FX - from[0] - 32 });
  const fork = (y0, tone, stop, gap = ROW) => { y += gap; elbow(FX, y0, CH + (stop ? 0 : 8), y, tone); };
  const barred = (firm, why) => { wall(f, CH, y - 11, 12, 22, firm); f.text(CH + 20, y, why, { size: S, color: "ink2", leading: 1.1 }); };
  const group = (top, pad = 24) => panels.push([top - 19, y + pad]);
  const num = (v) => v.toLocaleString("en-US");

  f.text(20, y, "**17 of 25** parties sign", { size: 16 });
  f.text(CO, y, "corrupt", { ...small, anchor: "middle" }); f.text(BY, y, "sends", { ...small, anchor: "end" }); f.text(AS, y, "assumes", small);
  y += 32; f.text(20, y, "the yardstick", { size: 15, color: "ink2" }); facts("FROST", "classical", "frost", "classical");
  y += 38; const q1 = station(X[0], y, "**What does the verifier check?**");

  const q2 = ask(q1, "**One long-term key.** What becomes of the rejection test?", 38);
  let y0 = branch(q2, "**skip** it", "budget", { stop: true, gap: 32 }); barred(true, "the key leaks: to an observer after $2^{30}$ to $2^{39}$\nresponses, to signers sooner"); also(q2, y0, "TALUS caps it");
  y0 = branch(q2, "**split** it", "secret", { gap: 44 }); facts("Rime", "rime", "rime", "at 3 of 5"); also(q2, y0, "Mithril");
  fork(y0, "secret", false, 34); facts("Rime", "rime", "rime-ramp-7", "on a ramp,\nat 7 of 10");
  fork(y0, "secret", false, 38); facts("Rime", "rime", "rime-earned-87", "earned, on 87,\n$2^{44}$ attempts");
  fork(y0, "secret", true, 38); barred(false, "if 16 cheat, key-free proofs on fresh pieces\nneed " + B.attempts17 + " or more attempts with no steering");
  // The second question. Its branches start further in, and the colour of each says the verb.
  y += 40; elbow(q2[0], q2[1], X[2], y, "ink2"); f.circle(X[2], y, 8, { fill: "bg", stroke: "ink", sw: 3, layer: "top" });
  const h = f.text(X[2] + 16, y, "**hide**", { size: 16, color: f.tone("shared").text ?? "shared" }), o1 = f.text(h.r + 5, y, "or", { size: 16 }), p = f.text(o1.r + 5, y, "**open**", { size: 16, color: f.tone("public").text ?? "public" });
  f.text(p.r + 5, y, "it. **Who prepares the nonce?**", { size: 16 });
  const q5 = [X[2], y];
  const who = (s, tone, gap = ROW) => { y += gap; elbow(q5[0], q5[1], q5[0] + 18, y, "ink2"); run(q5[0] + 16, CH + 8, y, tone); f.text(q5[0] + 22, y, s, { size: S, halo: "panel", leading: 1.05 }); return y; };
  const hide = (s) => ["hide", "shared", s], open = (s) => ["open", "public", s];
  // One answer to the question, with its designs: name, family, row, remark.
  const answer = (s, rows, gap) => rows.forEach(([name, fam, id, say, far], i) => { const verb = fam === "gyre" ? open : hide, tone = fam === "gyre" ? "public" : fam === "graupel" ? "encrypted" : "shared";
    if (i) fork(y0, tone); else y0 = who(s, tone, gap); facts(name, fam, id, verb(say), far); });
  const remark = (s, lines = 1) => { y += 18 + 8 * lines; f.text(CH + 4, y, s, small); y += 8 * (lines - 1) - 4; };
  answer("an honest\nmajority", [["Moulin", "moulin", "moulin-majority", "any 17"], ["Moulin", "moulin", "moulin-packed", "packed"], ["Frazil", "moulin", "frazil-large", "large groups"], ["Gyre", "gyre", "gyre", "short masks"]], 40);
  answer("a majority,\non seeds", [["Pingo", "joint", "pingo", "local pieces"], ["Serac", "moulin", "serac", "on cores"], ["Frazil", "moulin", "frazil", "on tables"], ["Yedoma", "moulin", "yedoma", "standard tests"], ["Nunatak", "gyre", "nunatak-cores", "on cores"]]);
  remark("all 25 prepare the last four, and stay online in Yedoma");
  answer("three or\nfour parties", [["Nunatak", "gyre", "nunatak", "2 of 3"], ["Ogive", "joint", "ogive", "2 of 3, all online"], ["stateless", "gyre", "stateless", "3 of 4"]]);
  answer("helpers", [["Moulin", "moulin", "moulin-helped", "13 of 25"], ["Gyre", "gyre", "gyre-helped", "13 of 25"], ["Pingo", "joint", "pingo-helpers", "13 of 25"], ["Frazil", "moulin", "frazil-outside", "outside signers"]]);
  remark("Frazil's 25 helpers hold the key, tolerate 8 corrupt and\nsend " + bytes(Math.round(D["frazil-outside"].helper.value / 1e3 + 1e-9) * 1e3) + " each", 2);
  answer("the signers\nalone", [["Moulin", "moulin", "moulin-unaided", "unaided", "MLWE, other sizes\n+ ring-LWE"], ["Moulin", "moulin", "moulin-blocks", "in blocks", "MLWE, other sizes\n+ ring-LWE"], ["Glaze", "joint", "glaze", "at 7 of 10"], ["Glaze", "joint", "glaze-samples", "on samples"], ["Glaze", "joint", "glaze-samples-87", "samples, on 87"]]);
  answer("an encrypted\nseed", [["Graupel", "graupel", "graupel", time(D.graupel.work.value) + " of work", ", ring-LWE\n+ circular security"]]);
  remark("it also assumes LWE at other sizes and a correct evaluator,\nand was run on a dealt key", 2);
  y += 33; f.text(q5[0] + 22, y, "Published ones known to us all hide: Quorus, Beskar, Triptych, SHIELD, THED.", small);
  branch(q2, "**empty**", "ink3", { gap: 40, dash: "6 5" }); f.rect(CH, y - 21, 622 - CH, 42, { fill: "bg", stroke: "ink", sw: 1.6, dash: "5 4", r: 14 });
  f.text(CH + 13, y - 9, "FROST's corner", { size: 15, weight: 700 }); f.text(CH + 13, y + 9, "no helpers, milliseconds", small); f.text(CO, y, "16", { size: 15, anchor: "middle", weight: 600 }); f.text(BY, y, "few kB", { size: 15, anchor: "end", weight: 600 });
  fork(y, "ink3", true, 46); barred(true, "one round, hashed in the clear, needs\n" + B.oneRound + " more bits of choice");
  group(q2[1], 26);

  const q3 = ask(q1, "**Short-lived keys.** Skip the test, and end the key.", 50);
  branch(q3, "its makers vouch", "budget", { gap: 38 }); facts("Nilas", "short", "nilas", num(Math.round(B.nilasLife / 100) * 100) + " uses\nper key");
  group(q3[1]);

  const q4 = ask(q1, "**Separate keys.** How do signatures travel?", 52); f.text(BY, y, "verifier reads", { ...small, anchor: "end" });
  branch(q4, "as a list", "stock", { gap: 36 }); facts("list", "list", "plain-list", num(D["plain-list"].signers) + " signatures");
  branch(q4, "as in BLS", "ink3", { stop: true, gap: 34 }); barred(true, "about " + B.aggregate + " B per signer, while SHAKE is a black box");
  y0 = branch(q4, "in a proof", "stock", { gap: 38 }); facts("Moraine", "aggregate", "moraine-flat", "flat, " + num(D["moraine-flat"].signers) + "\nsignatures", "ML-DSA, and an\noracle of its own");
  fork(y0, "stock"); facts("Moraine", "aggregate", "moraine-two-layer", "merged once,\n" + num(D["moraine-two-layer"].signers), ", MLWE\n+ a hash game");
  group(q4[1], 26);
  f.text(36, y + 36, "The shape and colour of a name mark its family. An outline marks a weaker goal: restarts end the ramp's key, earned responses have a short life, and Glaze on samples counts set-ups (its bytes are for a first signature). *On 87* means ML-DSA-87's verifier and a narrower key, at or above ML-DSA-65's level by an estimate. Moraine's proofs stand at the 128-bit level.", { ...small, v: "top", width: 586, leading: 1.25 });

  for (const [a0, b0] of panels) f.panel(36, a0, 594, b0 - a0);
  lines.reverse().forEach((g) => g());
});
