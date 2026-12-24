// Locators: the chart in small with one place lit, and the answers to the questions that lead there.
import { figure } from "./kit.mjs";
import { VERB, VERB_NAME, standing, question } from "./atlas-marks.mjs";
import { coast, smooth } from "./atlas-coast.mjs";
import { A, PARTLY, EARNED, RELY, ROWS, PLACES, sheet, chart, star } from "./atlas-sheet.mjs";

const Q = Object.fromEntries(A.questions.map((q) => [q.id, q])), name = (q, o) => Q[q].options.find((x) => x.id === o).name;
const ONE = "one standard signature", ANY = "any of the four", JOINT = "in shares, or in ciphertexts";
// lit picks the places, only lists the designs to name, say answers the questions, and alt ends the alt text of a locator in the tour.
const LASTS = name("life", "lasts"), SHARES = name("nonce", "shares");
const HERE = {
  skip: { lit: /^(lasts|ends)\.skip/, only: "nilas freshet talus", say: { verifier: ONE, life: "barred if it lasts, so it ends", rely: ANY, test: "skip", nonce: "held in any way" } },
  split: { lit: /^lasts\.split/, only: "rime mithril pebble ml-dsaas", say: { verifier: ONE, life: LASTS, rely: ANY, size: "few; many short of the goal", test: "split", nonce: "in short pieces" } },
  hide: { lit: /^lasts\.hide/, only: "moulin-majority frazil graupel glaze pingo quorus trilithium thed", say: { verifier: ONE, life: LASTS, rely: ANY, test: "hide", nonce: "in pieces, shares or ciphertexts" } },
  publish: { lit: /^lasts\.publish/, only: "gyre nunatak stateless-four", say: { verifier: ONE, life: LASTS, rely: ANY, test: "open", nonce: JOINT } },
  separate: { lit: /^separate/, only: "list-certificate moraine-flat compact-certificates", say: { verifier: "a signature from each, or a proof", travel: "a list, a sample or a proof", merge: "never, once or more" } },
  chain: { lit: /^(lasts\.(hide|publish)\.shares|ends\.skip\.(vouch|root))\.majority|^separate\.(all|inside)/, only: "list-certificate freshet frazil moulin-majority gyre moraine-two-layer",
    say: { verifier: "a list, a proof or one signature", life: "it lasts, or it ends", rely: "a majority, as the chain does", test: "skip, hide or open" } },
  "tour-4": { alt: "split, on a nonce in pieces", lit: /^lasts\.split\.(few|many)/, only: "rime mithril pebble", say: { verifier: ONE, life: LASTS, rely: "nobody, then more", size: "few; many meet a lower bound", test: "split", nonce: "in short pieces" } },
  "tour-5": { alt: "hide, on a nonce in shares or ciphertexts", lit: /^lasts\.hide\.(shares|cipher)\.(?!corner)/, only: "moulin-majority quorus quorus-2 trilithium shield", say: { verifier: ONE, life: LASTS, rely: "left to sections 7 to 9", test: "hide, by its tests or one number", nonce: JOINT } },
  "tour-6": { alt: "open, on a nonce in shares", lit: /^lasts\.publish\.shares\.(?!corner)/, only: "gyre", say: { verifier: ONE, life: LASTS, rely: "left to sections 7 to 9", test: "open", nonce: SHARES } },
  "tour-7": { alt: "hide and open on shares, with an honest majority, helpers or an outsider", lit: /^lasts\.(hide|publish)\.shares\.(outsider|majority|helped)/, only: "moulin-majority gyre quorus", say: { verifier: ONE, life: LASTS, rely: "a majority, holders or outsiders", test: "hide or open", nonce: SHARES } },
  "tour-8": { alt: "hide and open on shared seeds", lit: /^lasts\.((hide|publish)\.shares\.(majority|helped)|hide\.(few|many)\.majority|hide\.shares\.outsider)/, only: "nunatak ogive pingo serac frazil yedoma stateless-four", say: { verifier: ONE, life: LASTS, rely: "a majority that shares seeds", test: "hide or open", nonce: "in shares, or in checked pieces" } },
  "tour-9": { alt: "hide, open and split with nobody to rely on", lit: /^lasts\.((hide|publish)\.(shares|cipher)|(hide|split)\.many)\.unaided/, only: "moulin-unaided glaze-lasting-levers rime-earned graupel triptych thed", say: { verifier: ONE, life: LASTS, rely: name("rely", "unaided"), test: "hide, open or split", nonce: "in shares, ciphertexts or pieces" } },
  "tour-10": { alt: "keys that end", lit: /^ends\.skip/, only: "nilas freshet talus", say: { verifier: ONE, life: "it ends: a cap, vouches or a root", rely: ANY, test: "skip", nonce: "held in any way" } },
  "tour-13": { alt: "separate keys", lit: /^separate\.(beside|inside)/, only: "moraine-flat zz26 geode", say: { verifier: "a proof of many signatures", travel: "a proof, hash outside or inside", merge: "never, once or more" } },
};
const NAME = { "stateless-four": "the stateless signer", "list-certificate": "lists of votes", "glaze-lasting-levers": "Glaze on samples", "rime-earned": "earned responses" };
const REGION = { skip: "skip the test", split: "split the test", hide: "hide the test", publish: "open the test", separate: "separate keys", chain: "the cells that serve a chain" };
const WORD = { verifier: "Verifier", life: "Key", rely: "Relies on", size: "Signers", test: "Test", nonce: "Nonce", travel: "Travels", merge: "Merges" };
const HIGH = { "lasts.skip.any": 11, "lasts.split.few": 9, "lasts.split.many": 9, "lasts.hide.few": 7, "lasts.hide.many": 8, "lasts.hide.shares": 10, "lasts.hide.cipher": 9, "lasts.publish.few": 5, "lasts.publish.many": 5, "lasts.publish.shares": 9, "lasts.publish.cipher": 6 };

export function here(id) {
  const h = HERE[id], lit = PLACES.filter((p) => h.lit.test(p.id) && !(p.look === "void" && p.id.endsWith("corner")));
  const all = lit.filter((p) => standing(p.look)).flatMap((p) => p.entries).concat(EARNED), picked = h.only.split(" ").map((x) => { const e = all.find((y) => y.scheme === x && !y.idea); if (!e) throw new Error(x + " stands in no place of here-" + id); return e; });
  const names = (list) => [...new Set(list.map((e) => NAME[e.scheme] ?? (e.kind === "published" ? "*" + [e.name, e.qual].filter(Boolean).join(" ") + "*" : e.name)))], held = names(picked.filter((e) => !e.short)), short = names(picked.filter((e) => e.short));
  const alt = "A small chart of the design space, with " + (h.alt ? "the cells of this section lit: " + h.alt : "this region lit: " + REGION[id]) + ".";
  return figure({ w: 640, pad: 6, alt }, (f) => {
    const X = [82, 116, 150, 184, 218, 240], k = 0.4;
    const S = sheet({ X, isles: [[82, 114], [122, 161], [161, 200], [200, 240]], top: 29, gaps: [8, 4, 7], band: 0.5, H: (r) => HIGH[r.id] ?? (r.land === "ends" ? (r.verb === "skip" ? 6 : 5) : r.land === "separate" ? 8.5 : 5) }), frame = [6, 6, 254, S.bottom + 8];
    const shape = chart(f, S, frame, k), [edge] = coast(lit.map((p) => { const r = S.R[p.id]; return [r[0], r[1] - S.band / 2, r[2], r[3] + S.band / 2]; }), { levels: [-0.6], amp: 0, soft: 1.5, step: 0.5 });
    f.put('<path fill-rule="evenodd" opacity="0.5" fill="' + f.c.bg + '" d="M' + frame[0] + " " + frame[1] + "H" + frame[2] + "V" + frame[3] + "H" + frame[0] + "Z" + smooth(edge) + '"/>');
    for (const p of lit) if (standing(p.look)) f.path(smooth(coast([S.R[p.id]], { levels: [1], amp: 0.5, wave: 12, soft: 0.5, step: 0.5, seed: 4, eps: 0.25 })[0]), { fill: p.look === "published" ? "ink2" : f.tone(p.tone).line, sw: 0, opacity: { short: 0.6, idea: 0.22 }[p.look] });
    { const r = S.R[PARTLY], on = lit.some((p) => p.id === PARTLY); f.rect(r[0] + 1.5, (r[1] + r[3]) / 2, r[2] - r[0] - 3, (r[3] - r[1]) / 2 - 0.8, { fill: f.tone(VERB.split).line, r: 1, opacity: on ? 0.6 : 0.2 }); }
    f.path(smooth(edge), { stroke: "ink", sw: 2 }); f.rect(frame[0], frame[1], frame[2] - frame[0], frame[3] - frame[1], { stroke: "ink2", sw: 1.2, r: 0 });
    star(f, (X[4] + X[5]) / 2, S.Y["lasts.hide.shares"][1], 7.5);
    const label = (s, a, b, re, tone) => { const on = lit.some((p) => re.test(p.id)); f.text(12, (a + b) / 2, s, { size: 14, weight: on ? 700 : 400, ...(on && tone ? { tone } : { color: on ? "ink" : "ink2" }) }); };
    for (const v of Object.keys(VERB)) { const r = ROWS.lasts.filter((x) => x.verb === v); label(VERB_NAME[v], S.Y[r[0].id][0], S.Y[r[r.length - 1].id][1], new RegExp("^lasts\\." + v), VERB[v]); }
    label("keys end", ...S.span.ends, /^ends/); label("separate", ...S.span.separate, /^separate/); label("own rule", ...S.span.own, /^own/);
    const cols = RELY.filter((c) => lit.some((p) => p.id.endsWith("." + c)));
    if (cols.length === 2 && RELY.indexOf(cols[1]) - RELY.indexOf(cols[0]) === 1) f.text(X[RELY.indexOf(cols[1])], 17, cols.join(", "), { size: 14, weight: 700, anchor: "middle" });
    else if (cols.length && cols.length < 3) for (const c of cols) { const j = RELY.indexOf(c); f.text((X[j] + X[j + 1]) / 2, 17, c, { size: 14, weight: 700, anchor: "middle" }); }
    else { const a = f.text(X[0] - 2, 17, "outsider", { size: 14, color: "ink2" }), b = f.text(X[4] + 8, 17, "unaided", { size: 14, color: "ink2", anchor: "end" }); f.line([a.r + 6, 17.5], [b.l - 6, 17.5], { stroke: "ink3", sw: 1.2, dash: "0.1 4" }); }
    const rows = Object.entries(h.say), step = rows.length > 5 ? 23.5 : 25, top = (frame[1] + frame[3]) / 2 - (rows.length + 2) * step / 2 + step / 2 - (held.join(", ").length > 30 ? 8 : 0) - (short.length ? 20 : 0);
    f.text(274, top - 2, "You are here", { size: 17, weight: 700 });
    rows.forEach(([q, a], i) => { const y = top + (i + 1) * step; question(f, 274, y, Q[q].n); f.text(310, y, WORD[q], { size: 14, color: "ink2" }); f.text(384, y, a, { size: 15 }); });
    const y = top + (rows.length + 1) * step; f.text(310, y, "Held by", { size: 14, color: "ink2" }); const by = f.text(384, y - 7, held.join(", "), { size: 15, weight: 600, v: "top", width: 248, leading: 1.25 });
    if (short.length) f.text(384, by.b + 5, "short of the goal: " + short.join(", "), { size: 14, color: "ink2", v: "top", width: 248, leading: 1.25 });
  });
}
