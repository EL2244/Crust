// Writes the table of circuits and engines in tour.md: columns are the signing circuits, and rows say who prepares the nonce. Run: node preparers.mjs
import fs from "node:fs";
import { D, PUBLISHED, bytes, time, rounds } from "../designs.mjs";

const b = (d) => bytes(d.bytes.value), about = (d) => (d.bytes.how === "estimated" ? "≈" : "") + b(d), bold = (id) => "**" + about(D[id]) + "**";
const pr = (id) => bold(id) + ", " + rounds(D[id]) + " rounds", rg = (id) => D[id].rung.core + " / " + D[id].rung.machinery;
const pub = (id, name) => "*" + name + "* " + bytes(PUBLISHED[id].bytes), kB = (v) => Math.round(v.value / 1e3) + " kB", work = (id) => time(D[id].work.value) + " of work";
const ours = (name, id, price, ...more) => ["**" + name + "** (" + rg(id) + ") " + price, ...more].join("; "), only = (...more) => more.join("; "), idea = (s) => "idea: " + s;
const rows = [
  ["an honest majority", "any 9 of 25", only(pub("quorus", "Quorus"), pub("beskar", "Beskar") + " on a fuller count (15 sign)", idea("the tests on Shamir shares")),
    ours("majority Moulin", "moulin-majority", pr("moulin-majority"), "packed: " + b(D["moulin-packed"]), "Frazil for large groups: " + b(D["frazil-large"]), idea("two or three rounds")),
    ours("Gyre", "gyre", pr("gyre"), "band opening (" + rg("gyre-band") + "): " + b(D["gyre-band"]), idea("robust packing"))],
  ["all 25, on seeds", "any 9 of 25", ours("Yedoma", "yedoma", pr("yedoma"), work("yedoma"), "all 25 online"),
    ours("Frazil", "frazil", pr("frazil"), work("frazil"), "Serac: " + b(D.serac) + ", " + rounds(D.serac) + " rounds"),
    ours("Nunatak on cores", "nunatak-cores", pr("nunatak-cores"), work("nunatak-cores"), "hash programmed", idea("a form that does not program it"))],
  ["helpers with key shares", "any 9 of 25 (9 sign), or 13 if 13 sign", ours("Yedoma", "yedoma-helped", bold("yedoma-helped"), "13 approve, 12 corrupt, all 25 online"),
    ours("helped Moulin", "moulin-helped-9", pr("moulin-helped-9"), "if 13 sign: " + b(D["moulin-helped"]) + ", or Frazil " + about(D["frazil-few"])),
    ours("helped Gyre", "gyre-helped-9", pr("gyre-helped-9"), "if 13 sign: " + b(D["gyre-helped"]))],
  ["outside helpers", "all 17 signers, or $`h + 1`$ helpers", only(pub("trilithium", "Trilithium") + " (two sign; the helper sends 380 MB)"),
    ours("Frazil", "frazil-outside", pr("frazil-outside"), "25 helpers hold the key and send " + kB(D["frazil-outside"].helper) + " each", idea("Moulin with them")),
    ours("helped Gyre", "gyre-outside", pr("gyre-outside"), "25 helpers with no key send " + bytes(D["gyre-outside"].helper.value) + " each", idea("the stored value"))],
  ["three parties", "any 2 of 3 (2 sign)", ours("Yedoma", "yedoma-3", bold("yedoma-3"), "all 3 online"), ours("helped Moulin", "moulin-helped-3", pr("moulin-helped-3")),
    ours("Nunatak", "nunatak", pr("nunatak"), "one signer relays", bytes(D.nunatak.direct.value) + " on direct links, by count")],
  ["seeds and the message", "any 2 of 4 (3 sign)", idea("Yedoma with no state"), idea("Frazil with no state"), ours("stateless signer", "stateless", pr("stateless"), "run on a dealt key")],
  ["the signers alone", "all 17 signers", only("*Triptych*, 16 sign, over " + bytes(PUBLISHED.triptych.bytes), "*SHIELD*, 5 sign, over " + bytes(PUBLISHED.shield.bytes)),
    ours("unaided Moulin", "moulin-unaided", pr("moulin-unaided"), "in blocks of " + bytes(D["moulin-blocks"].block.value) + ": " + b(D["moulin-blocks"]), "ideas: blocks on modules, a lasting engine key"),
    "ideas: Gyre on the engine of unaided Moulin, Nunatak on oblivious transfer"],
  ["an encrypted seed", "all 17 signers", only(pub("thed", "THED") + " (passive parties, ML-DSA-44)", idea("all of it under FHE")),
    ours("Graupel", "graupel", pr("graupel"), work("graupel"), "a table of 269 MB", "a dealt key", "ideas: no key cycle, robust"), // ideas/test-hidden/graupel.md
    idea("Gyre under encryption")],
];
const table = ["| Who prepares | Must not pool | Secret tests (hash left alone) | One scalar: Moulin (hash programmed) | Wrapped response: Gyre (hash left alone) |", "|---|---|---|---|---|",
  ...rows.map((r) => "| " + r.join(" | ").replace(/(\d) (k?B|MB|m?s)\b/g, "$1&nbsp;$2") + " |")].join("\n");
const page = new URL("../../../tour.md", import.meta.url), text = fs.readFileSync(page, "utf8");
const mark = /(<!-- preparers -->\n\n)[^]*?(\n\n<!-- end of preparers -->)/;
if (!mark.test(text)) throw new Error("no marks in tour.md");
fs.writeFileSync(page, text.replace(mark, (_, a, z) => a + table + z));
