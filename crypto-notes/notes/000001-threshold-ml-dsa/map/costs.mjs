#!/usr/bin/env node
// Renews the measured costs in data.json from the benchmark pages, and prints each value that moves. Use: node costs.mjs [--check]
//
// A cost names its run in the field run, as PAGE#SETTING under benchmarks/. Its value, its online bytes and its work are renewed where
// they are marked as measured: from the line of benchmarks/README.md that links the run, which is scaled to the pass rate of the design,
// or else from the rows of the page, unless the cost is marked as scaled. An entry of a cell follows the cost that it repeats.
import fs from "node:fs";

const read = (file) => fs.readFileSync(new URL(file, import.meta.url), "utf8");
const data = JSON.parse(read("data.json")), check = process.argv.includes("--check");
const UNIT = { B: 1, kB: 1e3, MB: 1e6, GB: 1e9, "µs": 1e-3, ms: 1, s: 1e3 };
const number = (cell) => { const m = /^([\d.,]+)(?: (\S+))?/.exec(cell ?? ""); return m ? +(m[1].replaceAll(",", "") * (UNIT[m[2]] ?? 1)).toPrecision(3) : undefined; };
const cells = (line) => line.replace(/^\| | \|$/g, "").split(" | ");
// The columns of the tables and the rows of the pages that hold each quantity.
const COLUMN = { "bytes-later": ["Sent"], "bytes-online": ["Sent online"], "rounds-online": ["Rounds online"], "cpu-party": ["Party time"],
  "verify-bytes": ["Verifier reads", "Certificate", "Size"] };
const lines = new Map();
let head = [];
for (const line of read("../benchmarks/README.md").split("\n")) {
  const link = /^\| \[[^\]]*\]\((designs\/[^)]*#[^)]*)\)/.exec(line)?.[1].replace(/-\d\.md#/, ".md#");
  if (/^\| Design \|/.test(line)) head = cells(line);
  else if (link && !lines.has(link)) lines.set(link, Object.fromEntries(cells(line).map((cell, i) => [head[i], cell])));
}
// A long page has further parts, which bear a number.
const parts = (page) => ["", "-2", "-3", "-4", "-5"].map((n) => "../benchmarks/" + page.replace(/(-\d)?\.md$/, n + ".md")).filter((part) => fs.existsSync(new URL(part, import.meta.url)));
let faults = 0, moved = 0;
function measured({ run, scaled }, what) {
  const [page, setting] = run.split("#"), line = lines.get(run.replace(/-\d\.md#/, ".md#")), column = COLUMN[what]?.find((name) => line?.[name]);
  const row = column || scaled ? null : parts(page).flatMap((part) => read(part).split("\n")).find((x) => x.includes('id="' + what + "-" + setting + '"'));
  const value = number(column ? line[column] : row && cells(row)[1]);
  if (value === undefined) { console.log("fault: no value of " + what + " for " + run); faults++; }
  return value;
}
for (const scheme of data.schemes) {
  for (const cost of scheme.costs.filter((x) => x.run)) {
    const same = (x) => x.scheme === scheme.id && x.t === cost.t && x.n === cost.n && x.f === cost.f;
    const entries = data.cells.flatMap((cell) => [...(cell.entries ?? []), ...(cell.best ?? [])]).filter(same);
    for (const [field, how, what, copies] of [["value", "how", cost.what, cost.what === "rounds-online" ? ["rounds"] : cost.what === "verify-bytes" ? ["bytes", "value", "reads"] : ["bytes", "value"]],
      ["online", "online_how", "bytes-online", ["online"]], ["work", "work_how", "cpu-party", []]]) {
      if (cost[field] === undefined || cost[how] !== "measured") continue;
      const old = cost[field], now = measured(cost, what);
      // A value stays if the page prints it, at three digits or at the digits that the value has.
      if (now === undefined || +old.toPrecision(3) === now || +now.toPrecision(2) === old) continue;
      console.log(scheme.id + ", " + cost.t + " of " + cost.n + ", " + what + ": " + old + " becomes " + now);
      moved++;
      cost[field] = now;
      for (const entry of entries) for (const copy of copies) if (Math.abs(entry[copy] / old - 1) < 0.005) entry[copy] = now;
    }
  }
}
console.log(moved + " values moved, " + faults + " faults");
if (moved && !check && !faults) fs.writeFileSync(new URL("data.json", import.meta.url), JSON.stringify(data) + "\n");
process.exit(faults || (check && moved) ? 1 : 0);
