// Writes atlas.json, the part of map/data.json that the plates of the atlas draw. Usage: node atlas.mjs
import fs from "node:fs";

const data = JSON.parse(fs.readFileSync(new URL("../../../map/data.json", import.meta.url), "utf8"));
const without = (x, names) => Object.fromEntries(Object.entries(x).filter(([k]) => !names.split(" ").includes(k)));
const untypeset = (x) => Array.isArray(x) ? x.map(untypeset)
  : x && typeof x === "object" ? Object.fromEntries(Object.entries(x).filter(([k]) => !k.endsWith("_html")).map(([k, v]) => [k, untypeset(v)])) : x;
const bounds = (cell) => (cell.bounds ?? []).map((b) => typeof b === "number" ? data.covers[b] : b).filter((b) => b.named || b.whole)
  .map((b) => without(b, "needs not rule named"));
// The lists name the fields that only the interactive page reads. An entry marked hide has no row in map.md and is not drawn.
const atlas = untypeset({
  ...without(data, "schemes attrs regimes rules made words security_key works shared covers math"),
  cells: data.cells.map((cell) => ({ ...without(cell, "region inherits best bounds see"), bounds: bounds(cell), ...(cell.entries && { entries: cell.entries.filter((e) => !e.hide) }) })),
  bounds: data.bounds.map((b) => without(b, "doors also under line credits")),
});
const rows = (v) => Array.isArray(v) ? "[\n" + v.map((x) => JSON.stringify(x)).join(",\n") + "\n]" : JSON.stringify(v);
fs.writeFileSync(new URL("atlas.json", import.meta.url), "{\n" + Object.entries(atlas).map(([k, v]) => JSON.stringify(k) + ": " + rows(v)).join(",\n") + "\n}\n");
