// Times the cases of a wasm module. Runs in node, bun and browsers. Returns lines as main.rs prints them.
async function bench(bytes, filter) {
  const e = (await WebAssembly.instantiate(bytes, {})).instance.exports, out = [];
  for (let i = 0; i < e.count(); i++) {
    const p = e.name_ptr(i), n = e.name_len(i);
    const name = new TextDecoder().decode(new Uint8Array(e.memory.buffer, p, n).slice());
    if (!name.includes(filter)) continue;
    e.setup(i);
    const first = BigInt.asUintN(64, e.run(1)).toString(16).padStart(16, "0");
    const time = n => { const t = performance.now(); e.run(n); return performance.now() - t; };
    let reps = 1, best = Infinity;
    while (time(reps) < 10) reps *= 2;
    // The pauses let the engine install optimised code.
    const start = performance.now();
    for (let r = 0; r < 30 && (r < 4 || performance.now() - start < 1500); r++) { await new Promise(f => setTimeout(f, r < 5 ? 30 : 0)); best = Math.min(best, time(reps) / reps * 1e3); }
    out.push(name + "\t" + best.toFixed(3) + "\t" + first);
  }
  return out.join("\n");
}
if (typeof module != "undefined") module.exports = bench;
