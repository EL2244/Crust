// Times the cases of the wasm module. Runs in node and browsers. Returns lines as main.rs prints them.
// The argument is PASSES:PART:FILTER; PASSES may be "profile".
async function bench(bytes, arg) {
  const [passes, part, filter] = arg.split(":"), cases = [];
  const module = await WebAssembly.compile(bytes), out = [];
  const timed = f => { const t = performance.now(); f(); return (performance.now() - t) * 1e3; };
  const first = (await WebAssembly.instantiate(module, {})).exports, at = first.buffer(part.length);
  new Uint8Array(first.memory.buffer, at, part.length).set(new TextEncoder().encode(part));
  for (let g = 0; g < first.groups(); g++) {
    if (!first.part(g, at, part.length)) continue;
    const e = (await WebAssembly.instantiate(module, {})).exports, n = e.load(g);
    const raw = (p, n) => new Uint8Array(e.memory.buffer, p, n).slice(), text = (p, n) => new TextDecoder().decode(raw(p, n));
    out.push(text(e.sizes_ptr(), e.sizes_len()).trimEnd());
    if (g < 4) {
      // Linear memory of a fresh instance that checks the key and makes one request.
      const pk = raw(e.pk_ptr(), e.pk_len()), f = (await WebAssembly.instantiate(module, {})).exports, p = f.buffer(pk.length);
      new Uint8Array(f.memory.buffer, p, pk.length).set(pk);
      f.session(g, p, pk.length);
      out.push(text(e.name_ptr(0), e.name_len(0)).split(" ")[0] + " size wasm memory\t" + f.memory.buffer.byteLength);
    }
    for (let i = 0; i < n; i++) {
      const name = text(e.name_ptr(i), e.name_len(i));
      if (name.endsWith(filter)) cases.push({e, i, name, slow: name.endsWith("keygen") && g < 4 || name.endsWith("keys"),
        check: BigInt.asUintN(64, e.check(i)).toString(16).padStart(16, "0"), peak: e.peak()});
    }
  }
  if (passes == "profile") {
    // node only: the share of each function in the samples of V8's profiler.
    const s = new (require("inspector/promises").Session)(), hits = {};
    s.connect();
    await s.post("Profiler.enable");
    await s.post("Profiler.start");
    for (let r = 0; r < 4; r++) for (const {e, i} of cases) for (let k = 0; k < e.samples(i); k++) { e.prepare(i, k); e.go(); }
    for (const n of (await s.post("Profiler.stop")).profile.nodes) hits[n.callFrame.functionName] = (hits[n.callFrame.functionName] ?? 0) + n.hitCount;
    return Object.entries(hits).map(x => x.join("\t")).join("\n");
  }
  let quiet = Infinity;
  for (let pass = 0; pass < passes; pass++) for (const {e, i, name, slow, check, peak} of cases) {
    if (slow && pass >= 1) continue;
    const t = [], cal = [];
    // The pause lets the engine install optimised code.
    await new Promise(f => setTimeout(f, 5));
    for (let k = 0; k < e.samples(i); k++) {
      e.prepare(i, k);
      let now = timed(e.calib);
      cal.push(now.toFixed(1));
      // Wait a little for a quiet moment.
      for (let j = 0; j < 60 && now >= 1.1 * (quiet = Math.min(quiet, now)); j++) now = timed(e.calib);
      t.push((timed(e.go) / e.reps(i)).toFixed(2));
    }
    out.push([name, check, peak, cal.join(","), t.join(",")].join("\t"));
  }
  return out.join("\n");
}
if (typeof module != "undefined") module.exports = bench;
