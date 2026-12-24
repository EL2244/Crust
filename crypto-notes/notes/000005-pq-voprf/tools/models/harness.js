// node harness.js PROBES.wasm < inputs: the same text as the native harness. A trap is a panic.
const fs = require("fs");
const x = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2]))).exports;
const io = new BigUint64Array(x.memory.buffer, x.io(), 8192), sp = x.__stack_pointer.value, out = [];
for (const l of fs.readFileSync(0, "utf8").split("\n").slice(0, -1)) {
  const [k, ...v] = l.split(" ");
  let s = "";
  for (let a = 0; a < (v[0] == "*" ? 256 : 1); a++) {
    v.forEach((w, i) => { const n = BigInt(w == "*" ? a : w); io[2 * i] = n; io[2 * i + 1] = n >> 64n; });
    try {
      const n = x.call(+k, v.length);
      for (let i = 0; i < n; i++) s += (io[2 * i] | io[2 * i + 1] << 64n) + " ";
    } catch (e) {
      if (!/unreachable|divide|remainder/.test(e.message)) throw e;
      x.__stack_pointer.value = sp;
      s += "panic ";
    }
    s += ";";
  }
  out.push(s + "\n");
}
fs.writeFileSync(1, out.join(""));
