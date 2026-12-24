"""Runs the cases compiled by rustc: natively, natively with coverage counters, or as wasm32 in node."""

import os
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from shadow import S, W, crates

MAIN = """fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for l in std::io::stdin().lines() {
        let v: Vec<u64> = l.unwrap().split(' ').map(|w| w.parse().unwrap()).collect();
        match std::panic::catch_unwind(|| runner::C[v[0] as usize](&v[1..])) { Ok(r) => println!("{r:?}"), Err(_) => println!("panic") }
    }
}
"""
LIB = """
/// Runs case k on the n words at x. Returns the address of the length and address of the result.
#[unsafe(no_mangle)]
pub unsafe fn run(k: usize, x: *const u64, n: usize) -> &'static [usize; 2] {
    let r = C[k](unsafe { std::slice::from_raw_parts(x, n) }).leak();
    Box::leak(Box::new([r.len(), r.as_ptr() as usize]))
}
#[unsafe(no_mangle)]
pub fn input(n: usize) -> *mut u64 { vec![0; n + 1].leak().as_mut_ptr() }
"""
# A panic is a trap, so every run gets a new instance.
NODE = """const fs = require("fs"), m = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
for (const l of fs.readFileSync(0, "utf8").split("\\n").filter(Boolean)) {
  const v = l.split(" "), e = new WebAssembly.Instance(m).exports, x = e.input(v.length - 1);
  new BigUint64Array(e.memory.buffer, x, v.length - 1).set(v.slice(1).map(BigInt));
  try {
    const p = e.run(+v[0], x, v.length - 1), [n, a] = new Uint32Array(e.memory.buffer, p, 2);
    console.log("[" + (n ? Array.from(new BigUint64Array(e.memory.buffer, a, n)).join(", ") : "") + "]");
  } catch (err) {
    if (!/unreachable/.test(err.message)) throw err;
    console.log("panic");
  }
}
"""


def spread(exe, inputs, batches=None):
    """Runs the shell command exe on the inputs, several processes at a time, and returns a line for each."""
    n = min(batches or len(inputs), len(inputs))

    def one(j):
        text = "".join(" ".join(map(str, [k, *x])) + "\n" for k, x in inputs[j::n])
        r = subprocess.run(f"ulimit -s unlimited; {exe}", shell=True, input=text, stdout=subprocess.PIPE, text=True)
        if r.returncode or r.stdout.count("\n") != len(inputs[j::n]):
            raise SystemExit(f"cosim: refused: {exe} did not finish")
        return r.stdout.split("\n")[:-1]

    out = [None] * len(inputs)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for j, lines in enumerate(pool.map(one, range(n))):
            out[j::n] = lines
    return out


def build(cases, wasm, counted=False):
    r = W / "runner"
    (r / "src").mkdir(parents=True, exist_ok=True)
    (r / "Cargo.toml").write_text('[package]\nname = "runner"\nedition = "2024"\n[lib]\ncrate-type = ["rlib", "cdylib"]\n[dependencies]\n'
        + "".join(f'{n} = {{ path = "{S}/code/{d}" }}\n' for d, n in crates()) + "[profile.dev]\nopt-level = 2\ndebug = false\n[workspace]\n")
    (r / "src/lib.rs").write_text("pub const C: &[fn(&[u64]) -> Vec<u64>] = &["
        + ", ".join(f"|x| {c}::{m}::{n}(" + ("&x.iter().map(|&w| w as u8).collect::<Vec<_>>())" if kind == "bytes" else "x.try_into().unwrap())")
                    for c, m, n, _, kind in cases) + "];\n" + LIB)
    (r / "src/main.rs").write_text(MAIN)
    (r / "run.js").write_text(NODE)
    flags = "-Clink-arg=-zstack-size=33554432" if wasm else "-Cinstrument-coverage -Zcoverage-options=condition -Clink-dead-code -Ccodegen-units=1 --cfg=sylvanite_plain" * counted
    env = dict(os.environ, RUSTFLAGS="-Awarnings " + flags)
    env.pop("CARGO_BUILD_BUILD_DIR", None)
    subprocess.run(["cargo", "build", "-q", "--target-dir", W / ("counted" if counted else "out"), *(["--lib", "--target=wasm32-unknown-unknown"] if wasm else ["--bin=runner"])],
                   cwd=r, check=True, env=env)


def wasm(cases, inputs):
    build(cases, True)
    return spread(f"node --stack-size=50000 {W}/runner/run.js {W}/out/wasm32-unknown-unknown/debug/runner.wasm", inputs)


def native(cases, inputs, batches=None):
    build(cases, False)
    return spread(f"{W}/out/debug/runner", inputs, batches)


def counted(cases, inputs):
    """Runs the cases with counters and writes llvm-cov's export to cover.json."""
    build(cases, False, True)
    shutil.rmtree(W / "counts", ignore_errors=True)
    spread(f"LLVM_PROFILE_FILE={W}/counts/%4m.profraw {W}/counted/debug/runner", inputs)
    host = subprocess.run(["rustc", "--print", "target-libdir"], cwd=S, capture_output=True, text=True, check=True).stdout.strip()
    tools = Path(host).parent / "bin"
    subprocess.run([tools / "llvm-profdata", "merge", "-sparse", *W.glob("counts/*.profraw"), "-o", W / "all.profdata"], check=True)
    with open(W / "cover.json", "w") as f:
        subprocess.run([tools / "llvm-cov", "export", W / "counted/debug/runner", f"-instr-profile={W}/all.profdata"], stdout=f, check=True)
