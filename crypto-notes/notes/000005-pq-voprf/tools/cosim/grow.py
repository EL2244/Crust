#!/usr/bin/env python3
"""grow.py SECONDS PATTERN: extends the corpus of the matching byte-string cases with libFuzzer, then keeps a small subset with the same coverage."""

import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

os.environ.setdefault("COSIM_DIR", "grow")
import rust
import shadow
from shadow import HERE, S, W

SANCOV = "-Cpasses=sancov-module " + " ".join(f"-Cllvm-args=-sanitizer-coverage-{x}" for x in ("level=4", "inline-8bit-counters", "pc-table", *["trace-compares"] * ("GROW_SKIP" not in os.environ)))
HOST = "x86_64-unknown-linux-gnu"
cases, _ = shadow.build(proofs=False)
mine = [(k, c, m, n) for k, (c, m, n, _, kind) in enumerate(cases) if kind == "bytes" and re.search(sys.argv[2], f"{c}::{m}::{n}")]
rust.build(cases, False, True)
F = W / "fuzz"
(F / "src").mkdir(parents=True, exist_ok=True)
# Only the crates of the cases are instrumented.
flags, own = json.dumps(SANCOV.split()), {c for _, c, _, _ in mine}
(F / "Cargo.toml").write_text(f'cargo-features = ["profile-rustflags"]\n[package]\nname = "fuzz"\nedition = "2024"\n[dependencies]\nlibfuzzer-sys = "0.4"\nrunner = {{ path = "{W}/runner" }}\n'
                              "[profile.dev]\ndebug = false\nopt-level = 1\n[workspace]\n"
                              + "".join(f"[profile.dev.package.{c.replace('_', '-')}]\n" + f"rustflags = {flags}\n" * (c in own) + "opt-level = 2\n" * (c == "sylvanite_core")
                                        for c in own | {"sylvanite_core"}))
(F / "src/main.rs").write_text("""#![no_main]
static K: std::sync::LazyLock<usize> = std::sync::LazyLock::new(|| std::env::var("K").unwrap().parse().unwrap());
// With GROW_SKIP set, inputs that panic are left out and do not stop the run.
static SKIP: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| {
    let s = std::env::var("GROW_SKIP").is_ok();
    if s { std::panic::set_hook(Box::new(|_| {})); }
    s
});
libfuzzer_sys::fuzz_target!(|d: &[u8]| -> libfuzzer_sys::Corpus {
    let x = d.iter().map(|&b| b as u64).collect::<Vec<_>>();
    let _ = *SKIP;
    if std::panic::catch_unwind(|| runner::C[*K](&x)).is_ok() { libfuzzer_sys::Corpus::Keep } else { libfuzzer_sys::Corpus::Reject }
});
""")
env = dict(os.environ, RUSTFLAGS="-Awarnings --cfg fuzzing")
env.pop("CARGO_BUILD_BUILD_DIR", None)
subprocess.run(["cargo", "build", "-q", "--bin=fuzz", "--target", HOST, "--target-dir", F / "out"], cwd=F, env=env, check=True)
tools = Path(subprocess.run(["rustc", "--print", "target-libdir"], cwd=S, capture_output=True, text=True).stdout.strip()).parent / "bin"


def fuzz(case):
    k, c, _, n = case
    old = [bytes.fromhex(l) for l in (HERE / f"corpus/{c[10:]}-{n}.hex").read_text().split("\n")[:-1]]
    for d in (F / f"all{k}", F / f"few{k}"):
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir()
    for i, x in enumerate(old):
        (F / f"all{k}/{i}").write_bytes(x)
    exe = lambda *a: subprocess.run([F / f"out/{HOST}/debug/fuzz", "-max_len=420", f"-artifact_prefix={F}/", *a], env=os.environ | {"K": str(k)}, capture_output=True).returncode
    if exe(f"-use_value_profile={int('GROW_SKIP' not in os.environ)}", f"-jobs={os.environ.get('GROW_JOBS', 0)}", "-workers=9", "-len_control=20", f"-max_total_time={int(sys.argv[1])}", F / f"all{k}"):
        print(f"{n} panics: see {F}/crash-*")
    if exe("-merge=1", "-use_counters=0", F / f"few{k}", F / f"all{k}"):
        print(f"{n}: the new inputs were not merged")
    return sorted({*old, *(p.read_bytes() for p in (F / f"few{k}").iterdir())}, key=lambda x: (len(x), x))


def covered(job):
    k, i, x = job
    p = f"{F}/{k}-{i}"
    subprocess.run([W / "counted/debug/runner"], input=" ".join(map(str, [k, *x])) + "\n", text=True, capture_output=True, env=os.environ | {"LLVM_PROFILE_FILE": p + ".raw"})  # safe: an input may panic
    subprocess.run([tools / "llvm-profdata", "merge", "-sparse", p + ".raw", "-o", p + ".data"], capture_output=True, check=True)
    out = subprocess.run([tools / "llvm-cov", "export", W / "counted/debug/runner", f"-instr-profile={p}.data", "-num-threads=1"], capture_output=True).stdout
    os.remove(p + ".raw"), os.remove(p + ".data")
    fs = [f for f in json.loads(out)["data"][0]["functions"] if f["count"] and not re.search(r"/src/(cosim/|\w+/cosim\.rs)", f["filenames"][0])]
    return {(f["filenames"][r[5]], *r[:4]) for f in fs for r in f["regions"] if r[4]} | {
        (f["filenames"][b[6]], *b[:4], j) for f in fs for b in f["branches"] for j in (4, 5) if b[j]}


with ThreadPoolExecutor(os.cpu_count()) as pool:
    for (k, c, _, n), xs in zip(mine, list(pool.map(fuzz, mine))):
        sets = list(pool.map(covered, [(k, i, x) for i, x in enumerate(xs)]))
        left, keep = set().union(*sets), []
        while left:
            i = max(range(len(xs)), key=lambda i: len(sets[i] & left) / (20 + len(xs[i]) + 99 * xs[i].count(63)))
            keep.append(xs[i])
            left -= sets[i]
        (HERE / f"corpus/{c[10:]}-{n}.hex").write_text("".join(x.hex() + "\n" for x in sorted(keep, key=lambda x: (len(x), x))))
        print(f"{n}: {len(keep)} of {len(xs)} kept")
