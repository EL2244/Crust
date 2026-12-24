#!/usr/bin/env python3
"""counter_scan.py DIR : which BLAKE3 counters does the recursive design's code use?

DIR holds the circuit files of shared/recursive-proof. The script patches a copy of that workspace,
and of the C++ prover of its inner proofs, so that every compression records the top ten bits of
its counter. It then runs the test chain, with wallets, signers, provers and validators, and the
inner proofs of every format. The commit-first proof reserves the prefix 4.

It also lists the files of that code which hold BLAKE3's constants, so that no compression escapes
the count, and the other programs in code/ that write a 4 at bit 54.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

CODE = Path(__file__).resolve().parents[3]
PARTS = ["shared/recursive-proof", "sets/pruned-epoch-nonspend/child"]

RUST_RECORD = """
/// Appends (prefix, bit length of the rest) to the log, once for each pair.
pub fn record(t: u64) {
    use std::{io::Write, sync::atomic::*};
    static SEEN: [AtomicBool; 1 << 16] = [const { AtomicBool::new(false) }; 1 << 16];
    let (prefix, bits) = (t >> 54, 64 - (t & ((1 << 54) - 1)).leading_zeros() as u64);
    let seen = &SEEN[(prefix << 6 | bits) as usize];
    if !seen.load(Ordering::Relaxed) && !seen.swap(true, Ordering::Relaxed) {
        let log = std::fs::File::options().append(true).open(std::env::var("COUNTERS").unwrap());
        log.unwrap().write_all(format!("rust {prefix} {bits}\\n").as_bytes()).unwrap();
    }
}
"""
CPP_RECORD = """
static inline void record(u64 t) {
  static char seen[1 << 16];
  u64 rest = t & (1ull << 54) - 1, bits = rest ? 64 - __builtin_clzll(rest) : 0;
  if (char &s = seen[t >> 54 << 6 | bits]; !s) {
    s = 1;
    FILE *f = fopen(getenv("COUNTERS"), "a");
    fprintf(f, "c++ %llu %llu\\n", (unsigned long long)(t >> 54), (unsigned long long)bits);
    fclose(f);
  }
}
"""


def patch(path, pattern, replacement):
    text, count = re.subn(pattern, replacement, path.read_text())
    assert count, f"{path}: no match for {pattern}"
    path.write_text(text)


def definitions():
    """Files that hold BLAKE3's constants, or use a library for it."""
    for part in PARTS:
        for path in sorted((CODE / part).rglob("*")):
            if path.suffix in (".rs", ".h", ".cpp", ".c", ".toml") and "target" not in path.parts:
                if re.search(r"6A09E667\b|6A09E667,|blake3 *=|blake3::|blake3\.h", path.read_text(), re.I):
                    yield path.relative_to(CODE)


def other_users():
    """Looks at constants shifted to bit 54, and at the named tags of files that shift a tag there."""
    for path in sorted(CODE.rglob("*")):
        mine = any(path.is_relative_to(CODE / p) for p in PARTS) or "commit-first-block-proof" in path.parts
        if path.suffix in (".rs", ".h", ".c", ".cc", ".cpp", ".py") and not mine and "target" not in path.parts:
            text = path.read_text()
            found = {int(x) for x in re.findall(r"\b(\d+)(?:ull|ULL|u64)? *<< *54\b", text)}
            if re.search(r"tag *<< *54\b", text):
                found |= {int(x) for x in re.findall(r"const T_\w+: u64 = (\d+)", text)}
            if 4 in found:
                yield path.relative_to(CODE)


def main(circuits):
    print("other programs with a 4 at bit 54:", *other_users(), sep="\n  ")
    print("files with BLAKE3's constants:", *definitions(), sep="\n  ")
    work = Path(tempfile.mkdtemp())
    for part in PARTS:
        shutil.copytree(CODE / part, work / part, ignore=shutil.ignore_patterns("target"))
    hashes = work / PARTS[0] / "prover/src/hash.rs"
    patch(hashes, r"(pub fn compress64\(.*\{\n)", r"\1    record(t);\n")
    patch(hashes, r"(pub fn compress16\(.*\{\n)",
          r"\1    for (l, h) in tlo.words().iter().zip(thi.words()) {\n"
          r"        record(h << 32 | l & 0xffff_ffff);\n        record(h >> 32 << 32 | l >> 32);\n    }\n")
    hashes.write_text(hashes.read_text() + RUST_RECORD)
    child = work / PARTS[1]
    patch(child / "common/field.h", r"(static void G\(.*\{\n)", lambda m: CPP_RECORD + m[1] + "  record(T);\n")
    for kernels in child.glob("*/*.h"):  # the vector forms, which add a lane number to the low half
        if "IV4[" in kernels.read_text() and kernels.name != "field.h":
            patch(kernels, r"((GVx|GP_|gr)\([^;]*?u64 T,[^;]*?\) \{\n)", r"\1  record(T | 0xffffffff);\n")
    log = work / "counters"
    log.touch()
    env = dict(os.environ, COUNTERS=str(log), RUSTFLAGS="-C target-cpu=native")
    run = lambda *a: subprocess.run(["cargo", "run", "-q", "--release", "--bin", *a], cwd=work / PARTS[0],
                                    env=env, check=True, stdout=subprocess.DEVNULL)
    run("chain", circuits, "3", "0")
    for format in range(4):
        run("inner_times", str(format), "206")
    most = defaultdict(int)
    for line in log.read_text().splitlines():
        language, prefix, bits = line.split()
        most[language, int(prefix)] = max(most[language, int(prefix)], int(bits))
    assert {language for language, _ in most} == {"rust", "c++"}, "a part of the code recorded no counter"
    for (language, prefix), bits in sorted(most.items()):
        print(f"{language}: prefix {prefix}, the rest below 2^{bits}")
    print("prefix 4 is", "USED" if any(p == 4 for _, p in most) else "free")
    shutil.rmtree(work)


main(os.path.abspath(sys.argv[1]))
