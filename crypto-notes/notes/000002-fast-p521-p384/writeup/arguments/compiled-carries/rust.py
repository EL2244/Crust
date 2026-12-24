#!/usr/bin/env python3
"""Compiles the Rust implementation for two 32-bit targets, and counts the conditional branches in functions whose source has none but loops of
fixed length: product and square in each field, addition, subtraction and conditional subtraction of words, the test of range,
and the product of 64 bits that Armv6-M calls.
usage: python3 rust.py > out/rust.csv, with a nightly cargo and its component rust-src."""
import glob, os, re, subprocess, tempfile
SMALL = os.path.dirname(os.path.abspath(__file__)) + "/../../../code/small"
run = lambda *a, **env: subprocess.run(a, cwd=SMALL, env=os.environ | env, check=True, capture_output=True, text=True).stdout
PARTS = {"P-384": r"5twice4callAyj6_", "P-521": r"5twice4callAyj9_", "words": r"7modulus(3add|3sub|6reduce)$",
         "range": r"7modulus8in_range$", "__aeabi_lmul": "^__aeabi_lmul$"}
BRANCH = r"\t(b(eq|ne|[lg][te]u?|[lh][os]|hi|cc|cs|mi|pl|vs|vc)z?|cbn?z)(\.[nw])?\t"
print("compiler,target,part,functions,instructions,conditional branches")
for target in "riscv32imac-unknown-none-elf", "thumbv6m-none-eabi":
    with tempfile.TemporaryDirectory() as d:
        run("cargo", "build", "-q", "--release", "--lib", "--no-default-features", "-Zbuild-std=core", "--target", target, "--target-dir", d,
            RUSTFLAGS="-Ccodegen-units=1 --emit=asm,link", CARGO_BUILD_BUILD_DIR=d)
        text = "".join(open(f).read() for crate in ("fastp", "compiler_builtins") for f in glob.glob(f"{d}/**/{crate}-*.s", recursive=True))
    functions = re.findall(r"^(_\w+):\n(.*?)^\.Lfunc_end", text, re.M | re.S)
    for part, name in PARTS.items():
        if part == "__aeabi_lmul" and "thumb" not in target: continue
        lines = [body.split("\n") for f, body in functions if re.search(name, f)]
        assert lines, part
        count = lambda p: sum(bool(re.match(p, l)) for body in lines for l in body)
        print(" ".join(run("rustc", "--version").split()[:2]), target, part, len(lines), count(r"\t[a-z]"), count(BRANCH), sep=",")
