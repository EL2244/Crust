#!/usr/bin/env python3
"""Writes the counts of lines to read into SOUNDNESS.md, or with --check fails if they are stale.

A count stands before a mark <!--name-->. Rust and tools count lines that are neither blank nor
line comments, outside test and Kani modules. Lean counts come from lean/lines.tsv."""

import pathlib
import re
import sys

NOTE = pathlib.Path(__file__).resolve().parent.parent


TESTS = re.compile(r"^#\[cfg\((all\()?(test|kani)\b[^\n]*\n(#\[[^\n]*\n)*(pub\S* )?mod \w+ \{\n.*?^\}\n", re.M | re.S)


def code(*globs: str, upto: str = r"\Z") -> int:
    total = 0
    assert all(any(NOTE.glob(g)) for g in globs), globs
    for path in (p for g in globs for p in sorted(NOTE.glob(g))):
        text = re.split(upto, TESTS.sub("", path.read_text()))[0]
        text = re.sub(r"/-.*?-/", "", text, flags=re.S) if path.suffix == ".lean" else text
        total += sum(1 for line in text.split("\n") if line.strip() and not line.strip().startswith(("//", "# ")))
    return total


rows = [line.split("\t") for line in (NOTE / "lean/lines.tsv").read_text().splitlines()]
modules = {name[:-5].split("/lean/")[-1].replace("/", "."): int(n) for name, n in rows if name.endswith(".lean")}
# The parts of note 000015 whose theorems end in Sail: decoders and meanings of instructions.
SAIL = re.compile(r"Isa\.(Word|Micro|X86\.(Scalar|Vector|Decode.*)|A64\.(Sem|Decode|Forms.*))$")
claims = {name: int(n) for name, n in rows if not name.endswith(".lean")}
most = lambda pattern: max(n for name, n in claims.items() if re.match(pattern, name))
S = "code/src/"
transcription = [S + f"frodo/spec/{f}.rs" for f in "bits codec generate kem mod sample".split()]
COUNTS = {
    "c1": most(r"X86\.FRODO.*CORRECT"),
    "c2": most(r"X86\.FRODO.*SAFE"),
    "c3": most(r"Arm\.FRODO.*CORRECT"),
    "c4": most(r"Arm\.FRODO.*SAFE"),
    "c5": most(r"(X86|Arm)\.SHA3.*(CORRECT|SAFE)"),
    "contract": most(r".*CONTRACT"),
    "stack": most(r".*STACK"),
    "printer": code("lean/tools/verus_to_lean.py"),
    "rust-claims": code("lean-rust/Rust/Challenge.lean", "lean-rust/Rust/Challenge/*.lean", "lean-rust/Rust/Spec/*.lean"),
    "patch": code("lean-rust/tools/edits.sh", "lean-rust/tools/translate.sh", "lean-rust/tools/draws.py"),
    "bridge": modules["Spec.Verus"] + modules["Spec.Contracts"],
    "lean": sum(modules.values()),
    "sail": sum(n for m, n in modules.items() if SAIL.match(m)),
    "beyond": sum(n for m, n in modules.items() if m.startswith("Isa.") and not SAIL.match(m)),
    "model": sum(n for m, n in modules.items() if m.startswith("Isa.")),
    "standards": sum(n for m, n in modules.items() if m.startswith("Standards.")),
    "specs": sum(n for m, n in modules.items() if m.startswith("Spec.")),
    "challenge": modules["Challenge"] + sum(n for m, n in modules.items() if m.startswith("Spec.")),
    "draft": code(*transcription),
    "spec": code(*transcription, S + "aes/spec.rs") + code(S + "sha3/spec.rs", upto=r"\n[^\n]*fn absorbed"),
    "kernels-spec": code(S + "frodo/spec/kernels.rs", S + "aes/spec.rs") + code(S + "sha3/spec.rs", upto=r"\n[^\n]*fn absorbed")
    + modules["Spec.Frodo"] + modules["Spec.Keccak"],
    "kernel": code(S + "frodo/kernel.rs"),
    "api": code(S + "frodo/mod.rs", S + "frodo/ephemeral.rs"),
    "kani": code(S + "kernels/frodo/*/kani_proofs.rs", S + "keccak/kani_proofs.rs", S + "kernels/kani_model.rs", "lean/tools/calls.py"),
    "keccak": code(S + "keccak/mod.rs", S + "keccak/*64.rs", S + "keccak/x1_avx512.rs") + code(S + "sha3/mod.rs", upto=r"\n[^\n]*Byte helpers"),
    "wrappers": code(S + "kernels/mod.rs", S + "kernels/frodo.rs", S + "kernels/frodo/*64.rs", S + "cpu.rs", S + "cpu/*.rs"),
    "rng": code(S + "rng.rs") + code(S + "frodo/draws.rs", upto=r"\n[^\n]*fn logged") + code(S + "frodo/mod.rs", upto=r"\npub struct Algorithm") - code(S + "frodo/mod.rs", upto=r"\n[^\n]*fn draw"),
    "external": code(S + "secret.rs", S + "support.rs", S + "kernels/scrub.rs", S + "ct/barrier.rs",
        S + "ct/audit.rs", S + "frodo/buf.rs", S + "error.rs", S + "std_specs.rs"),
    "ct": code("tools/ct/check.py", "tools/ct/*.rs", "tools/ct/*.c", "tools/ct/*.toml"),
}

path = NOTE / "SOUNDNESS.md"
old = path.read_text()
new = re.sub(r"[\d,]+<!--([\w-]+)-->", lambda m: f"{COUNTS[m[1]]:,}<!--{m[1]}-->", old)
assert set(re.findall(r"<!--([\w-]+)-->", old)) == set(COUNTS), "a count has no mark"
if "--check" in sys.argv:
    sys.exit(0 if new == old else "SOUNDNESS.md has stale counts: run tools/lines.py")
path.write_text(new)
