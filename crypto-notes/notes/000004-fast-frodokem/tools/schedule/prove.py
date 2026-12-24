#!/usr/bin/env python3
"""prove.py FOUND: builds the Lean proofs for the routines in FOUND, a folder that search.py wrote.

Works in out/note, a copy of code/src and of lean/ with what is built there. It writes kernels.toml, Gen/
and the programs anew. No proof names an order. Three name registers between rounds or lengths, which it replaces."""

import hashlib
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
NOTE, COPY, FOUND = HERE.parents[1], HERE / "out/note", pathlib.Path(sys.argv[1]).resolve()
sys.path[:0] = [str(NOTE / "lean/tools"), str(FOUND / "frodo/asm"), str(FOUND / "keccak/asm")]
import gen_frodo_x86_64 as x86  # noqa: E402
import gen_sha3_keccak_x86_64 as keccak  # noqa: E402
from common import anchor, assemble  # noqa: E402

shutil.rmtree(COPY, ignore_errors=True)
shutil.copytree(NOTE / "code/src", COPY / "code/src")
shutil.copytree(FOUND, COPY / "code/src", dirs_exist_ok=True)
shutil.copytree(NOTE / "lean", COPY / "lean", symlinks=True)
anchor(COPY / "lean")


def replace(path, pattern, by):
    path = COPY / "lean" / path
    text, count = re.subn(pattern, by, path.read_text(), flags=re.S)
    assert count, (path, pattern)
    path.write_text(text)


def row(found):
    arch, file, length = found.groups()
    code = assemble(COPY / file, arch)[0]
    if "sponge2" in file:
        replace("Proof/X86/Routines/FrodoSponge2.lean", rf"_prog {int(length) - 5} ", f"_prog {len(code) - 5} ")
    return f'arch = "{arch}"\nfile = "{file}"\nlen = {len(code)}\nsha256 = "{hashlib.sha256(code).hexdigest()}"'


replace("kernels.toml", r'arch = "(\w+)"\nfile = "(\S+)"\nlen = (\d+)\nsha256 = "\w+"', row)
replace("Proof/X86/Routines/FrodoSponge2.lean", r"\] 86 ", f"] {len(x86.PAIR_ORDER)} ")
rounds = "code/src/frodo/asm/sha3_rounds_aarch64.txt"
if (COPY / rounds).read_text() != (NOTE / rounds).read_text():
    replace("Proof/Arm/Routines/FrodoSqueeze3.lean", r"\[home,\n.*?\]\]", "[]")
number = dict(zip("rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split(), range(16)))
for name, registers, base in (("home", keccak.FREE, 0), ("away", keccak.MIDDLE, 56)):
    held = {lane: number[r] for lane, r in zip(keccak.scalar_round(0)[1], registers)}
    places = [f".inl {held[i]}#4" if i in keccak.KEPT else f".inr {base + 8 * i}#64" for i in range(25)]
    copies = [f"({r}#4, {base + 8 * i}#64)" for i, r in held.items() if i not in keccak.KEPT]
    for suffix, items in (("", places), ("_row", copies)):
        pattern = rf"(def scalar_{name}{suffix} : [^\n]*\n).*?\]\n"
        replace("Proof/X86/Routines/Sha3KeccakF1600X1Scalar.lean", pattern, rf"\g<1>  [{', '.join(items)}]\n")
for command in ([sys.executable, "tools/bytes.py"], [sys.executable, "tools/programs.py"], ["lake", "build", "Solution"]):
    subprocess.run(command, cwd=COPY / "lean", check=True)
