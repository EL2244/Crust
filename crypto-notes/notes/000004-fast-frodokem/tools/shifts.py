#!/usr/bin/env python3
"""Checks where the shifts and rotations of the routines take their counts.

A count is a constant in the instruction, or a vector at a constant offset from the argument that points
to a table of constants, within that table. The routine may name the register of this argument only in
the address of a load or of lea, so it keeps the value of the call. That nothing is stored to the table is part of
_SAFE. The script refuses what it does not know, and has to refuse each planted violation.
"""

import pathlib
import re
import sys

NOTE = pathlib.Path(__file__).resolve().parent.parent
SHIFTS = r"rorx|sar|sh[lr]|vpro[lr]v?q|vps[lr][la]v?[wdq]", r"lsl|ror|shl|sri|xar"
OTHERS = (
    r"addq?|andn?|cmp|endbr64|imul|jn?e|lea|mov(l|abs)?|ret|subl?|xor|vaesenc(last)?|vbroadcasti(128|32x4)"
    r"|vextracti(128|32x4)|vinserti128|vmov[dq]|vmovdq[au](64)?|vp(add|sub|mull|cmpgt|movd|ermi2)w|vpandn|vpblendd"
    r"|vpbroadcast[wdq]|vpdpwssd|vperm2i128|vpinsrq|vpx?orq?|vpshuf[bd]|vpternlogq|vpunpck[lh](wd|dq|qdq)"
    r"|vshufi64x2|vzeroupper",
    r"add|aese|aesmc|and|b\.ne|bcax|bic|cbz|cmhi|cmp|dup|eor3?|ins|ld[pr]|mla|movi?|nop|rax1|ret|sdot|st[pr]|subs?"
    r"|trn[12]|umov|uzp[12]",
)
NO_CODE = r"|[\w.]+:|\.balign \d+|\.(globl|hidden|type|size|cfi_\w+|arch_extension|text)\b.*"
# The names of the register that points to the table, the bytes of the table, and the counts read from it.
TABLES = {"sponge2": ("rsi esi si sil", 1088, 10), "sha3_keccak_f1600_x2_avx2": ("rdx edx dx dl dh", 640, 40)}


def check(routine: str, arm: bool, text: str) -> tuple[list[str], int]:
    """The lines that break the rule, and the number of counts read from a table."""
    names, size, _ = TABLES.get(routine, ("", 0, 0))
    broken, read = [], 0
    for line in text.split("\n"):
        code = " ".join(line.split("//")[0].split())
        name, _, rest = code.partition(" ")
        operands = [part.strip() for part in re.split(r",(?![^()]*\))", rest)]
        table = names and re.fullmatch(rf"(\d+)\(%{names[:3]}\)", operands[0])
        named = set(re.findall(r"%(\w+)", ",".join(operands[bool(table) :]).lower())) & set(names.split())
        if re.search(r";|/\*" + "|#" * (not arm), code) or named or names and name == "imul":
            broken.append(line)
        elif re.fullmatch(SHIFTS[arm], name):
            wide = table and name.endswith("vq") and operands[1][:4] == "%ymm" and int(table[1]) + 32 <= size
            read += bool(wide)
            broken += [line] * (not wide and not re.fullmatch(r"[#$]\d+", operands[-arm]))
        elif re.fullmatch(OTHERS[arm], name):
            broken += [line] * (name in ("je", "jne", "b.ne", "cbz") and operands[-1][:2] != ".L")
        elif not re.fullmatch(NO_CODE, code):
            broken.append(line)
    return broken, read


PLANTED = [
    ("sponge2", False, case)
    for case in (
        "vprolvq 0(%rdi), %ymm1, %ymm1", "vprolvq %ymm2, %ymm1, %ymm1", "vprolvq 1064(%rsi), %ymm1, %ymm1",
        "vprolvq 0(%rsi,%rax), %ymm1, %ymm1", "vprolvq 1056(%rsi), %zmm1, %zmm1", "vmovdqu %ymm0, 32(%rsi)",
        "mov %rdi, %rsi", "mov %rdi, %RSI", "mov %rdi, %rsi # comment", "add $8, %esi", "lodsq", "jne elsewhere",
        "vpsllq %xmm2, %ymm1, %ymm1", "shl %cl, %rax", "shlx %rcx, %rax, %rax", "rex64 shl %cl, %eax",
        "1: shl %cl, %rax", "ret; shl %cl, %rax", "ret /* // */ ; shl %cl, %rax", ".byte 0xd3, 0xe0",
    )
] + [
    ("sha3_keccak_f1600_x2_avx2", False, "vpsllvq 0(%rsi), %ymm1, %ymm1"), ("sha3_keccak_f1600_x2_avx2", False, "imul %rcx"),
    ("sample", False, "vpsrlvq 0(%rdx), %ymm1, %ymm1"), ("sample", True, "lsl x1, x2, x3"),
    ("sample", True, "lsl x1, x2, x3 /*, #1 */"), ("sample", True, "ushl v0.2d, v1.2d, v2.2d"),
]  # fmt: skip

faults = [f"not refused: {case[2]}" for case in PLANTED if not check(*case)[0]]
files = sorted(NOTE.glob("code/src/*/asm/*/*.s"))
faults += ["not 40 routines"] * (len(files) != 40)
for path in files:
    broken, read = check(path.stem, path.parent.name == "aarch64", path.read_text())
    faults += [f"{path.relative_to(NOTE)}: {line.strip()}" for line in broken]
    faults += [f"{path.stem}: {read} counts from a table"] * (read != TABLES.get(path.stem, (0,))[-1])
print("\n".join([*faults, f"shifts.py: {len(files)} routines, {len(PLANTED)} planted violations, {len(faults)} faults"]))
sys.exit(bool(faults))
