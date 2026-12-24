#!/usr/bin/env python3
"""Write Gen/ from the crate's assembly files, or with --check compare it.

Each row of kernels.toml names a file under ../code. The script assembles it (GNU as for x86-64,
llvm-mc for aarch64), fails unless the bytes have the length and SHA-256 of the row, and writes the
bytes of each routine that has a theorem here as a Lean list. It also writes the index of each
label of the aarch64 routines, at which the proofs cut the code.
"""

import hashlib
import sys
import tomllib

from common import LEAN, NOTE, Failure, assemble, paragraph, write

Q = chr(96)


def rows(items: list[str], count: int) -> str:
    return ",\n".join("  " + ", ".join(items[i : i + count]) for i in range(0, len(items), count))


def x86(name: str, code: bytes, about: str) -> str:
    depth = f"set_option maxRecDepth {2 * len(code)} in\n" if len(code) > 4000 else ""
    return f"""/-!
# {Q}{name}{Q}: the machine code

{about}
-/

namespace FrodoAsm.X86

{depth}/-- The bytes of {Q}{name}{Q}. -/
def {name}_bytes : List (BitVec 8) := [
{rows([f"0x{b:02x}" for b in code], 16)}]

/-- The code, which is its bytes at every address, since it has no relocation. -/
abbrev {name}_mc : List (BitVec 8) := {name}_bytes

/-- The code after its landing pad. -/
def {name}_tmc : List (BitVec 8) := {name}_bytes.drop 4

/-- The code is its landing pad and then the code after it. -/
theorem {name}_mc_bridge :
    {name}_mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ {name}_tmc :=
  rfl

end FrodoAsm.X86
"""


def arm(name: str, code: bytes, about: str) -> str:
    words = [f"0x{int.from_bytes(code[i : i + 4], 'little'):08x}" for i in range(0, len(code), 4)]
    return f"""import Spec.Basic

/-!
# {Q}{name}{Q}: the machine code

{about}
-/

namespace FrodoAsm.Arm

/-- The instruction words of {Q}{name}{Q}. -/
def {name}_words : List (BitVec 32) := [
{rows(words, 8)}]

/-- The bytes of the routine, which has no relocation. -/
def {name}_mc : List (BitVec 8) := bytes_of_words {name}_words

end FrodoAsm.Arm
"""


def labels(symbol: str, stem: str, text: str) -> list[str]:
    found, at = [], 0
    for line in text.split("\n"):
        line = line.split("//")[0].strip()
        if line.startswith(".L"):
            found.append(f"abbrev {stem}.at_{line.removeprefix(f'.L{symbol}_')[:-1]} : Nat := {at}")
        elif line and not line.startswith(".") and not line.endswith(":"):
            at += 1
    return found


def main() -> int:
    files, marks = {}, []
    table = tomllib.loads((LEAN / "kernels.toml").read_text())["kernel"]
    if unlisted := set((NOTE / "code/src").rglob("*.s")) - {NOTE / row["file"] for row in table}:
        raise Failure(f"no row of kernels.toml has {sorted(map(str, unlisted))}")
    for row in table:
        source = NOTE / row["file"]
        code, _ = assemble(source, row["arch"])
        if (len(code), hashlib.sha256(code).hexdigest()) != (row["len"], row["sha256"]):
            raise Failure(f"{row['file']} does not assemble to the bytes of kernels.toml")
        name = row["symbol"].removeprefix("fastfrodo_")
        camel = "".join(part.capitalize() for part in name.split("_"))
        about = paragraph(f"Written by {Q}tools/bytes.py{Q} from {Q}{row['file']}{Q}.")
        if row["arch"] == "x86_64":
            files[LEAN / f"Gen/X86/{camel}.lean"] = x86(name, code, about)
            continue
        text = source.read_text()
        files[LEAN / f"Gen/Arm/{camel}.lean"] = arm(name, code, about)
        marks += labels(row["symbol"], source.stem, text)
    about = paragraph(
        "The index of the instruction at each label of the aarch64 routines, written by "
        f"{Q}tools/bytes.py{Q}. No claim names them."
    )
    body = "\n".join(marks)
    files[LEAN / "Proof/Arm/FrodoLabels.lean"] = (
        f"/-!\n# Labels\n\n{about}\n-/\n\nnamespace FrodoAsm.Arm.Frodo\n\n{body}\n\nend FrodoAsm.Arm.Frodo\n"
    )
    stray = {p for p in (LEAN / "Gen").rglob("*.lean")} - {*files, LEAN / "Gen/Verus.lean"}
    if stray:
        raise Failure(f"no row of kernels.toml gives {sorted(map(str, stray))}")
    print(f"bytes.py: {len(table)} routines, {sum(row['len'] for row in table)} bytes")
    return write(files)


if __name__ == "__main__":
    sys.exit(main())
