#!/usr/bin/env python3
"""flat-tables.py [--write] [TABLES]  compares Refine/Flat/Statement/Tables.lean with the two files of the slot tables.

TABLES is the folder code/aggregate/flat-verify/tables. With --write, the Lean file is written from the files."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
names = [a for a in sys.argv[1:] if a != "--write"]
TABLES = Path(names[0]) if names else HERE.parent.parent.parent / "code" / "aggregate" / "flat-verify" / "tables"
LEAN = HERE.parent / "Refine" / "Flat" / "Statement" / "Tables.lean"
HEAD = """import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.GetD
/-! # The two files of the slot tables

The crate holds the tables T and Kc of the slot circuit as two files. Each number below gives 1,024 bytes of a file,
the lowest byte first. The script test/flat-tables.py compares them with the files. -/
namespace Refine.Flat.Tables

/-- The first len bytes of the parts. -/
def bytes (len : ℕ) (parts : List ℕ) : List (Fin 256) :=
  (List.range len).map fun i => Fin.ofNat 256 (parts.getD (i / 1024) 0 / 256 ^ (i % 1024))
"""


def part(name, file):
    data = (TABLES / file).read_bytes()
    numbers = [int.from_bytes(data[i : i + 1024], "little") for i in range(0, len(data), 1024)]
    listed = ",\n".join(f"  0x{x:x}" for x in numbers)
    return (f"\n/-- The parts of the file {file}, and its bytes. -/\ndef {name}Parts : List ℕ := [\n{listed}]\n"
            f"@[inherit_doc {name}Parts]\ndef {name} : List (Fin 256) := bytes {len(data)} {name}Parts\n")


text = HEAD + part("constants", "slot-constants.dat") + part("terms", "slot-terms.dat") + "\nend Refine.Flat.Tables\n"
if "--write" in sys.argv:
    LEAN.parent.mkdir(parents=True, exist_ok=True)
    LEAN.write_text(text)
elif LEAN.read_text() != text:
    sys.exit("the tables differ")
else:
    print("the tables are equal")
