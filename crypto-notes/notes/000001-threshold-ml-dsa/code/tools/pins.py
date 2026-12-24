#!/usr/bin/env python3
"""Tests that the literals in lean/ties/Refine/RangeKeys/Vector are the values of the crate's vector file.

Each pin names a whole line of one Lean definition, outside comments. LEAN_TIES names the folder lean/ties if it lies
elsewhere. It prints each mismatch and exits 1 if there is one. A control moves a value into a comment, which must fail.
"""
import os
import re
import sys
from pathlib import Path

CODE = Path(__file__).resolve().parent.parent
TIES = Path(os.environ.get("LEAN_TIES", CODE.parent / "lean" / "ties")).resolve()
RANGE = ("RangeKeys/Vector/Statement.lean", "range-keys/vectors/runs.txt")
# The two files, the definition, the start of its line, and the name in the file with its place among equal names.
PINS = [
    (RANGE, "key", "def key : Bytes := hex 1952", "n4.pk", 0),
    (RANGE, "signature", "def signature : Bytes := hex 3309", "n4.signature0", 0),
]


def definition(text, name):
    """The lines of a definition, with comments struck."""
    text = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    found = re.findall(rf"^def {name} .*(?:\n[ \t].*)*", text, flags=re.M)
    return [line.rstrip() for line in found[0].split("\n")] if len(found) == 1 else []


def holds(text, name, start, value):
    lines = [line for line in definition(text, name) if line.startswith(start.split(":=")[0])]
    return lines == [f"{start} 0x{value}"] and len(value) == 2 * int(start.split()[-1])


def main():
    wrong = 0
    for (tie, file), name, start, label, place in PINS:
        text = (TIES / "Refine" / tie).read_text()
        values = re.findall(rf"^{re.escape(label)} = *(\w*)$", (CODE / file).read_text(), flags=re.M)
        value = values[place] if place < len(values) else ""
        hidden = text.replace(f"{start} 0x{value}", f"{start} 0x00 -- 0x{value}")
        if not holds(text, name, start, value):
            print(f"{tie}: {name} differs from {label} in {file}")
            wrong += 1
        elif holds(hidden, name, start, value):
            print(f"{tie}: the control on {name} passed")
            wrong += 1
    print(f"pins {len(PINS)} wrong {wrong}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
