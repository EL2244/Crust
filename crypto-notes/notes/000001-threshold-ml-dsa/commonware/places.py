#!/usr/bin/env python3
"""Counts, in the published source of commonware-consensus, the places on which rows 1 and 4 of
proofs/own-key-timelock-engine.md rest: where votes are signed and where the voter's view moves.

    cargo fetch && python3 places.py

All files under src/ are read. Comments, mocks and items under cfg(test) are left out.
"""
import os
import pathlib
import re
import sys

CRATE = "commonware-consensus-2026.10.0"
home = pathlib.Path(os.environ.get("CARGO_HOME", pathlib.Path.home() / ".cargo"))
(root,) = list(home.glob(f"registry/src/*/{CRATE}/src"))[:1]


def code(path, tests):
    """The numbered lines of a file, and the modules that it declares for tests only."""
    lines, kept, only, i = path.read_text().splitlines(), [], [], 0
    while i < len(lines):
        line = lines[i]
        if not tests and re.match(r"\s*#\[cfg\((any\()?test\b", line):
            pad = line[: len(line) - len(line.lstrip())]
            while lines[i].lstrip().startswith(("#[", "//")):
                i += 1
            if m := re.match(r"\s*(?:pub(?:\(\w+\))? )?mod (\w+);", lines[i]):
                only.append(m.group(1))
            while not (lines[i] == pad + "}" or re.match(re.escape(pad) + r"\S.*[;,}]$", lines[i])):
                i += 1
        elif not line.lstrip().startswith("//"):
            kept.append((i + 1, line))
        i += 1
    return kept, only


def source(tests=False):
    files, skip = {}, set()
    for path in sorted(root.rglob("*.rs")):
        files[path], only = code(path, tests)
        folder = path.parent if path.name in ("mod.rs", "lib.rs") else path.with_suffix("")
        skip |= {folder / name for name in only}
    gone = lambda p: not tests and ("mocks" in p.parts or p.with_suffix("") in skip or skip & set(p.parents))
    return [(str(p.relative_to(root)), n, line.strip()) for p, rows in files.items() if not gone(p) for n, line in rows]


def find(rows, pattern, folder=""):
    return [row for row in rows if row[0].startswith(folder) and re.search(pattern, row[2])]


VOTE = r"\b(Notarize|Nullify|Finalize)(::<.*?>)?::sign\b"
STATE, TYPES = "simplex/actors/voter/state.rs", "simplex/types.rs"
rows, bad = source(), []
for name, found, files in (
    ("calls that sign a vote", find(rows, VOTE), [STATE] * 3),
    ("calls of a scheme's sign in simplex/, outside the schemes", [r for r in find(rows, r"\.sign(::<.*?>)?\(", "simplex/") if not r[0].startswith("simplex/scheme/")], [TYPES] * 3),
    ("assignments to a field view in the voter", find(rows, r"\.view\s*[-+]?=[^=]", "simplex/actors/voter/"), [STATE]),
    ("callers of enter_view", find(rows, r"(?<!fn )\benter_view\b"), [STATE] * 4),
):
    ok = [row[0] for row in found] == files
    print("ok  " if ok else "FAIL", f"{name}: {len(found)}")
    for row in found:
        print("       %s:%d" % row[:2])
    bad += [] if ok else [name]
more = len(find(source(tests=True), VOTE))
print("ok  " if more > 3 else "FAIL", f"control: with tests and mocks, {more} calls sign a vote")
sys.exit(1 if bad or more <= 3 else 0)
