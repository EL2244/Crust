#!/usr/bin/env python3
"""random-mutants.py CRATE [N]  prints N (40) changes of the crate's source, drawn with no regard to its tests, as a list for test-mutants.py.

Each change is one of: a comparison moved by one or turned, && for || and back, + for - and back, a shift or a mask turned, a number raised
by one, true for false and back, a condition before a refusal made false, or a call that stands as a statement dropped. Files with test in
their path, modules of tests at the end of a file, comments, assertions, attributes and tables of numbers are left out, and a line has one
change at most. The draw depends on the name of the crate and on its source alone."""
import hashlib
import re
import sys
from pathlib import Path

SWAPS = [(" <= ", " < "), (" < ", " <= "), (" >= ", " > "), (" > ", " >= "), (" == ", " != "), (" != ", " == "), (" && ", " || "), (" || ", " && "),
         (" + ", " - "), (" - ", " + "), (" += ", " -= "), (" -= ", " += "), (" << ", " >> "), (" >> ", " << "), (" & ", " | "), (" | ", " & "), (" ^ ", " | "),
         (" |= ", " &= "), (" &= ", " |= "), (" ^= ", " |= "), ("wrapping_add", "wrapping_sub"), ("wrapping_sub", "wrapping_add")]
LEFT = r"\s*(//|#\[|#!\[|use |pub use |mod |pub mod |impl|where|type |pub type |trait |(pub(\(\w+\))? )?(const )?(unsafe )?fn |(debug_)?assert|const _|\"|[A-Z]\w*\(?.* => )"


def changes(line, after):
    code = re.sub(r'"(\\.|[^"])*"', lambda x: "_" * len(x[0]), line.split("//")[0])
    for old, new in SWAPS:
        for at in re.finditer(re.escape(old), code):
            yield line[: at.start()] + new + line[at.end() :]
    for at in re.finditer(r"(?<![\w.\[;])\d+(?![\w.])", code):
        yield line[: at.start()] + str(int(at[0]) + 1) + line[at.end() :]
    for at in re.finditer(r"\b(true|false)\b", code):
        yield line[: at.start()] + ("true" if at[0] == "false" else "false") + line[at.end() :]
    if (at := re.fullmatch(r"(\s*)if (?!let )(.*) \{", code)) and re.match(r"\s*(return|break|continue|Err\()", after):
        yield "%sif false && (%s) {" % (at[1], line[at.start(2) : at.end(2)])
    if re.fullmatch(r"\s*(?!let |return |break|continue)[\w.:\[\]&*]+\(.*\)\??;", code):
        yield re.match(r"\s*", line)[0] + "{}"


crate, count = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 40
src, found = Path(__file__).resolve().parents[1] / crate / "src", []
draw = lambda x: hashlib.sha256("\t".join((crate, *x)).encode()).digest()
for path in sorted(src.rglob("*.rs")):
    if re.search(r"test", str(path.relative_to(src))):
        continue
    text = path.read_text()
    lines = re.split(r"(?m)^#\[cfg\((?:all\()?test\b.*\n(?:#\[.*\n)*(?:pub(?:\(\w+\))? )?mod \w+ \{", text)[0].split("\n")
    for k, line in enumerate(lines[:-1]):
        if re.match(LEFT, line) or len(re.findall(r"\d+", line)) > 6 or "\t" in line or "\\n" in line:
            continue
        # The lines above make the text one that occurs once.
        above = next((n for n in range(4) if k >= n and text.count("\n".join(lines[k - n : k + 1]) + "\n") == 1), None)
        if above is None or any("\\n" in x or "\t" in x for x in lines[k - above : k]):
            continue
        head = "".join(x + "\\n" for x in lines[k - above : k])
        rows = [(str(path.relative_to(src)), head + line + "\\n", head + new + "\\n") for new in changes(line, lines[k + 1])]
        found += sorted(rows, key=draw)[:1]
found.sort(key=draw)
print("# python3 tools/random-mutants.py %s %d, drawn from %d lines" % (crate, count, len(found)))
for k, row in enumerate(sorted(found[:count])):
    print("\t".join(("r%02d" % (k + 1), *row)))
