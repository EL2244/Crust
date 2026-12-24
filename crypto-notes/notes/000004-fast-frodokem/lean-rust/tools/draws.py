#!/usr/bin/env python3
"""draws.py FILE: in Aeneas's Funs.lean, the functions that reach rng.fill get the monad Drawing, which counts reads.

So do those that take a function to fill a draw's 112 bytes, whose trait becomes Drawing.FnOnce.
It prints their names. Only types in the heads of definitions change. A function that is
missed does not compile, since a computation in Drawing cannot be run in Result.
"""

import re
import sys

path = sys.argv[1]
parts = re.split(r"(?m)^(?=def\b)", open(path).read())
heads = [re.match(r"def\s+(\S+)(.*?):= (do|\{)\n", p, re.S) for p in parts]
SOURCE = r"core\.ops\.function\.FnOnce(?=\s+\w+\s+\(Array\s+Std\.U8\s+112#usize\))"
drawing = {"rng.fill"} | {h[1] for h in heads if h and re.search(SOURCE, h[2])}
while True:
    calls = re.compile("(?<![\\w.])(" + "|".join(map(re.escape, drawing)) + r")(?![\w.])")
    more = {h[1] for h, p in zip(heads, parts) if h and calls.search(p[h.end():].split("\n\n")[0])} - drawing
    if not more:
        break
    drawing |= more
for i, h in enumerate(heads):
    if h and h[1] in drawing:
        head = re.sub(SOURCE, "Drawing.FnOnce", h[0])
        if h[3] == "do":
            head, n = re.subn(r"(:\s+)Result\b", r"\1Drawing", head)
            assert n == 1, h[1]
        parts[i] = head + parts[i][h.end():]
open(path, "w").write("".join(parts))
print(*sorted(drawing), sep="\n")
