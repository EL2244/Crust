#!/usr/bin/env python3
"""graft.py FROM.txt FROM.genes TO.txt TO.genes: blocks of TO that have the text of a block of FROM get its genes.  Prints their mask, for anneal -K."""
import sys
def blocks(path):
    out = []; lines = open(path).read().split("\n"); i = 0
    while i < len(lines):
        if lines[i][:2] == "B ":
            h = lines[i].split(); n = int(h[2]) + int(h[3]) + 3; out.append((tuple(h[2:11] + h[12:]), "\n".join(lines[i + 1:i + 1 + n]))); i += n
        i += 1
    return out
a, b = blocks(sys.argv[1]), blocks(sys.argv[3]); ga, gb = open(sys.argv[2], "rb").read(), bytearray(open(sys.argv[4], "rb").read())
size = (len(gb) - len(ga)) // (len(b) - len(a)) if len(a) != len(b) else next(s for s in range(len(gb) // len(b), 0, -1) if (len(gb) - s * len(b)) in (800, 1600, 2000, 4000))
mask = 0
for k, t in enumerate(b):
    if t in a: j = a.index(t); gb[k * size:(k + 1) * size] = ga[j * size:(j + 1) * size]; mask |= 1 << k
open(sys.argv[4], "wb").write(gb); print(f"{mask:x}")
