#!/usr/bin/env python3
"""cut.py DIR: writes the dumps in DIR/1 to DIR/5 as differences from Dump/FIELD.txt."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
call = r"table .*\n(?:residue.*\n)*"
for m in range(1, 6):
    t = open(f"{sys.argv[1]}/{m}").read()
    t = re.sub("(?m)(^%s)+" % call, lambda x: "".join(sorted(re.findall(call, x[0]), key=lambda c: int(c.split()[1], 16))), t)
    seen = set()
    for b in re.split("(?m)^field ", t)[1:]:
        f = b.split()[0]
        if f in seen: continue
        seen.add(f); to = here + "/More" * (f[:-3] not in ("portable", "neon", "ifma"))
        part = lambda s: (re.findall("(?m)^(?:top|constants|shape) .*\n", s), re.findall("(?m)^program.*\n", s), [re.sub("(?m)^residue.*\n", "", w) for w in s.split("comb\n")[1:]])
        (h, p, w), (h0, p0, w0) = part(b), part(open(f"{here}/../Dump/{f}.txt").read())
        open(f"{to}/{f}-{m}.txt", "w").write("".join(h) + "".join(x if x != y else "program\n" for x, y in zip(p, p0)) + "".join("comb\n" + (x if x != y else "") for x, y in zip(w, w0)))
        if f[0] == "p": open(f"{here}/{f}-{m}.img", "w").write(re.search("(?m)^image.*\n", b)[0] + "".join(re.findall("(?m)^residue.*\n", b.split("comb\n")[2])))
