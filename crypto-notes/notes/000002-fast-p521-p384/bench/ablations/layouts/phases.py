#!/usr/bin/env python3
"""phases.py < lines of layouts: passes them on, with the programs cut short turned into phases. A phase runs from the
cut "+name", or else from the cut before, to the cut "name"; clearing runs to the end, and rest is what remains."""
import csv, itertools, sys
out = csv.writer(sys.stdout, lineterminator="\n")
lines = list(csv.reader(sys.stdin))
begins = itertools.accumulate(l[0] == "cut" and l[4] == "call" or l[0] != "cut" for l in lines)
for _, group in itertools.groupby(zip(begins, lines), lambda x: x[0]):
    first, *cuts = (l for _, l in group)
    if first[0] != "cut":
        out.writerow(first)
        continue
    call, parts, before = (float(first[7]), float(first[8])), {}, (0, 0)
    for l in cuts + [first[:4] + ["clearing"] + first[5:]]:
        here = float(l[7]), float(l[8])
        if l[4][0] != "+": parts[l[4]] = here[0] - before[0], here[1] - before[1]
        before = here
    parts["rest"] = tuple(call[i] - sum(p[i] for p in parts.values()) for i in (0, 1))
    for name, (cycles, ns) in [*parts.items(), ("call", call)]:
        kind = "routine phases" if first[10] == "routine" else "phases"
        out.writerow([kind, *first[1:4], name, "call", "warm", cycles, ns, ns / call[1], "difference of programs cut short; " + first[10]])
