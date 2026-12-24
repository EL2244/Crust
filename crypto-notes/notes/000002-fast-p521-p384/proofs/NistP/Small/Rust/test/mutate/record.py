#!/usr/bin/env python3
"""record.py FILE..: the counts for results of mutate.py, and the mutants that are alive, with their classes in judged.txt.  It fails if one has no class or is a gap."""
import collections, os, sys
judged = dict(l.strip().split(None, 1) for l in open(os.path.dirname(os.path.realpath(__file__)) + "/judged.txt"))
out, bad = [], 0
for f in sys.argv[1:]:
    l = [x.split(" ") for x in open(f).read().splitlines()]
    alive = [x for x in l if x[4] == "alive"]; n = collections.Counter(x[4] for x in l)
    c = collections.Counter(judged.get(x[1], "unjudged").split()[0].strip(",:") for x in alive); bad += c["unjudged"] + c["gap"]
    print(f"{l[0][0]}: {len(l)} mutants, {n['refused']} do not compile; of the others {n['wrong'] + n['stuck']} give a wrong value or are stuck, {n['proof']} break a proof, {len(alive)} are alive, classed by reading: {dict(c)}")
    out += [f"{x[0]} {x[1]} {x[2]} {' '.join(x).split(' | ', 1)[1]} :: {judged.get(x[1], 'unjudged')}" for x in alive]
print("", *out, sep="\n"); sys.exit(bool(bad))
