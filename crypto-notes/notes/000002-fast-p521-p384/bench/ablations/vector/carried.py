#!/usr/bin/env python3
"""carried.py MACHINE WORK > ../results/MACHINE/carried.csv: schedules searched on other machines against those searched here.
WORK is that of run.py after the step search; WORK/carried/OTHER-N/ holds the files .s and .log of WORK/timed-N/ of the machine OTHER."""
import collections, csv, glob, json, os, subprocess, sys
from statistics import median
import native, races, run
machine, work = sys.argv[1], os.path.abspath(sys.argv[2])
groups = collections.defaultdict(list)
others = glob.glob(work + "/carried/*/*.s")
for s in others + [s for n in {os.path.basename(s) for s in others} for s in glob.glob(f"{work}/timed-*/{n}")]:
    n = os.path.basename(s)[:-2]
    assert not native.wrong(open(s).read(), json.load(open(f"{work}/text/{n}.cases.json")), s[:-2] + ".so"), s
    groups[n].append(s[:-2])
subprocess.run(["cc", "-O2", "-o", work + "/loops", run.HERE + "/loops.c", "-ldl"], check=True)
found = collections.defaultdict(list)
for t in run.timed(work, list(groups.values()), 5):
    where = t["search"].rsplit("-", 1)[0]
    found[t["kernel"], machine if where == "timed" else where].append(t)
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how".split())
for (n, where), v in sorted(found.items()):
    formula = "+".join(run.PLANS[n]["formula"])
    per, ns = races.per_turn(formula) * json.load(open(f"{work}/text/{n}.json"))["copies"], [t["ns"] for t in v]
    out.writerow(["carried", *races.backend(n)[:2], formula, where, machine, "loop", round(median(t["cycles"] for t in v) / per, 1), round(median(ns) / per, 3),
                  round(median(ns) / median(t["ns"] for t in found[n, machine]), 3), round(max(ns) / min(ns) - 1, 3), len(v), "kernel " + n])
