#!/usr/bin/env python3
"""heat.py CORE GAP CYCLES WORK [SECONDS] > ../results/MACHINE/heat.csv: searches that aim the weighted count of operations a cycle at a share of the threshold of CORE
(icx, spr or gnr; ../search/cores.py), and the clock after a call of each kernel, of CYCLES or more, with GAP microseconds of scalar work between calls.
WORK is that of run.py after the step write; ../../clock/counted has to be built.  The share 9 never binds.  The control is a scalar loop.
The stored files: KEEP=1 LEAST_GHZ=3.45 icx 1500 60000, LEAST_GHZ=3.15 spr 5000 150000, LEAST_GHZ=3.85 gnr 5000 150000 (settings of counted: the wide unit
stays active; only series that begin at the full clock count)."""
import collections, csv, os, re, subprocess, sys
from statistics import median
import run
sys.path.insert(0, run.HERE + "/../search")
import cores
core, gap, length, work, seconds = *sys.argv[1:3], int(sys.argv[3]), os.path.abspath(sys.argv[4]), float((sys.argv + [100])[5])
KERNELS = ["p384-256-lanes.plane.icx.0", "p521-256-lanes11.plane.icx.0", "p521-256-row.seven-second.icx.0", "limbs-256-vertical-11-plain.product.icx.0", "limbs-256-vertical-11-two-cuts.product.icx.0"]
jobs = [(work, n, f"heat-{share}-{seed}", seed, 20, 0, seconds, "--heat", f"{core}:{share}", "--count", "40") for seed in (1, 2) for share in (9, 1, 0.92, 0.84) for n in KERNELS]
run.on_cores(run.search, jobs)
for cc in ["-o", work + "/loops", run.HERE + "/loops.c"], ["-shared", "-fPIC", "-I" + run.HERE + "/../..", "-o", work + "/burst.so", run.HERE + "/burst.c"]:
    subprocess.run(["cc", "-O2", *cc, "-ldl"], check=True)
loop = {(x["kernel"], x["search"]): x["cycles"] for x in run.timed(work, [[f"{work}/{j[2]}/{n}" for j in jobs if j[1] == n] for n in KERNELS], 5)}
turns = {n: round(length / min(c for (k, _), c in loop.items() if k == n)) for n in KERNELS}
held = collections.defaultdict(list)


def hold(seed, pin):
    out = subprocess.run([run.HERE + "/../../clock/counted", "hold", pin[-1], "240", f"{work}/burst.so:control/{seed}:{length}"] + [f"{work}/burst.so:{n}/{s}:{turns[n]}:{work}/{s}/{n}.so:{work}/text/{n}.state" for n, s in loop if s[-1] == seed],
                         env=os.environ | {"GAPS": gap}, capture_output=True, text=True, check=True).stdout
    for r in csv.DictReader(l for l in out.split("\n") if l[:1] != "#"):
        if int(r["n"]) >= 20: held[tuple(r["action"].split()[0].split("/"))].append(r)


run.on_cores(hold, "1212121212")
print("kernel,share,seed,count,cycles,count_over_threshold,turns,processes,call,level,low_until_us,lost,ghz_before")
after = lambda *key: [len(held[key])] + [median(float(r[k]) for r in held[key]) if held[key] else "" for k in ("call", "level", "low_until", "lost", "ghz_before")]
for seed in "12":
    print("control", "", seed, "", "", "", length, *after("control", seed), sep=",")
for (n, s), cycles in sorted(loop.items()):
    count = float(re.findall(r"weighted count ([\d.]+)", open(f"{work}/{s}/{n}.log").read())[-1])
    print(n, *s.split("-")[1:], count, round(cycles, 1), f"{count / cycles / cores.HEAT[core][0]:.3f}", turns[n], *after(n, s), sep=",")
