#!/usr/bin/env python3
# timings.py : times a merge of 16 wallet proofs, one job on each allowed core at once (choose them with taskset), and prints medians in ms a wallet proof.
# With one core it also times the FFT and the verifier's pass through a class's circuit. Build inputs/ first.
import os, re, subprocess as sp
from statistics import median
B = os.path.dirname(os.path.abspath(__file__)) + "/inputs/target/release/"
C = sorted(os.sched_getaffinity(0))
# the allocator keeps its memory and asks for huge pages, as a resident prover would; without this a merge takes a quarter longer
ENV = dict(os.environ, RAYON_NUM_THREADS="1", GLIBC_TUNABLES="glibc.malloc.hugetlb=1", MALLOC_MMAP_MAX_="0", MALLOC_TRIM_THRESHOLD_="8000000000")
run = lambda c, *a: sp.Popen(["taskset", "-c", str(c), *a], stdout=sp.PIPE, stderr=sp.STDOUT, text=True, env=ENV)
def text(p):
    o = p.communicate()[0]
    if p.returncode:
        raise SystemExit(o)
    return o
out = [text(p).split("\n") for p in [run(c, B + "timings", "merge", "7") for c in C]]
PARTS = dict(witness="witness trace", sumchecks="skip fold zero lin rows", commitment="commit0 commit grind open")
runs = [re.findall(r"(\w+) ([0-9.]+) \|", l) for o in out for l in o[2:] if "|" in l]  # the first merge of a job is a warm-up
part = lambda names: median(sum(float(t) for n, t in r if n in names.split()) / 16 for r in runs)
check = median(float(re.search("check ([0-9.]+)", o[0])[1]) for o in out)
print("jobs", len(C), out[0][0].split(" check")[0])
print("phases", *("%s %.2f" % (n, part(n)) for n in " ".join(PARTS.values()).split()))
print("merge jobs", len(C), *("%s %.2f" % (k, part(v)) for k, v in PARTS.items()), "check %.2f" % check, "all %.2f" % (part(" ".join(PARTS.values())) + check))
if len(C) == 1:
    print(text(run(C[0], B + "timings", "fft")), end="")
    print(text(run(C[0], B + "gate_form", "time")), end="")
