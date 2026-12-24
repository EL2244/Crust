#!/usr/bin/env python3
"""Carries the comparison over from the variant that it times (timed.patch, PLAIN_LOADS=1) to the library.

  carry.py time "CPU NAME" CORES          times ../../code beside the variant, sample by sample in the same
                                          runs on the cores of a comma list; prints rows of carried.tsv (RUNS runs; FORCE=n: both
                                          with the target n, in rows whose name ends in @n)
  carry.py apply                          multiplies our times in speed.tsv, warm.tsv and forced512.tsv by the ratios of carried.tsv,
                                          and divides the ratios of the other libraries there and in load.tsv by them. Outside back-to-back
                                          calls it takes the median over the cells of a core, state and scheme. The Neoverse cores keep their rows.
                                          It runs once, on the output of report.py: the stored tables are already adjusted.
"""
import csv, glob, os, random, statistics as st, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

import report

H, sh = os.path.dirname(os.path.abspath(__file__)), lambda c, **k: sp.run(c, shell=True, check=True, **k)


def time(cpu, cores):
    cores, force, t = cores.split(","), os.environ.get("FORCE"), tempfile.mkdtemp()
    sh(f"cc -O2 -w {H}/pqb.c -o {t}/pqb -ldl -lrt")
    sh(f"mkdir {t}/code && cd {H}/../../code && cp -r Makefile asm c include {t}/code && patch -s -d {t}/code -p1 < {H}/timed.patch")
    for name, code, plain in ("ours", H + "/../../code", ""), ("variant", t + "/code", 1):
        sh(f"make -s -j4 -C {code} OUT={t}/{name} PLAIN_LOADS={plain} && cc -O2 -fPIC -I{code}/include -c -o {t}/{name}/plug.o {H}/plugs/ours/plug.c")
        for n in range(4):  # four orders of the objects, the same for both builds
            objects = sorted(glob.glob(f"{t}/{name}/*.o"))
            random.Random(n).shuffle(objects)
            sh(f"cc -shared -o {t}/{name}-{n}.so {' '.join(objects)} -Wl,-S,--gc-sections,-Bsymbolic,-z,noexecstack")
    names = ["ours", "variant"]

    def one(job):
        core, jobs = job
        for alg, mode in jobs:
            with open(f"{t}/{alg}-{mode}.txt", "w") as f:
                for i in range(int(os.environ.get("RUNS", 16))):
                    with tempfile.TemporaryDirectory(dir=t) as d:
                        for n in names + ["ref"]:
                            sh(f"cp {t}/{n.replace('ref', 'variant')}-{i % 4}.so {d}/{n}.so")
                        print("RUN", i, file=f, flush=True)
                        sh(f"{'FASTPQ_CPU=' + force if force else ''} REF={d}/ref.so ORD={i} STK={i * 272 % 4096} ONLY={report.OPS} taskset -c {core} {t}/pqb 15 {100 if mode == 'w' else 40} "
                           f"{mode} {alg} " + " ".join(f"{n}={d}/{n}.so" for n in names), stdout=f)
    jobs = [(a, m) for m in "fcgw" for a in reversed(report.ALGS)]
    list(ThreadPoolExecutor(len(cores)).map(one, [(c, jobs[i::len(cores)]) for i, c in enumerate(cores)]))
    for *cell, c in report.pooled([f"{cpu}{'@' + force if force else ''}={t}"]):
        v = [1 / x for x in c["libs"]["variant"]]
        print(*cell, len(v), f"{c['least']:.2f}", *(f"{x:.4f}" for x in st.quantiles(v)), sep="\t")


def apply():
    read = lambda name: list(csv.reader(open(f"{report.DOCS}/{name}"), delimiter="\t", quoting=csv.QUOTE_NONE))
    measured = [r for r in read("carried.tsv")[1:] if "Neoverse" not in r[0]]
    carried = {tuple(r[:4]): float(r[7]) if r[1] == "warm" else st.median(float(x[7]) for x in measured if (x[:2], x[2][:6]) == (r[:2], r[2][:6])) for r in measured}
    for name, times, ratios in ("speed.tsv", [4], [7, *range(10, 10 + len(report.LIBS))]), ("warm.tsv", [3], []), ("forced512.tsv", [4], []), ("load.tsv", [], [6]):
        head, *rows = read(name)
        for r in rows:
            if c := carried.get(key := (r[0], r[1].split(", ")[-1], *r[2:4]) if "state" in head else (r[0], "warm", *r[1:3])):
                for i in times:
                    r[i] = f"{float(r[i]) * c:.2f}"
                for i in ratios:
                    r[i] = r[i] and f"{float(r[i]) / c:.3f}"
                if name == "forced512.tsv":
                    r[6] = f"{float(r[6]) * carried[(key[0] + '@3', *key[1:])] / c:.3f}"
        report.table(name, head).writerows(rows)


if __name__ == "__main__":
    {"time": time, "apply": apply}.get("".join(sys.argv[1:2]), lambda: sys.exit(__doc__))(*sys.argv[2:])
