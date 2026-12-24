#!/usr/bin/env python3
"""run.py MACHINE [--work DIR] [--out DIR] [--sets ..] [--seeds N] [--seconds S] [--steps write search time rows]

write   the kernels of plans.jsonl, each tested against its formula in the field, with a control that has to fail
search  schedules by ../search, the same seconds for every kernel of a set, one search to a core of those this process may use; the result is tested again
time    all kernels of a set, curve and width, of every seed, by turns in the same processes (loops.c)
rows    OUT/MACHINE/vector-kernels.csv (one row a search) and vector.csv (one row a form); summary: the second from the first"""
import argparse
import collections
import csv
import glob
import json
import os
import queue
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from multiprocessing import Pool
from statistics import median
import native
import races

HERE = os.path.dirname(os.path.abspath(__file__))
SEARCH = HERE + "/../search/ksearch.py"
PLANS = {x["kernel"]: x for x in map(json.loads, open(HERE + "/plans.jsonl"))}
SHORT = {"fields": 0.3, "chains": 0.3, "options": 0.3, "splits": 0.3}          # share of the seconds for loops of one product
STAGES = {"plain": None, "list": (20, 0), "model": (20, 60)}     # set orders: seconds of list schedules and of annealing on the model, none timed
FLAGS = open("/proc/cpuinfo").read()


def write(job):
    import emit, gen
    x, work = job
    if not os.path.exists(f"{work}/text/{x['kernel']}.json"):
        gen.write(x["engine"], x["formula"], x["feed"], x["core"], x["plan"], x["late"], work + "/text", x["kernel"], "avx512ifma" in FLAGS, plain=True)
    return x["kernel"]


def on_cores(f, jobs):
    cores = queue.Queue()
    for c in sorted(os.sched_getaffinity(0)):
        cores.put(c)

    def one(job):
        c = cores.get()
        try:
            return f(job, ["taskset", "-c", str(c)])
        finally:
            cores.put(c)
    with ThreadPoolExecutor(cores.qsize()) as pool:
        return list(pool.map(one, jobs))


def search(job, pin):
    work, n, tag, seed, lists, model, seconds, *more = job
    out, src = f"{work}/{tag}", work + "/text"
    if os.path.exists(f"{out}/{n}.so"):
        return
    os.makedirs(out, exist_ok=True)
    log = ""
    if os.path.exists(f"{out}/{n}.s"):              # kept from another run
        log = open(f"{out}/{n}.log").read()
    elif lists is None:
        shutil.copy(f"{src}/{n}.plain", f"{out}/{n}.s")
    else:
        text, meta = open(f"{src}/{n}.s").read(), json.load(open(f"{src}/{n}.json"))
        shutil.rmtree(f"{out}/{n}.d", ignore_errors=True)
        r = subprocess.run(pin + [sys.executable, SEARCH, n + ".s", "--blocks", *re.findall(r"^(L\w+_turn\w*):", text, re.M), "--regs", "16" if meta["isa"] == "avx2" else "32",
                                  "--out", f"{out}/{n}.d", "--seconds", str(seconds), "--model", str(model), "--list", str(lists), "--seed", str(seed), *more], cwd=src, capture_output=True, text=True)
        log = r.stdout + r.stderr
        if r.returncode == 0:
            os.replace(f"{out}/{n}.d/{n}.s", f"{out}/{n}.s")
        shutil.rmtree(f"{out}/{n}.d", ignore_errors=True)
    open(f"{out}/{n}.log", "w").write(log)
    if not os.path.exists(f"{out}/{n}.s") or native.wrong(open(f"{out}/{n}.s").read(), json.load(open(f"{src}/{n}.cases.json")), f"{out}/{n}.tmp"):
        return f"{tag}/{n}"
    else:
        os.replace(f"{out}/{n}.tmp", f"{out}/{n}.so")


def time(job, pin):
    work, members, read, more = job
    r = subprocess.run(pin + [work + "/loops", *more, "-r", "40", "-s", str(20 + len(members)), "-w", "5"] + [f"{m}.so:{work}/text/{os.path.basename(m)}.state" for m in members],
                       capture_output=True, text=True, check=True)
    for m, line in zip(members, r.stdout.split("\n")[1:]):
        x = [float(v) for v in line.split()[1:]]
        if x[3] >= 10:                              # per cent of the samples found the core alone
            read[m].append(x)


def timed(work, groups, processes, more=()):
    read = collections.defaultdict(list)
    for _ in range(3 * processes):
        on_cores(time, [(work, g, read, more) for g in groups if min(len(read[m]) for m in g) < processes])
        groups = groups[1:] + groups[:1]            # another core next time
    noise = lambda m: (re.findall(r"noise ([\d.]+)% a run", open(m + ".log").read()) or [""])[-1]
    return [dict(kernel=os.path.basename(m), search=os.path.basename(os.path.dirname(m)), cycles=median(x[0] for x in v), ns=median(x[2] for x in v), processes=len(v), noise=noise(m))
            for m, v in read.items() if v]


def rows(work, out, times):
    model = {"intel": "glc" if "amx_tile" in FLAGS else "icx", "amd": "zen5" if "avx512_vp2intersect" in FLAGS else "zen4" if "avx512f" in FLAGS else "zen3"}["amd" if "AuthenticAMD" in FLAGS else "intel"]
    each = []
    for t in times:
        x, m = PLANS[t["kernel"]], json.load(open(f"{work}/text/{t['kernel']}.json"))
        n = races.per_turn("+".join(x["formula"])) * m["copies"]
        curve, backend, at_once = races.backend(t["kernel"])
        each.append(dict(set=x["set"], curve=curve, backend=backend, family=t["kernel"].split(".")[1], formula="+".join(x["formula"]), engine=x["engine"], at_once=at_once, kernel=t["kernel"],
                         search=t["search"], cycles=round(t["cycles"] / n, 2), ns=round(t["ns"] / n, 3), processes=t["processes"], noise=t["noise"],
                         operations=round(sum(v for k, v in m["counts"].items() if k not in ("load", "store", "loadw")) / n, 1), bound=round(m["bounds"][model][0] / n, 1) if model in m["bounds"] else ""))
    with open(out + "/vector-kernels.csv", "w") as f:
        w = csv.DictWriter(f, list(each[0]), lineterminator="\n")
        w.writeheader(), w.writerows(each)


def summary(out, o):
    number = lambda k, v: float(v) if k in ("cycles", "ns", "bound") and v else v
    each = [{k: number(k, v) for k, v in r.items()} for r in csv.DictReader(open(out + "/vector-kernels.csv")) if r["kernel"] in PLANS]
    cells = collections.defaultdict(lambda: collections.defaultdict(list))          # (comparison, curve, backend, op, form): kernel: searches
    for r in each:
        for key in races.cells(r):
            cells[key][r["kernel"]].append(r)
    best = {}
    for key, kernels in cells.items():
        rs = min(kernels.values(), key=lambda rs: median(r["ns"] for r in rs))
        c = [r["cycles"] for r in rs]
        best[key] = dict(zip("comparison curve backend op form".split(), key), cycles=round(median(c), 1), ns=round(median(r["ns"] for r in rs), 3), spread=round(max(r["ns"] for r in rs) / min(r["ns"] for r in rs) - 1, 3), runs=len(c),
                         scenario="loop", at_once=rs[0]["at_once"], bound=rs[0]["bound"], kernel=rs[0]["kernel"], formula=rs[0]["formula"],
                         how="no timed search" if key[0] == "orders" and key[4] != "timed" else f"kernel, searched 20 + {o.seconds * SHORT.get(rs[0]['set'], 1):.0f} s a seed")
    with open(out + "/vector.csv", "w") as f:
        w = csv.DictWriter(f, "comparison curve backend op form base scenario cycles ns ratio spread runs how ratio_cycles bound at_once formula kernel".split(), lineterminator="\n")
        w.writeheader()
        for key, r in sorted(best.items()):
            b = best.get(key[:4] + (races.BASE[key[0], key[1]],))
            w.writerow(dict(r, base=b and b["form"], ratio=b and round(r["ns"] / b["ns"], 3), ratio_cycles=b and round(r["cycles"] / b["cycles"], 3)))


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("machine"), a.add_argument("--work", default=HERE + "/../../build/ablations/vector"), a.add_argument("--out", default=HERE + "/../results")
    a.add_argument("--sets", default="doublings points additions fields chains options splits open orders"), a.add_argument("--only", default=".", help="a pattern for the kernels' names")
    a.add_argument("--seeds", type=int, default=3), a.add_argument("--first", type=int, default=1), a.add_argument("--seconds", type=float, default=150), a.add_argument("--processes", type=int, default=5)
    a.add_argument("--steps", nargs="*", default=["write", "search", "time", "rows"])
    o = a.parse_args()
    work, sets = os.path.abspath(o.work), o.sets.split()
    names = [n for n, x in PLANS.items() if x["set"] in sets and re.search(o.only, n)]
    if "write" in o.steps:
        with Pool(len(os.sched_getaffinity(0))) as pool:
            list(pool.imap_unordered(write, [(PLANS[n], work) for n in names]))
    lacks = "$^" if "avx512ifma" in FLAGS else r"vpmadd52" if "avx512bw" in FLAGS else r"vpmadd52|%zmm|%k\d"
    names = [n for n in names if o.steps != ["summary"] and not re.search(lacks, open(f"{work}/text/{n}.s").read())]
    staged = [n for n in races.ORDERS if n in names and "orders" in sets]
    if "search" in o.steps:
        jobs = [(work, n, f"timed-{s}", s, 20, 0, o.seconds * SHORT.get(PLANS[n]["set"], 1)) for s in range(o.first, o.seeds + 1) for n in names]
        jobs += [(work, n, f"{k}-{s}", s, *(v or (None, 0)), 0) for k, v in STAGES.items() for s in range(1, (o.seeds if v else 1) + 1) for n in staged]
        failed = [x for x in on_cores(search, jobs) if x]
        if failed:
            sys.exit("no schedule, or a wrong one: " + " ".join(failed))
    if "time" in o.steps:
        subprocess.run(["cc", "-O2", "-o", work + "/loops", HERE + "/loops.c", "-ldl"], check=True)
        groups = collections.defaultdict(list)
        for n in names:
            groups[PLANS[n]["set"], races.backend(n)[:2]] += [p[:-3] for p in sorted(glob.glob(f"{work}/*-[0-9]*/{n}.so"))]
        times = timed(work, [g for g in groups.values() if g], o.processes)
        json.dump(times, open(work + "/times.json", "w"))
    if "rows" in o.steps:
        os.makedirs(f"{o.out}/{o.machine}", exist_ok=True)
        rows(work, f"{o.out}/{o.machine}", json.load(open(work + "/times.json")))
    if "rows" in o.steps or "summary" in o.steps:
        summary(f"{o.out}/{o.machine}", o)


if __name__ == "__main__":
    main()
