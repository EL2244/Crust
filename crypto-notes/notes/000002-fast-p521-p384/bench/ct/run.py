#!/usr/bin/env python3
"""The timing test for Go: run.py OUT BACKEND... [options].  It drives build/ctgo and takes the verdicts from the shared judge.

Every operation of every backend is a cell.  A cell is sampled by --processes
processes at once, each pinned to one of --cpus, with tables and seeds of its
own.  Cells with flags are sampled again in new processes.  Writes OUT/cells.csv
(one line per cell) and OUT/figures.csv.gz (one line per class and figure), and
continues an interrupted run.
"""
import argparse, csv, gzip, json, multiprocessing, os, pickle, re, shlex, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.append(os.environ.get("CT", HERE + "/../../../../tools/ct"))
import judge, kinds

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("out")
ap.add_argument("adapters", nargs="*")
ap.add_argument("--sample", default=HERE + "/build/@/ctgo", help="an @ becomes the seed modulo 8")
ap.add_argument("--only", default=".", help="regular expression on 'lib curve op'")
ap.add_argument("--classes", default="", help="regular expression: only these classes of inputs, beside the references and delays")
ap.add_argument("--processes", type=int, default=8)
ap.add_argument("--cpus", default=None, help="e.g. 2,3,4,5; default: all but the first")
ap.add_argument("--calls", type=int, default=20000, help="calls wanted per class, history and process")
ap.add_argument("--seconds", type=float, default=30, help="most time per process")
ap.add_argument("--rounds", type=int, default=3, help="most rounds of processes, until the limit meets the target")
ap.add_argument("--target", type=float, default=0.0005, help="limit wanted, as a share of the call")
ap.add_argument("--ssbd", action="store_true", help="disable speculative store bypass")
ap.add_argument("--options", default="", help="passed on to ctgo, e.g. '-w 400'")
ap.add_argument("--no-smt", action="store_true", help="cores are not shared: take all calls as quiet (needed with coarse timers)")
ap.add_argument("--alone", type=float, help="the probe's reading that counts as quiet, e.g. beside a steady thread of one's own")
ap.add_argument("--label", default="", help="name of the processor; default: from /proc/cpuinfo (on macOS give it, and --cpus for the number of processes at once)")
ap.add_argument("--seed", type=int, default=None)
ap.add_argument("--hold", default="", help="command put before each batch, e.g. 'flock /tmp/bench.lock'")
ap.add_argument("--batch", type=float, default=300, help="most seconds of sampling per batch")
ap.add_argument("--scratch", default=tempfile.gettempdir())
ap.add_argument("--keep", help="directory for the raw files, which are otherwise deleted")
ap.add_argument("--workers", type=int, default=4)
ap.add_argument("--stage", help=argparse.SUPPRESS)
a = ap.parse_args()
cpus = [int(c) for c in a.cpus.split(",")] if a.cpus else sorted(os.sched_getaffinity(0))[1:]


def processor():
    info = dict(re.findall(r"^(.*?)\s*: (.*)$", open("/proc/cpuinfo").read().split("\n\n")[0], re.M))
    keys = "model name", "cpu family", "model", "stepping", "microcode", "CPU implementer", "CPU part"
    return " ".join(f"{k} {info[k]}" for k in keys if k in info)


def prepare(job, p):
    data, names = kinds.table(job["curve"], job["inputs"], p["inputs"], job["key"], a.classes)
    with open(p["table"], "wb") as f:
        f.write(data)
    return names


def sample(job):
    todo = list(job["processes"])
    calls = 2 * a.calls * len(job["names"])
    while todo:
        now, todo = todo[:len(cpus)], todo[len(cpus):]
        running = [subprocess.Popen([a.sample.replace("@", str(p["seed"] % 8)), "-s", str(a.seconds), "-n", str(calls), "-r", str(p["seed"]), "-c", str(c),
                                     "-m", ("1f80", "1fa0")[p["inputs"] % 2]]  # MXCSR of a fresh thread; after an inexact result
                                     + ["-b"] * a.ssbd + a.options.split()
                                     + [job["adapter"], job["curve"], job["op"], p["table"], p["raw"]])
                   for p, c in zip(now, cpus)]
        if any([r.wait() for r in running]):
            sys.exit(f"sample failed: {job['key']}")


def evaluate(job, pool):
    raws = [p["raw"] for p in job["processes"]]
    quiet = float("inf") if a.no_smt else a.alone or judge.alone(raws)
    processes = list(pool.map(judge.reduce, raws, [len(job["names"])] * len(raws), [quiet] * len(raws)))
    for (h, _), p in zip(processes, job["processes"]):
        h["table"] = p["inputs"]
    if os.path.exists(job["result"]):
        processes += pickle.load(open(job["result"], "rb"))[2]
    rows, cell = judge.judge(processes, job["names"])
    cell.update(probe_alone=quiet, counter=processes[0][0]["counter"], cpu=a.label or processor())
    pickle.dump((rows, cell, processes, job["names"]), open(job["result"], "wb"))
    for p in job["processes"]:
        if a.keep:
            shutil.move(p["raw"], f"{a.keep}/{job['key']}.{p['seed']}.raw")
        else:
            os.remove(p["raw"])
        os.remove(p["table"])


if a.stage:  # one batch, called from below
    jobs, done, start = json.load(open(a.stage)), [], time.time()
    with ProcessPoolExecutor(a.workers, multiprocessing.get_context("fork")) as pool:
        for job in jobs:
            if done and time.time() - start + a.seconds * -(-a.processes // len(cpus)) > a.batch:
                break
            job["names"] = list(pool.map(prepare, [job] * a.processes, job["processes"]))[0]
            sample(job)
            done.append(job)
        for job in done:
            evaluate(job, pool)
    json.dump(done, open(a.stage, "w"))
    sys.exit()


def wanting(result, processes):
    """No result yet, or fewer processes than allowed and a limit above the target (flags play no part in the first series)."""
    if not os.path.exists(result):
        return True
    c = pickle.load(open(result, "rb"))[1]
    if result.endswith(".2.pickle"):  # a repeat has eight processes or more, and goes on while a flag is open
        key = os.path.basename(result)[:-len(".2.pickle")]
        first = load(key, 1)[0]
        judge.confirm(first, load(key, 2)[0])
        return c["processes"] < processes and (c["processes"] < 8 or any(r["flag"] == "open" for r in first))
    return c["processes"] < processes and not (c["limit_shift_quiet"] <= max(0.5, a.target * c["cycles"])
                                                and c["limit_late_quiet"] + c["limit_scatter_quiet"] < float("inf"))


def series(cells, number):
    for i in range(max(a.rounds, -(-8 // a.processes) * (number == 2))):
        more(cells, number, (i + 1) * a.processes)


def more(cells, number, processes):
    jobs = []
    for c in cells:
        result = f"{a.out}/cells/{c['key']}.{number}.pickle"
        seed = (int(time.time()) if a.seed is None else a.seed + 2 * processes + number) * 1000
        files = lambda i: f"{scratch}/{c['key']}.{i}"
        if wanting(result, processes):
            tables = [seed + i for i in range(processes)]
            if number == 2:  # the tables of the first series again, first those with an unusual input
                rows, first = load(c["key"], 1)[0], pickle.load(open(result.replace(".2.pickle", ".1.pickle"), "rb"))[2]
                tables = list(dict.fromkeys([r["table"] for r in rows if r["flag"] and "table" in r] + [h["table"] for h, _ in first])) + tables
            tables = tables[processes - a.processes:]
            jobs.append(dict(c, result=result, processes=[dict(seed=seed + i, inputs=tables[i], table=files(i) + ".table", raw=files(i) + ".raw")
                                                          for i in range(a.processes)]))
    while jobs:
        json.dump(jobs, open(f"{scratch}/jobs.json", "w"))
        subprocess.run(shlex.split(a.hold) + [sys.executable, __file__] + sys.argv[1:] + ["--stage", f"{scratch}/jobs.json"], check=True)
        done = json.load(open(f"{scratch}/jobs.json"))
        jobs = jobs[len(done):]
        for job in done:
            _, c, _, _ = pickle.load(open(job["result"], "rb"))
            print(f"{job['key']:36} series {number}, {c['processes']:2} processes: {c['cycles']:9.0f} cycles, quiet {c['quiet']:.2f}, limit {c['limit_shift_quiet']:.2f},"
                  f" flags {c['flags']}", flush=True)


os.makedirs(a.out + "/cells", exist_ok=True)
cells, wrong = [], set()
for adapter in a.adapters:
    for line in subprocess.run([a.sample.replace("@", "0"), adapter], check=True, capture_output=True, text=True).stdout.splitlines():
        lib, curve, op, letters = line.split()
        if re.search(a.only, line) and re.search("[A-Z]", letters):
            cells.append(dict(adapter=adapter, curve=curve, op=op, inputs=letters, key=f"{lib}.{curve}.{op}" + ".ssbd" * a.ssbd))


def load(key, number):  # judged anew from the figures of the processes
    _, cell, processes, names = pickle.load(open(f"{a.out}/cells/{key}.{number}.pickle", "rb"))
    rows, new = judge.judge(processes, names)
    return rows, {**new, **{k: v for k, v in cell.items() if k not in new}}  # the judge's columns first


with tempfile.TemporaryDirectory(dir=a.scratch) as scratch:
    series(cells, 1)
    series([c for c in cells if load(c["key"], 1)[1]["flags"]], 2)

expected = {"clean": "pass", "reload_indexed": "pass", "branch": "differs", "branch_rare": "differs", "lookup_large": "differs"}
number = lambda v: f"{v:.4g}" if isinstance(v, float) else v
with open(a.out + "/cells.csv", "w") as f, gzip.open(a.out + "/figures.csv.gz", "wt") as g:
    keys = sorted(n[:-9] for n in os.listdir(a.out + "/cells") if n.endswith(".1.pickle"))
    for i, key in enumerate(keys):
        rows, cell = load(key, 1)
        if os.path.exists(f"{a.out}/cells/{key}.2.pickle"):
            judge.confirm(rows, load(key, 2)[0])
        cell["verdict"] = judge.verdict(rows, cell)
        if cell["lib"] == "control" and not cell["verdict"].startswith(expected.get(cell["op"], "")):
            wrong.add(key)
        found = sorted((r for r in rows if r["flag"] in ("stands", "open", "flagged")), key=lambda r: (r["flag"] != "stands", -abs(r["z"])))
        cell["largest"] = "; ".join(f"{r['cls']} {r['history']} {r['state']} {r['figure']} {r['estimate']:+.3g} ({r['error']:.2g}) {r['flag']}"
                                    for r in found[:3])
        columns = "cls history state figure estimate error z processes flag repeat repeat_error note".split()
        if i == 0:
            csv.writer(f).writerow(cell.keys())
            csv.writer(g).writerow(["cell"] + columns)
        csv.writer(f).writerow(number(v) for v in cell.values())
        csv.writer(g).writerows([key] + [number(r.get(c, "")) for c in columns] for r in rows)
        print(f"{key:36} {cell['verdict']:17} limit {cell['limit_shift_quiet']:7.2f} | {cell['limit_shift_shared']:7.2f}  {cell['largest']}")
if wrong:
    sys.exit(f"controls that did not behave as expected: {sorted(wrong)}")
