#!/usr/bin/env python3
"""aim.py BUILD CPUS OUT [ssbd]: the pointer probe (aim.c) on the procedures of the four programs, the calls of quorum-65 and of its calling program and
the calls of a signature in the others; BUILD is the folder of build.sh.

A run is one operation after training at one group of 16 code offsets with one stride.  It touches the line that the secret words name if this is cached
after a call, and is followed if after three or more.  Each operation gets a process for each stride, each in one of the eight links of build.sh; the two controls get eight.  STRIDES (0: no
training), ROUNDS and ONLY (a pattern on 'set op') change the selection.  OUT gets a row for each operation.  The last line is FAIL if a process failed, the
line that no word names was cached as often, a run missed the direct load, a folder of calls or procedures had no operation that ran (under ONLY, a folder
with a match; no match at all fails too), or more runs of one touched the named line than the other; else PASS.  The count for the
control says whether training took hold.

aim.py join CORE:TRAINING:FILE...: adds such files up, and prints the sums for calls, procedures and controls and the operations that touched a line."""
import csv, glob, os, re, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor
from queue import Queue

SUMS = "processes runs followed touched touched_unnamed".split()

if sys.argv[1] == "join":
    rows = {}
    for core, trained, file in (x.split(":") for x in sys.argv[2:]):
        for r in csv.DictReader(open(file)):
            for name in {(r["set"], r["op"]), ("all", r["kind"]) if r["set"] != "-" else (r["set"], r["op"])}:
                sums = rows.setdefault((core, r["switch"], trained, r["kind"], *name), {"ops": set(), "touched_ops": set(), "most": 0, **dict.fromkeys(SUMS, 0)})
                sums.update({k: sums[k] + int(r[k]) for k in SUMS}, most=max(sums["most"], int(r["most"])))
                sums["ops"].add((r["set"], r["op"])), int(r["touched"]) and sums["touched_ops"].add((r["set"], r["op"]))
    print("core,switch,training,kind,set,op,operations,operations_touched," + ",".join(SUMS) + ",most")
    for k, s in rows.items():
        if k[4] in ("all", "-") or s["touched"] or s["touched_unnamed"]:
            print(*k, len(s["ops"]), len(s["touched_ops"]), *(s[x] for x in SUMS), s["most"], sep=",")
    sys.exit()
build, cpus, out, *ssbd = sys.argv[1:]
here, env = os.path.dirname(os.path.abspath(__file__)), os.environ.get
x86 = os.uname().machine == "x86_64"
strides = [int(x) for x in env("STRIDES", "0" + x86 * " 8 16 24 32 48 64 128 256 1024 2048 -8 -16 -24 -32 -48 -64 -80 -128 -256 -2048").split()]
aim = build + "/aim"
# The calls of the training go through return addresses, so that no indirect jump of the binary is predicted into its code.
subprocess.run(["cc", "-O2", *x86 * ["-mindirect-branch=thunk", "-fcf-protection=none"], "-rdynamic", "-I", here + "/../../../../../tools/ct", here + "/aim.c", "-o", aim, "-ldl"], check=True)
only = r"quorum-65 |caller | (make|begin|sign\d)$"
adapter = lambda folder, link: f"{build}/{link % 8}/{os.path.basename(folder)}.so:{folder}"
ops = [(None, "-", "control"), (None, "-", "direct")]
folders = sorted(glob.glob(build + "/parts/*") + glob.glob(build + "/calls/*"))
for folder in folders:
    listed = subprocess.run([aim, adapter(folder, 0)], check=True, capture_output=True, text=True).stdout
    ops += [(folder, *l.split()) for l in listed.splitlines() if "control_" not in l and re.search(env("ONLY", only if "/calls/" in folder else "."), l)]
free = Queue()
for c in cpus.split(","):
    free.put(c)


def process(job):
    (folder, name, op), stride, link = job
    cpu = free.get()
    p = subprocess.run(["taskset", "-c", cpu, aim, adapter(folder, link) if folder else "-", name, op, str(stride), *ssbd], capture_output=True, text=True)
    free.put(cpu)
    return p.returncode, p.stderr.strip(), [[int(x) for x in l.split()] for l in p.stdout.splitlines()]


jobs = [(o, s, zlib.crc32(f"{o[1:]}{s}".encode()) + k) for o in ops for k in range(int(env("ROUNDS", 1)) * (1 if o[0] else 8)) for s in strides]
with ThreadPoolExecutor(free.qsize()) as pool:
    done = list(pool.map(process, jobs))
bad, control, ran = False, "", set()
with open(out, "w", newline="") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("set op kind switch processes runs pairs followed processes_followed most stride offset touched touched_unnamed most_unnamed".split())
    for o in ops:
        own = [(j, d) for j, d in zip(jobs, done) if j[0] == o]
        if all(d[1] == "no secret word" for _, d in own):
            print("no secret word:", *o[1:])
            continue
        failed = [d for _, d in own if d[0] or not d[2]]
        runs = [(r[2], j[1], r[0], r[1], r[3]) for j, d in own for r in d[2]]
        top = max(runs, default=(0,) * 5)
        followed, unnamed = sum(r[0] >= 3 for r in runs), max((r[4] for r in runs), default=0)
        many = sum(any(r[2] >= 3 for r in d[2]) for _, d in own)
        kind = "control" if not o[0] else "procedure" if "/parts/" in o[0] else "call"
        touched, other, ran = sum(r[0] > 0 for r in runs), sum(r[4] > 0 for r in runs), ran | {o[0]}
        w.writerow([*o[1:], kind, "SSBD" if ssbd else "none", len(own), len(runs), top[3], followed, many, *top[:3], touched, other, unnamed])
        if o[2] == "control":
            control = f"the control was followed in {many} of {len(own)} processes"
        if failed or (unnamed >= 3 and o[2] != "direct") or (o[0] and (followed or touched > other)) or (o[2] == "direct" and followed < len(runs)):
            bad = True
            print(*o[1:], f"failed {len(failed)} {failed[0][:2]}" if failed else f"touched {touched}, followed {followed}, unnamed {unnamed}")
idle = [f for f in folders if f not in ran and (not env("ONLY") or any(o[0] == f for o in ops))]
for f in idle:
    print("no operation ran:", os.path.relpath(f, build))
bad = bad or bool(idle) or ran <= {None}
print("FAIL" if bad else "PASS", control)
sys.exit(int(bad))
