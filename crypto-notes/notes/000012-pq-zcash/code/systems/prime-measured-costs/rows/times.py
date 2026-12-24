#!/usr/bin/env python3
# usage: times.py DIR..   Sums up the logs of times.sh: medians by circuit, then each phase with its steps, time and peak memory.
# With several folders (repeated runs), phases show the median.
import re, sys, os
from statistics import median
steps, checks, starts, phases = {}, {}, {}, {}
for d in sys.argv[1:]:
    for f in sorted(x for x in os.listdir(d) if x.endswith(".log")):
        last, n = None, 0
        for l in open(f"{d}/{f}"):
            if m := re.match(r"# start (\S+)", l):
                starts.setdefault("laid out afresh" if f == "fresh.log" else "read from files", []).append(float(m[1]))
            elif m := re.match(r"# check (\w+): (\d+) bytes, (\S+) ms", l):
                checks.setdefault((m[1], int(m[2])), []).append(float(m[3]))
            elif m := re.match(r"# (\S+) s, peak (\S+) GiB: (.*)", l):
                t = [x.split() for x in m[3].split(", ")]
                for a, b in t:
                    steps.setdefault(a, []).append(float(b))
                last = (float(m[1]), float(m[2]), [float(b) for _, b in t])
            elif last:
                n += 1
                m = re.search(r"(\d+) after approval|(\d+) before approval, in all: (\d+)", l)
                k = m and (int(m[1]) if m[1] else int(m[3]) - int(m[2]))
                phases.setdefault((f[:-4], n, l.strip()), []).append((last[0], last[1], k and sum(last[2][-k:])))
                last = None
q = lambda v, p: sorted(v)[int(p * (len(v) - 1))]
for k, v in sorted(starts.items()):
    print(f"start, matrices {k}: {median(v):.1f} s")
for k, v in sorted(steps.items()):
    print(f"step {k}: median {median(v):.2f} s, 5% {q(v, .05):.2f}, 95% {q(v, .95):.2f}, of {len(v)}")
for (k, b), v in sorted(checks.items()):
    print(f"check {k}, {b} bytes: median {median(v):.1f} ms, of {len(v)}")
for (f, _, l), v in sorted(phases.items()):
    if f != "fresh":
        print(f"{f}: {l}: {median(x[0] for x in v):.2f} s" + (f", {median(x[2] for x in v):.2f} s after approval" if v[0][2] else "") + f", peak {max(x[1] for x in v):.2f} GiB")
