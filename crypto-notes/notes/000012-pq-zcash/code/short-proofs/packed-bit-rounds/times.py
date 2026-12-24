#!/usr/bin/env python3
"""Least values and medians of the phase times that the program times writes. The first run of each circuit is a warm-up."""

import re
import sys
from collections import defaultdict
from statistics import median

SYSTEMS = ("base", "control", "skew")
GROUPS = {
    "witness and accumulation": ("witness",),
    "zerocheck": ("skip", "fold", "zero", "zerocheck"),
    "lincheck and ring switch, or skew": ("lin", "bridge"),
    "the same, and the rows": ("lin", "bridge", "rows"),
}
runs = defaultdict(list)
for m in re.finditer(r"^(\w+) (\S+) (\d+) \| (.*)\n  (.*)$", sys.stdin.read(), re.M):
    if m[3] != "0":
        t = defaultdict(float)
        for name, x in re.findall(r"(\w+) ([\d.]+) \|", m[4] + m[5]):
            t[name] += float(x)
        runs[m[2], m[1]].append(t)


def med(circuit, f):
    return [[stat(f(t) for t in runs[circuit, s]) for s in SYSTEMS] for stat in (min, median)]


def show(name, v, form="%.1f"):
    print("  %-34s%-28s%s" % (name, *(" / ".join(form % x for x in row) for row in v)))


net = {}
print("Times in ms, base / control / skew: the fastest run, then the median.")
for c in dict.fromkeys(c for c, _ in runs):
    print("%s (%d runs)" % (c, len(runs[c, "base"])))
    net[c] = med(c, lambda t: t["total"] - t["grind"])
    show("proving, without proofs of work", net[c])
    for g, names in GROUPS.items():
        if c != "wallet" or g != "witness and accumulation":
            show(g, med(c, lambda t: sum(t[n] for n in names)))
    show("verifying", med(c, lambda t: t["verify"]))
    show("peak memory, MB", med(c, lambda t: t["kB"] * 1.024e-3), "%.0f")
print("wide tree")
show(
    "per wallet proof, T16/16 + T8/112",
    [[a / 16 + b / 112 for a, b in zip(x, y)] for x, y in zip(net["16-to-1"], net["8-to-1"])],
)
