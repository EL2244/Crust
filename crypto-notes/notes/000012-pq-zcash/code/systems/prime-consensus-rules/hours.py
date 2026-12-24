#!/usr/bin/env python3
# usage: hours.py TIMES..   Core-hours to index one epoch, from the step counts in builder/epoch.out.
# Each argument is a file written by builder/times.sh, or a number of seconds for every step.
import os, re, sys
from collections import defaultdict


def sections(path):
    shape = None
    for line in open(path):
        if line.startswith("##"):
            shape = line.split()[1]
        else:
            yield shape, line


if len(sys.argv) < 2:
    sys.exit("usage: hours.py TIMES..")
counts = list(sections(os.path.join(os.path.dirname(os.path.abspath(__file__)), "builder", "epoch.out")))
for arg in sys.argv[1:]:
    if os.path.exists(arg):
        seconds = {(shape, m[1]): float(m[2]) for shape, l in sections(arg) if (m := re.match(r"# (\w+): median (\S+)", l))}
    else:
        seconds = defaultdict(lambda: float(arg))
    print("##", os.path.basename(arg))
    for shape, line in counts:
        if m := re.match(r"(\w+) steps: ", line):
            hours = [int(n) * seconds[shape, c] / 3600 for n, c in re.findall(r"(\d+) (\w\w?)\b(?! all)", line)]
            if m[1] == "Stretch" and shape == "own":
                print("Stretches: %.1f core-hours, and %.1f to keep one current" % tuple(hours))
            elif m[1] != "Stretch" and (m[1], shape) != ("imported", "own"):
                print(f"{shape} shape, {m[1]}: {sum(hours):.1f} core-hours")
            if (m[1], shape) == ("direct", "own"):
                # Each inner node of the tree of prefixes is halved over the last stamp, and all later steps follow.
                late = {c: int(n) for n, c in re.findall(r"(\d+) (\w\w?)\b(?! all)", line)}
                late["sr"], late["sp"] = 1, late["st"] - 2
                cost = sum(n * seconds[shape, c] for c, n in late.items()) / 3600
                print(f"  after the last stamp: at least {sum(late.values())} steps, {cost:.1f} core-hours")
