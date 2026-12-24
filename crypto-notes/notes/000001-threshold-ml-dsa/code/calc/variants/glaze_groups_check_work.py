#!/usr/bin/env python3
"""The work of the key check on all sets at 17 of 25 for a key on small groups, by count and in the stored runs of the crate glaze-groups.
Run: python3 glaze_groups_check_work.py   (from code/calc/variants; needs numpy; a second)

It serves the limits in code/glaze/groups/README.md, and the hours of this check in proofs/glaze-groups.md.
Counts follow the walk of src/rests.rs. The example check prints the same counts from another program, which a test in tests/draws.rs holds to the draws of the walk. Memory counts the sums alone.
Runs are read from runs/times.txt (five parties of a key) and runs/check.txt (the other parties, memory and controls, in part beside much other work, so that its times scatter). The estimate takes the units of _check_units.py and one table that holds each copy once.
"""
import re
from math import comb
from pathlib import Path
from statistics import median

from _check_units import UNITS, minutes
from _group_keys import KEYS

RUNS, RESTS, POLYS, checks = Path(__file__).resolve().parents[2] / "glaze/groups/runs", comb(24, 16), 15, []
ROWS = {141: KEYS[17, 25, 3], 142: KEYS[17, 25, 4], 143: KEYS[17, 25, 5]}  # the rows of specs/glaze-groups.md, on ML-DSA-87
RUN = re.compile(r"row (\d+), key (\w+), party (\d+), depth (\d), threads (\d+): (?:(\d+) of \d+ rests pass; jobs (\d+), copies by count (\d+)|(.*) fails); processor (\d+) s, elapsed \d+ s, peak ([\d.]+) GB")
RATE = re.compile(r"row (\d+), key \w+, party \d+: on single rests, ([\d.]+) ms a copy and ([\d.]+) ms a check")


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


def walk(key, depth, kappa=None):
    """Jobs and copies of the walk. A job fixes the lowest idle parties, and draws for each set of further idle parties and each subset of the fixed ones."""
    kappa, left, jobs, copies = kappa or key.kappa, key.m - 1 - depth, 0, 0
    for free in range(left, key.n - depth):
        alike = comb(key.n - 2 - free, depth - 1)  # jobs whose highest fixed party has this many others above it
        jobs += alike
        copies += alike * sum(comb(free, s) * comb(depth, p) * kappa[s + p + 1] for s in range(left + 1) for p in range(depth + 1) if s + p + 1 > key.g0)
    return jobs, copies


def largest(key, depth):
    """Rests of the first job; GB of its lines of 32-bit sums with those of each level below; GB of the table of small sets in 64 bits."""
    free, left = key.n - 1 - depth, key.m - 1 - depth
    lines = sum(comb(free - k, s) for k in range(left + 1) for s in range(left - k + 1))
    return comb(free, left), 256 * POLYS * 4 * lines / 1e9, 256 * POLYS * 8 * (2 + key.n + comb(key.n - 1, 2)) / 1e9


def stored(name):
    """Runs and rates of a report, each with the kind of its command."""
    runs, rates = [], []
    for command, text in (x.split("\n", 1) for x in (RUNS / name).read_text().split("\n== ")[1:]):
        kind = "control" if "control" in command else "plain" if command.startswith("unset RUSTFLAGS") else "flags"
        runs += [dict(kind=kind, file=name, row=int(a), key=b, party=int(c), depth=int(d), threads=int(e), passed=int(f or 0), count=(int(g or 0), int(h or 0)), why=i, hours=int(j) / 3600, peak=float(k))
                 for a, b, c, d, e, f, g, h, i, j, k in RUN.findall(text)]
        rates += [(kind, int(a), float(b), float(c)) for a, b, c in RATE.findall(text) if " 7 0 1" in command]
    return runs, rates


if __name__ == "__main__":
    print("1. The walk over %d rests: row; h | millions of copies, each once | at the depths 1 to 4: jobs; millions of copies" % RESTS)
    for row, k in ROWS.items():
        print("%d; %d | %.2f | %s" % (row, k.h, k.counts()[2] / 1e6, " | ".join("%d; %.1f" % (j, c / 1e6) for j, c in (walk(k, d) for d in (1, 2, 3, 4)))))
    print("the largest job at the depths 1 to 4, rests; GB: %s; beside a table of %.2f GB" % (" | ".join("%d; %.2f" % largest(ROWS[142], d)[:2] for d in (1, 2, 3, 4)), largest(ROWS[142], 1)[2]))
    (timed, rates), (kept, more) = stored("times.txt"), stored("check.txt")
    runs, rates = timed + kept, rates + more
    whole, alone, controls = ([r for r in runs if f(r)] for f in (lambda r: r["threads"] > 1, lambda r: r["threads"] == 0, lambda r: r["kind"] == "control"))
    check("each run on all jobs passed all rests, on one key for each row", all(r["passed"] == RESTS for r in whole) and len({(r["row"], r["key"]) for r in whole + alone}) == len(ROWS) and len(whole + alone + controls) == len(runs))
    check("the counts of jobs and copies agree with those of the example", all(r["count"] == walk(ROWS[r["row"]], r["depth"]) for r in whole))
    check("control: with one window for each set they do not", all(r["count"] != walk(ROWS[r["row"]], r["depth"], dict.fromkeys(range(1, 10), 1)) for r in whole))
    check("with the largest job alone the process held %s GB, within 0.02 GB and 2%% of job and table" % ", ".join("%.2f" % r["peak"] for r in alone),
          [r["depth"] for r in alone] == [1, 2, 3, 4] and all(r["passed"] == largest(ROWS[142], r["depth"])[0] and abs(r["peak"] - sum(largest(ROWS[142], r["depth"])[1:])) < 0.02 + 0.02 * r["peak"] for r in alone))
    check("control: with variances wider by a tenth a rest failed the check on each row", sorted((r["row"], r["why"]) for r in controls) == [(row, "Check") for row in ROWS])

    print("2. Core-hours of a party at depth 2 on 8 threads: row | five parties: median; least; most | all parties of the key, most of them beside other work: count; most | GB at the peak, at most"
          " | five parties with no flag for the processor, beside other work: least; most | estimate %s, core-minutes; the first median over it" % UNITS)
    hours, spread, ratios = {}, [], []
    for row, k in ROWS.items():
        of = lambda f: [r for r in whole if r["row"] == row and r["depth"] == 2 and f(r)]
        five, every, plain = ([r["hours"] for r in of(f)] for f in (lambda r: r["file"] == "times.txt", lambda r: r["kind"] == "flags", lambda r: r["kind"] == "plain"))
        hours[row], guess = median(five), minutes(k.counts()[2], RESTS)
        checks.append(len(five) == len(plain) == 5 and sorted(r["party"] for r in of(lambda r: r["kind"] == "flags")) == list(range(25)))
        spread.append(max(five) / min(five))
        print("%d | %.2f; %.2f; %.2f | %d; %.2f | %.1f | %.2f; %.2f | %.0f; %.1f" % (row, hours[row], min(five), max(five), len(every), max(every),
              max(r["peak"] for r in of(lambda r: True)), min(plain), max(plain), guess, 60 * hours[row] / guess))
    check("each of the 25 parties ran once on each row", all(checks[-3:]))
    check("the five runs of a row agree within 2%", max(spread) < 1.02)
    other = [r for r in whole if r["depth"] != 2]
    check("single runs on row 142 beside other work, depth; core-hours; GB at the peak: " + " | ".join("%d; %.1f; %.1f" % (r["depth"], r["hours"], r["peak"]) for r in other), [r["depth"] for r in other] == [1, 3])

    print("3. Where the time goes: row | ms for a copy; for KeyCheck, on single rests | core-hours by these rates at depth 2: copies; checks | the median run over their sum | their sum at the depths 1 to 4"
          " | with no flag: ms; ms | the sum at the depths 1 to 4")
    for row, k in ROWS.items():
        (a, b), plain = ([median(x[at] for x in rates if x[:2] == (kind, row)) for at in (2, 3)] for kind in ("flags", "plain"))
        x, y = a * walk(k, 2)[1] / 36e5, b * RESTS / 36e5
        sums = lambda a, b: ", ".join("%.1f" % ((a * walk(k, d)[1] + b * RESTS) / 36e5) for d in (1, 2, 3, 4))
        ratios.append(hours[row] / (x + y))
        print("%d | %.2f; %.1f | %.2f; %.2f | %.2f | %s | %.2f; %.1f | %s" % (row, a, b, x, y, ratios[-1], sums(a, b), *plain, sums(*plain)))
    check("the rates give the median runs within 5%", all(abs(x - 1) < 0.05 for x in ratios))
    print("all checks hold" if all(checks) else "A CHECK FAILS")
