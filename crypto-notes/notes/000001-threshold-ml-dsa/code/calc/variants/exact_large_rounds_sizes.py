"""Sizes in the theorem on Yedoma for large groups in fewer rounds (proofs/exact-large-rounds.md, end of section 3).

Run:  python3 exact_large_rounds_sizes.py

Forms and attempts of the cells come from exact_large_rounds.out, slots and lanes from _large.py, and delta and the middle term from exact_seeds_rates.out
and exact_large_costs.out. A batch holds two attempts at each slot and lane. They take one batch of parts, one of attempts and, in most forms, one turn,
and each holder has one own key for each of these. Batches are taken not to fail.
"""
import re
import sys
from math import exp, log2
from pathlib import Path

from _large import Large

HERE, bad = Path(__file__).resolve().parent, []
read = lambda name: (HERE / name).read_text()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


sizes = eval(re.search(r"^SIZES = (.*)$", read("exact_large_rounds.py"), re.M)[1])
cells, at = {}, None
for line in read("exact_large_rounds.out").splitlines():
    if m := re.match(r"\((\d+), \d+, (\d)\) within", line):
        at = int(m[1]), int(m[2])
    elif (m := re.match(r" +at ([\d.]+): (?:whole|staged), k \d+, turn (\w+).*?; ([\d.]+) attempts", line)) and at[1] == 2 and float(m[1]) <= 24:
        cells[at[0], float(m[1])] = m[2] != "none", float(m[3])
rates = read("exact_seeds_rates.out")
tries, middle = map(float, re.search(r"take 2\^([\d.]+) attempts; the middle term is 2\^(-[\d.]+)", rates).groups())
delta = max(float(re.search(r"\[26, 17, 15\] 77 ; (-[\d.]+)", rates)[1]), float(re.search(r"overflow in an attempt that passes: 2\^(-[\d.]+)", read("exact_large_costs.out"))[1]))

print("PRF terms for own keys over 2^64 signatures, log2, on pair keys. Holders: attempts of a batch | within 4.5, 6, 8, 12, 16 and 24 rounds | at ten attempts | the base")
terms, base = [], []
for N, f, T, o in sizes:
    e = Large(N, f, 2, None, o.get("w", 8), o.get("lanes", 4), True)
    count = lambda batches, attempts: 64 + log2(N * batches * attempts / (2 * e.k * e.l))
    row = [count(2 + cells[N, r][0], cells[N, r][1]) for r in (4.5, 6, 8, 12, 16, 24)]
    terms, base = terms + row + [count(3, 10)], base + [count(2, 2 ** (tries - 64))]
    print(f"   {N}: {2 * e.k * e.l} |", ", ".join("%.1f" % x for x in row), "| %.1f | %.1f" % (terms[-1], base[-1]))
check("all cells lie between 2^%.1f and 2^%.1f, under 2^69" % (min(terms), max(terms)), max(terms) < 69)
check("with two batches and one attempt at a time the count returns the 2^67 of proofs/exact-on-large.md", all(round(x) == 67 for x in base))
Q = 10 * 2.0 ** 64
print(f"delta 2^{delta}; ten attempts for each of 2^64 signatures are 2^{log2(Q):.2f}")
check("theta^Q at theta = 1 + delta/4 is %.3f, under 1.05" % (x := exp(Q * 2 ** delta / 4)), x < 1.05)
check("control: at theta = (1 + delta/4)/(1 - delta) it is %.3f" % (x := exp(1.25 * Q * 2 ** delta)), x > 1.05)
check("the middle term is 2^%.1f, under 2^-121" % (x := middle + log2(Q) - tries), x < -121)
sys.exit(1 if bad else 0)
