"""Terms quoted in proofs/gyre-helped.md, gyre-links.md and gyre-progress.md, as base-2 logarithms.

Run: python3 gyre_helped.py
Prices and constants are read from the stored outputs named below. Each line ends with a test of the figure that the page prints.
"""
import re
import sys
from fractions import Fraction as F
from math import ceil, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
Q = 8380417
DELTA = -174.8  # failure rate of ML-KEM-1024, FIPS 203, Table 1
HASH_CALL = 18  # gates of one hash call, security/margins.md, the method
missed = 0


def stored(name, pattern):
    return [float(x) for x in re.search(pattern, (CALC / name).read_text(), re.S).groups()]


def add(*terms):
    top = max(terms)
    return top + log2(sum(2.0 ** (t - top) for t in terms))


def root(f, target):
    """The x in [0, 300] at which the rising f meets the target."""
    lo, hi = 0.0, 300.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < target else (lo, mid)
    return lo


def line(label, value, printed, met):
    global missed
    missed += not met
    print(f"  {label}: {value}; page {printed}: {'ok' if met else 'MISSED'}")


def under(label, x, bound):
    line(label, f"2^{x:.1f}", f"under 2^{bound}", x < bound)


def about(label, x, figure, digits=1):
    line(label, f"2^{x:.{digits}f}", f"2^{figure}", round(x) == figure)


def up_to(label, x, figure):
    line(label, f"2^{x:.1f}", f"up to 2^{figure}", figure <= x < figure + 1)


print("gyre-helped.md, section 4: counts in key generation at N = 1024")
for label, per in (("test of form, terms", 3124), ("batch of products, shows and random sharings", 2 * 2816)):
    line(label, per * 1024, f"under {2 ** 24}", per * 1024 < 2 ** 24)

print("gyre-links.md, Theorem 5")
QA, DA, N = 96, 64, 80  # the last row of the table in section 4
under("collisions among honest calls, by the rule on collisions", 2 * add(1 + (1 + DA + QA) / 2, N) + add(QA, N) - 512, -252)
(price,) = stored("security/solver-work.out", r"MLWE-65 in core-SVP: [\d.]+ classical, ([\d.]+) quantum")
print(f"  quantum price of MLWE-65 in core-SVP, from security/solver-work.out: 2^{price}")
for label, evals, points, figure in (("eight lookups, computed and undone", 4, 4, 78), ("one lookup", 0, 1, 82)):
    about(f"queries at which the products pass it, {label}", (price - evals - points) / 2, figure, 2)
    about("  the same with the n = 2^80 points of honest calls", root(lambda q: evals + q + add(points + q, N), price), figure, 2)

print("gyre-links.md, section 4: terms that the table leaves out, at n = 2^80")
new = lambda seeds: add(N, seeds) + seeds - 249
under("new, one committee of 25", new(log2(25)), -164)
about("new, 2^40 link seeds", new(40), -129)
for members, bound in ((25, -129), (128, -126)):
    under(f"failures on 2 N N_L links, {members} members, 2^40 link seeds", log2(2 * members) + 40 + DELTA, bound)
under("failures on N_L^2 links", 80 + DELTA, -94)
about("equal ciphertexts on N_L^2 links", 2 * 80 - 256, -96)

print("gyre-progress.md, section 2: the signer of ML-DSA-87 on random functions")
(chi,) = stored("security/ladder-t0-chi.out", r"ML-DSA-87, all but 2\^-256 of keys: chi >= ([\d.]+)")
loop, bad = stored("security/ladder-t0-fourier.out", r"ML-DSA-87\n.*?2\^-20 at L = (\d+): (-[\d.]+)")
(short,) = stored("common/loop_bounds.out", r"ML-DSA-87: SampleInBall at 256 bytes 2\^(-[\d.]+)")
norms = F(((2 * (2 ** 19 - 120) - 1) ** 1792 * (16 * 523535) ** 2048 << 64) // (2 ** (20 * 1792) * Q ** 2048), 1 << 64)  # rounded down
line("both norm tests pass", f"{int(norms * 10 ** 5) / 10 ** 5:.5f}", "0.258", norms >= F(258, 1000))
# A good matrix has L eps* <= 2^-20 (Lemmas 6 and 7 of low-bits.md), and Lemma 4 of gyre-joins.md loses 2^-97 to its two means.
rate = F(258, 1000) * F(round(1000 * chi), 1000) - F(1, 2 ** 20 * int(loop)) - F(1, 2 ** 97)
line("a pass signs, on a good key and matrix", f"{int(rate * 10 ** 5) / 10 ** 5:.5f}", "above 0.066", rate > F(66, 1000))
under("bad keys (2^-258 in Table 4 of low-bits.md) and bad matrices", add(-258, bad), -257)
# The share of strings at which SampleInBall runs out is within 2^-200 of its mean, by the same two means, and is doubled for the real masses.
under("1000 passes give no signature, or one stops", add(1000 * log2(1 - 0.066), log2(1000) + 1 + add(short, -200)), -98)

print("gyre-progress.md, section 2: attempts, and the work up to which r MLWE terms for each request sum to 2^-64")
slow, fast = (stored("gyre/progress.out", rf"rate {r}: [^:]*: \d+ (\d+) (\d+)") for r in ("0.059", "0.18"))
for attempts, figure in ((slow[0], 12), (fast[0], 4)):
    line(f"batches of 64 for {attempts:.0f} attempts", ceil(attempts / 64), f"at least {figure}", ceil(attempts / 64) == figure)
(key,) = stored("margins/tables.out", r"\| ML-DSA-65, MLWE \|(?: [\d.]+ \|){5} ([\d.]+) \|")
(masks,) = stored("margins/tables.out", r"\| Gyre's masks \| 1,280 unknowns[^|]*\|(?: [\d.]+ \|){3} ([\d.]+) \|")
print(f"  prices in gates, from margins/tables.out: the key's instance 2^{key}, the masks' own 2^{masks}")
for label, requests, r, figures in (("one request", 0, slow[0], (130, 214, 140)), ("2^64 requests", 64, slow[1], (65, 149, 10))):
    each = 64 + requests + log2(r)  # each term may reach 2^-each
    up_to(f"{label}, r = {r:.0f}, linear rule, the key's instance", key - each, figures[0])
    up_to(f"{label}, r = {r:.0f}, linear rule, the masks' own", masks - each, figures[1])
    up_to(f"{label}, r = {r:.0f}, root rule, the masks' own", masks - 2 * each, figures[2])
under("gates for each of 2^64 requests on the key's instance, against one hash call", key - 128 - log2(slow[1]) - 64, HASH_CALL)

print("gyre-progress.md, sections 2 and 7: sought failures N_P Q delta")
for batches, figure in ((40, -66), (60, -46)):
    under(f"2^{batches} batches of 25, 2^64 calls in each wait", batches + log2(25) + 64 + DELTA, figure)
under("cloned processes, N_P = 25, 2^128 calls", log2(25) + 128 + DELTA, -42)
void = -128 - DELTA
line("cloned processes, N_P at which the term reaches 1", f"2^{void:.1f}", "void from 2^47", ceil(void) == 47)

sys.exit(1 if missed else 0)
