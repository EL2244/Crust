#!/usr/bin/env python3
"""python3 code/calc/terms/gyre_reduction.py

Terms that four pages evaluate at single counts: ideas/test-opened/gyre-reduction.md, proofs/hash-query-cap.md,
security/ladder-hidden.md and proofs/lower-bounds/joint-rounds.md, with the count of proofs/counted-reductions.md behind the first.
Prices and counts are read from the named outputs. Each line gives the value found and the figure that the page prints."""
import re
import sys
from math import ceil, comb, log2, sqrt
from pathlib import Path

CALC, bad = Path(__file__).resolve().parents[1], 0


def read(name, pattern):
    return float(re.search(pattern, (CALC / name).read_text(), re.M | re.S)[1])


def check(name, found, printed, ok):
    global bad
    bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {found}; printed {printed}")


def near(name, x, printed, digits=0):
    """A base-2 logarithm that the page prints to the nearest digit."""
    check(name, f"2^{x:.2f}", f"2^{printed}", round(x, digits) == printed)


def up(name, x, printed, digits=0):
    """A base-2 logarithm that the page rounds up."""
    check(name, f"2^{x:.2f}", f"2^{printed}", ceil(x * 10**digits) / 10**digits == printed)


def one_at(f):
    """The base-2 logarithm of the count at which the rising term f, also a logarithm, reaches 1."""
    lo, hi = 0.0, 600.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return hi


print("1. gyre-reduction.md, running time: the plateau on the key's instance at 2^64 signatures")
gates = read("margins/tables.out", r"^\| gates \| ([\d.]+)")
sieve = read("margins/tables.out", r"^\| q40 \| ([\d.]+)")
tries = 64 - log2(read("gyre/circuit.out", r'"accept": ([\d.]+)'))
L, g, w, STEP = 814, 2**13, 2**20, log2(72)  # passes, steps for a permutation, bits of a message, gates for a step
price = lambda n: g * (n // 1088 + 2)
worst = 208 * L**2 * (2**28 + 10 * g) + 2**7 * w + 2 * price(w + 2**14)  # steps in lean/Cost/Statement/Gyre.lean, for one attempt
simulated, own = 182000200 + 10 * g, 686000100 + 10 * g  # asking and hybridHost_made in lean/Cost/Proof/Gyre/
rest = 208 * L * 300 + 18320000000 + 1358 * g + 10 * w + price(w + 2**14)
mean = (L - 1) * simulated + L * own + rest
print(f"     prices {gates} and {sieve} bits, 2^{tries:.2f} attempts, 72 gates a step")
up("each attempt at its worst, in gates", 2 * tries + log2(worst) + STEP - gates, -9)
x = 2 * tries + log2(worst) + STEP - sieve
check("the same with a quantum sieve", f"2^{x:.2f}", "over 1", x > 0)
check("steps of an attempt, mean and worst (counted-reductions.md)", f"2^{log2(mean):.2f}, 2^{log2(worst):.2f}",
      "under 2^39.5, 2^55.1", log2(mean) < 39.5 and log2(worst) < 55.1)
for n in (64, tries):
    x = n + 1 + 2 * log2((2**40 - 2**39.5) / 2**55.1)
    check(f"2^{n:.1f} attempts pass 2^40 steps each, minus the logarithm of the chance", f"2^{x:.2f}", "over 2^31", x > 31)
up("one budget of 2^40 steps an attempt, in gates", 2 * tries + 40 + STEP - gates, -24)
up("the same with a quantum sieve", 2 * tries + 40 + STEP - sieve, -12)

print("2. hash-query-cap.md, limits: the step to the published problem and the sponge")
calls = read("margins/cap_moulin.out", r"Unaided Moulin, lopsided key: .*? up to 2\^([\d.]+) calls")
loss = read("margins/tables.out", r"^\| \[Unaided Moulin, lopsided key\][^\n]*?Lopsided key, ([\d.]+)")
near(f"Q^2 2^-384 at 2^{calls} calls", 2 * calls - 384, -3.4, 1)
c = 2 ** (2 * calls - 384 + loss)
x = -log2((sqrt(1 + 4 * c) - 1) / (2 * c))  # the root of y + c y^2 = 1
check(f"bits by which it lowers the count at which the bound reaches 1, under the factor 2^{loss}", f"{x:.2f}", "under 0.2", x < 0.2)
finer = (log2(comb(256, 49)) + 49 - 1) / 2 - 384  # sqrt(N/2)/M in ladder-lemmas.md, for the N challenges of ML-DSA-65
near("the finer step, for each call", finer, -271.8, 1)
near("the finer step at 2^186 calls", 186 + finer, -85.8, 1)
sponge = lambda q: log2((2**q + 1) * 2.0**-254 + ((2**q + 1) * 2.0**-254.5)**2)  # Lemma 1 of sponge.md
near("the term of the sponge at 2^186 calls", sponge(186), -68)
near("the same at 2^224", sponge(224), -30)
near("the count at which it reaches 1", one_at(sponge), 254)

print("3. ladder-hidden.md: messages with one mu in majority Moulin, and Moulin in two rounds")


def collide(q, d, h, messages):
    """Gains.quantum.collide at k = 1 (lean/Common/Hops/Gains.lean), as lean/MoulinMajority/Model/CleanBound.lean calls it."""
    n = 1024 * (messages + 2)
    return 2 * log2(2 * sqrt(2 * (d + h)) * sqrt(q + h) + n) + log2(q + h + n) - 512


full = lambda q: collide(2**q, 2**q, 2**90, 2**90)  # the cap on messages, and as many classical queries
near("classical queries, the count at which Q^2 2^-513 reaches 1", one_at(lambda q: 2 * log2(2**q + 1024 * (2**90 + 2)) - 513), 256.5, 1)
near("full depth, 2^128 quantum queries", full(128), -125)
near("full depth, the count at which the term reaches 1", one_at(full), 170)
batch = lambda f: log2(2**-129.5 + 768 * (f + 1) * 2.0**-134)  # Theorem 1 of moulin-two-rounds.md
near("a started batch at T = 17, f = 8", batch(8), -121)
near("2^64 batches at f = 8", 64 + batch(8), -57)
near("2^64 batches at f = 63", 64 + batch(63), -54)

print("4. joint-rounds.md: Table 4, Proposition JT7 and Table 5")
near("attempts for the longest 2^-19 of the latents", read("variants/corner_prove_joint_table.out", r"give the key: 2\^([\d.]+) on row 68") + 19, 43.9, 1)
before = read("variants/glaze_sized_rows.out", r"^ok +68 87[^|]*\| ([\d.]+);")
ripple = read("variants/glaze_sized_rows.out", r"^4\. row.*?^ok +68 \|[^|]*\|[^;]*;[^;]*; ([\d.]+);") - 0.0001  # its last digit is rounded
count = log2(comb(25, 17)) + 44
near("all sets of 17 among 25, at 2^44 attempts for each party", count, 64.0, 1)
up(f"growth over the count 2^{before} of row 68", count - before, 16.9, 1)
up("Q 2^-190", count - 190, -125.9, 1)
up("Q 2^-221", count - 221, -156.9, 1)
x = ripple * comb(25, 17) / 9  # the nine parties of mQ_p give way to the sets
check(f"the ripple of row 68 at that count, from {ripple:.4f} nat or more", f"{x:.0f} nats", "over 500", x > 500)
P = 240 * 8380417 * 2**13 + 1  # specs/glaze.md
degree = lambda n: (P / 2**(n + 1) - n) / (2**n - 1)  # Lemma JT9 at M + 1 = 2^n - 1; the signs n are those of Table 2 in glaze-sized.md
near("largest degree on row 68, 11 signs", log2(degree(11)), 20.9, 1)
near("largest degree on row 58, 14 signs", log2(degree(14)), 14.9, 1)
check("largest degree on row 49, 19 signs", f"{degree(19):.2f}", "about 30", round(degree(19)) == 30)
sys.exit(1 if bad else 0)
