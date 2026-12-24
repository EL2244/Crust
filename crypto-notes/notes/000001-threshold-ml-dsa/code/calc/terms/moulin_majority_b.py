"""Figures in the proofs on majority Moulin: findings, hosts, lopsided key, progress and sketches.

Run, from code/calc/terms: python3 moulin_majority_b.py
Each line names a page of proofs/ and a figure, prints its value beside the figure on the page, and says pass or FAIL.
Inputs come from stored outputs of ../moulin, or from the formulas and counts of the pages named beside them. Logarithms are to base 2.
"""
import re
import sys
from functools import lru_cache
from math import comb, log2, sqrt
from pathlib import Path

stored = lambda name: (Path(__file__).resolve().parent.parent / "moulin" / name).read_text()
find = lambda pattern, name: [float(x.replace(",", "")) for x in re.search(pattern, stored(name), re.S).groups()]
q = 8380417
P = 240 * q * 2**13 + 1  # ../moulin/_majority_model.py
good = True


def show(label, value, page, holds, unit):
    global good
    good &= holds
    print(f"{'pass' if holds else 'FAIL'} {label}: {unit}{value}; page: {page}")


def rounds(label, value, page, unit=""):
    """The value rounds to the figure on the page, at the digits of the page."""
    digits = len(page.partition(".")[2])
    show(label, f"{value:.{digits + 2}f}", unit + page, f"{value + 0:.{digits}f}" == page, unit)


def under(label, value, page, unit=""):
    """The value lies under the figure on the page."""
    show(label, f"{value:.{len(page.partition('.')[2]) + 2}f}", "under " + unit + page, value < float(page), unit)


D = 2.0**32
collide = lambda Q, n, mass: min((2 * sqrt(2 * D * Q) + n)**2, 4 * (2 * sqrt(2 * D * Q) + sqrt(n))**2) * (Q + n) * mass  # quantum-lift.md, section 4

print("moulin-majority-findings.md, Proposition 3: Collide on 48 bytes at the counts of Table 1 of resets-moulin-majority.md (Q = Q', D = 2^32, n_h = 2^116)")
col48 = lambda L: log2(collide(2.0**L, 2.0**L + 2.0**116, 2.0**-384))
rounds("2^128 queries", col48(128), "-90", "2^")
rounds("2^160 queries", col48(160), "-26", "2^")
rounds("queries at which the bound passes 1", next(L / 100 for L in range(12800, 18001) if col48(L / 100) >= 0), "173", "2^")
show("2^180 queries", f"{col48(180):.2f}", "void", col48(180) > 0, "2^")
rounds("2^180 classical queries alone", log2((2.0**180 + 2.0**116)**2 / 2 * 2.0**-384), "-25", "2^")

print("moulin-majority-hosts.md, section 2: terms at Q = Q' = n_h = n_x = 2^128, D = 2^32, Q_m = 2^76 and 2^30 keys or places")
Q, bar, keys = 2.0**128, 3 * 2.0**128, 2.0**30
under("4 Coll", log2(4 * collide(Q, bar, 2.0**-512)), "-214", "2^")
under("Psi(0)", 2 * log2(2 * sqrt(D * Q * 2.0**-432) + sqrt(2.0**(76 - 256) + bar * 2.0**-432)), "-179", "2^")
rounds("places with one key", log2(keys**2 * 2.0**-256), "-196", "2^")
rounds("repeated coins, 2^64 signatures (Lemma E of resets-short-keys.md)", 2 * 64 - 257, "-129", "2^")
rounds("repeated coins, 2^76 signatures", 2 * 76 - 257, "-105", "2^")
classical = bar * 2.0**-254 + bar**2 * 2.0**-513
quantum = 2 * (2 * sqrt(D * Q) + sqrt(bar))**2 * 2.0**-256
under("calls, classical (Lemma E)", log2(classical), "-124", "2^")
rounds("calls, quantum (Lemma E' of resets-lift-short-keys.md)", log2(quantum), "-93", "2^")
rounds("calls, classical, all keys", log2(keys * classical), "-94", "2^")
rounds("calls, quantum, all keys", log2(keys * quantum), "-63", "2^")
rounds("bits for the keys of 25 machines, operators and applications and one caller", log2(3 * 25 + 1), "6.2")

print("moulin-majority-hosts.md, frames for a later signature: batches of 32, one attempt a phase, signatures of 3,309 bytes (FIPS 204, Table 2)")
(p,) = find(r"standard key, p = (\S+):", "majority-costs.out")
later, online = find(r"\n17 of 25: batch.*?standard: later (\S+) kB, of which online (\S+) kB", "majority-costs.out")
(packed,) = find(r"\n86 of 128: kappa.*?later (\S+) kB", "majority-costs.out")
after = 5 / p + 1  # rounds 1 to 5 of each attempt and one round 6
frames = lambda batch: after + (batch + 1) / (32 * p)  # rounds of the batch and the answer to the greeting
rounds("frames after the message", after, "9.6")
rounds("frames in all, batch of 19 rounds (specs/moulin-majority.md, section 13)", frames(19), "10.7")
rounds("their signatures, kB", frames(19) * 3.309, "35")
rounds(f"share of {later:,.0f} kB at 17 of 25, percent", 100 * frames(19) * 3.309 / later, "2.7")
rounds(f"share of {packed:,.0f} kB packed at 86 of 128, batch of 20 rounds ({frames(20):.2f} frames)", frames(20) * 3.309 / packed, "0.2")
rounds("signatures after the message, kB", after * 3.309, "32")
rounds("bodies after the message at 17 of 25, kB", online, "16.6")
rounds("frames of the coordinator after the message, 17 signers", 17 * 6 / p, "176")

print("moulin-majority-hosts.md, after Lemma 8: a shorter comparison, 2^30 places and 2^128 keys")
rounds("32 bytes", log2(keys * Q) - 8 * 32, "-98", "2^")
rounds("20 bytes", log2(keys * Q) - 8 * 20, "-2", "2^")

print("moulin-majority-lopsided.md, many keys")
(added,) = find(r"Y\^\(511/512\) \+ 2\^(\S+) at", "majority-lopsided.out")
rounds("added term, 2^23 keys", added + 23, "-111.9", "2^")
rounds("added term, 2^64 keys", added + 64, "-70.9", "2^")
rounds("Tie at 2^64 keys, fixed corrupt set (moulin-majority.md, section 3)", 64 - 146, "-82", "2^")
rounds("Tie at 2^64 keys, adaptive, f = 63 (Theorem 1 of adaptive-moulin-majority.md)", log2(63 + 1) + 64 - 146, "-76", "2^")

print("moulin-majority-progress.md, Corollary 2 at 2^23 key generations, 2^64 runs and resharings, 2^60 attempts, N <= 128")
miss, void = find(r"an attempt misses with chance (\S+),.*?void (\S+)", "majority-progress.out")
ends, second = 2**-22.88, 2**(23 - 40.8)
sets = sum(comb(128, j) for j in range(64))  # n(N, f) at N = 128, f = 63
cons = 2.0**64 * sets * 2.0**-329 + 2.0**23 * 64 * 2.0**-146  # Theorems 1 and 4 of adaptive-moulin-majority.md
plain = cons + 2.0**64 * (sets * 2.0**-345)**2
helped = cons + 2.0**64 * (sets * 2.0**-338 + 2.0**-349) + 2.0**23 * (64 * 2.0**-338 + 2.0**-349) + 2.0**60 * (129 / q**8 + 1 / P**4)
rounds("second term", log2(second), "-17.8", "2^")
under("third term, plain and packed", log2(plain), "-110", "2^")
under("third term, helped, with the term of four rounds", log2(helped), "-110", "2^")
under("5 batches of 32, all terms", log2(0.71**40 + 5 * ends + second + helped), "-17.3", "2^")
under("40 batches of 4, all terms", log2(0.71**40 + 40 * ends + second + helped), "-16.5", "2^")

print("moulin-majority-progress.md, limits")
under("one attempt a batch, which misses or finds 4 attempts void", miss + void**4, "0.918")
under("five such batches", 0.918**5 + 5 * ends, "0.66")
s, blocks = 2.0**165, 2.0**64
step = lambda W: sqrt(s * W) + s * W / 2  # Reprogram lists, quantum-lift.md
points = 2.0**((165 + 64 + 6 - 6100) / 2 + 1)  # 64 points a block at mass 2^-6100
repeats = (64 * blocks)**2 * 2.0**-384
worst = max((step(n * 2.0**-255) + points + step(blocks * 64 * 2.0**-384) + repeats) / n for n in (2.0**k for k in range(65)))
under("quantum steps over Q_pass, at 2^165 calls and 2^64 blocks, Q_pass from 1 to 2^64", log2(worst), "-44.9", "2^")
under("with the share 2^-40.9 of Theorem 1", log2(2**-40.9 + 2**-44.9), "-40.8", "2^")

print("moulin-majority-sketches.md, search for a least cover")
x = 1.5
for _ in range(60):
    x -= (x**3 - x**2 - 1) / (3 * x**2 - 2 * x)
rounds("root of x^3 = x^2 + 1", x, "1.4656")
rounds("leaves at e = 42, millions", x**42 / 1e6, "9.4")
rounds("leaves at 65 of 128, e = 63", 63 * log2(x), "34.7", "2^")
under("factor of a search that raises j from 0", x / (x - 1), "3.2")
sizes = [(t, n) for n in range(2, 129) for t in range(2, n + 1)]
rounds("largest min(e, f), majority", max(min(n - t, (t - 1) // 2) for t, n in sizes if t >= 3), "42")
rounds("largest min(e, f), helped", max(min(n - max(t, 2 * f + 1), f) for t, n in sizes for f in range(1, min(t - 1, (n - 1) // 2) + 1)), "42")
nodes = lru_cache(None)(lambda b: 1 if b <= 0 else 1 + nodes(b - 1) + nodes(b - 3))
# leave() in plan.rs searches once at each budget under e, and widest() at each second budget from e down. A queued party that is out already
# repeats a budget, but a such parties lower all budgets by a, so the sum stands.
call = lambda e: sum(nodes(b) for b in range(e)) + sum(nodes(b) for b in range(e, -1, -2))
under("nodes of one call of Choose at e = 33", log2(call(33)), "22", "2^")
rounds("largest e with at most 2^22 nodes", max(e for e in range(64) if call(e) <= 2**22), "33")
show("nodes of one search at e = 42 (86 of 128)", f"{log2(nodes(42)):.2f}", "above 2^22", nodes(42) > 2**22, "2^")

print("moulin-majority-sketches.md, seeds: X^2 = 8 D Q mass (moulin-majority.md, section 4, step 1) at Q = 2^128, D = 2^32")
square = lambda mass: log2(8 * D * Q) + mass
rounds("P^-8", -8 * log2(P), "-351.2", "2^")
rounds("X^2 at P^-8", square(-8 * log2(P)), "-188.2", "2^")
rounds("P^-6", -6 * log2(P), "-263", "2^")
rounds("q^-16", -16 * log2(q), "-368", "2^")
rounds("X^2 at P^-6", square(-6 * log2(P)), "-100.4", "2^")
rounds("X^2 at 2^-255", square(-255), "-92", "2^")
sys.exit(0 if good else 1)
