"""Freshet: terms that the proofs work out at given counts (proofs/freshet.md, freshet-adaptive.md, freshet-lasting.md,
freshet-quantum.md), and that lean/TIES.md, lean/GUIDE.md and the listings give for Lean's bounds.

Run: python3 code/calc/terms/freshet.py

Each line gives log2 of a figure, the figure that the page prints and how the page rounds it. The formulas are those of the
pages named in the labels. The price of the search among challenges is read from security/freshet-lifts.out, the estimates for the lattice problems from variants/freshet.out, and the levels
of tags in calc/chain/quorum-lock.out test the formula for tags. The script stops with exit code 1 if a printed figure is not met.
"""
import re
import sys
from math import ceil, comb, exp, floor, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
K = log2(1.004)  # freshet.md, section 8: the factors of the rows are at most 1.004
FIELD = 9 * log2(8380417)  # the field of the locks has q^9 elements
SPAN = {25: 1024, 100: 256, 128: 256}  # views per key, freshet.md, Table 1
VIEWS = 30  # log2 of the views, with one attempt at each session
bad = []


def show(label, value, printed, how="near"):
    """Compares a value with the printed figure at its number of digits: rounded to the nearest, up or down."""
    scale = 10 ** len(printed.partition(".")[2])
    got = {"near": round, "up": ceil, "down": floor}[how](value * scale)
    met = got == round(float(printed) * scale)
    bad.extend([] if met else [label])
    print(f"  {label}: {value:.3f}, printed {printed} ({how}): {'ok' if met else 'MISSED'}")


def holds(label, true):
    bad.extend([] if true else [label])
    print(f"  {label}: {'ok' if true else 'MISSED'}")


def lsum(*xs):
    """log2 of a sum of powers of two."""
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


def faults(n):
    return (n - 1) // 3


def keys(n):
    """log2 U."""
    return VIEWS - log2(SPAN[n])


def history(n):
    """log2 kappa, freshet-adaptive.md, Theorem 1."""
    f = faults(n)
    return log2(min(comb(n, f), (f + 1) * comb(f + 3, 3)))


def tags(n, failure, bits=80):
    """log2 of the calls at one pair of parties at which the first term of the lock's Lemma 3 reaches 2^-failure."""
    f = faults(n)
    fit = n - f - (f // 2 + 1) + 1
    ways = 3 * f * comb(n, f + 1) * comb(n - f - 1, fit - f - 1)
    calls = bits + (bits * (fit - f - 1) - log2(ways) - failure) / (f + 1)
    assert calls >= bits + log2(fit), "the lemma needs this many calls"
    return calls


print("freshet.md, after Theorem 1: the step to one oracle (ladder-lemmas.md, Lemma 10) under K(L + 1)U")
factor = K + log2(SPAN[25] + 1) + keys(25)
show("term at 2^128 calls", factor + lsum(2 * 128 - 384, 128 - 400), "-98")
show("calls at which it reaches 1", (384 - factor) / 2, "177")

print("freshet.md, after Theorem 2: calls on the tags of a pair at which the lock's Lemma 3 says nothing")
stored = dict(re.findall(r"(\d+): ([\d.]+)", re.search(r"tags of 80 bits:.*", (CALC.parent / "calc/chain/quorum-lock.out").read_text())[0]))
for n in (7, 100):
    show(f"the formula at failure 2^-40 against quorum-lock.out, N = {n}", tags(n, 40), stored[str(n)])
for n, printed in ((7, "103.4"), (25, "111.5"), (100, "115.7")):
    show(f"N = {n}", tags(n, 0), printed)
holds("N = 7 is the least from 4 to 128", min(range(4, 129), key=lambda n: tags(n, 0)) == 7)

print("freshet.md, links on the code: N = 25, gamma = 2^-245, 2^127 guesses, eps_key = 3 * 2^-129")
parties, gamma, guesses, key = log2(25), -245, 127, log2(3) - 129


def in_gamma(joins, deals):
    return lsum(2 * joins + gamma, deals + parties + guesses + lsum(gamma, -256))


deals = 20 + parties
show("eps_key", key, "-127.4")
show("n_d in an honest run of 2^20 sessions", deals, "24.6")
show("n_j there", deals + 1, "25.6")
show("factor on ML-KEM and its failure there", deals + 1 + parties, "30.3")
show("factor on eps_key there", deals + 2 + parties, "31.3")
show("terms in gamma there", in_gamma(deals + 1, deals), "-88.7", "up")
show("term in eps_key there", deals + 2 + parties + key, "-96.1")
low, high = 0.0, 64.0
for _ in range(60):
    mid = (low + high) / 2
    low, high = (mid, high) if in_gamma(mid + 1, mid) < -78 else (low, mid)
show("n_d at which the terms in gamma pass 2^-78, with n_j = 2 n_d", high, "35.4")
show("n_j at which the term in eps_key passes 2^-78", -78 - (1 + parties + key), "43.8")
show("terms in gamma at n_j = n_d = 2^64", in_gamma(64, 64), "-49.4")
show("factor on eps_key at n_j = 2^64", 64 + 1 + parties, "69.6")
show("term in eps_key at n_j = 2^64", 64 + 1 + parties + key, "-57.8")
show("factor on ML-KEM and its failure", 64 + parties, "68.6")

mlwe, stmsis = map(float, re.search(r"\(([\d.]+) and ([\d.]+) for one key\)", (CALC / "variants/freshet.out").read_text()).groups())
print(f"freshet.md and lean/TIES.md, lattice terms of Lean's bounds at L = 1024, from {mlwe} and {stmsis} bits (variants/freshet.out), linear in the calls of a solver")


def first(calls):
    """log2 of the lattice terms for one key, in the form that pays MLWE L + 1 times."""
    return log2(1.005 * 1025) + calls + lsum(-mlwe, -stmsis)


def second(calls):
    """The same in the form that pays MLWE once."""
    return calls + lsum(K - mlwe, log2(1.005 * 1025) - stmsis)


holds("the first form passes 1 at 2^44 keys and 2^128 calls of a solver (2^127 on the code, where a call is counted twice)", 44 + first(128) > 0)
show("the second form there", 44 + second(128), "-4.2")
show("calls on the code at which the first form passes 1 if each names a session of 16 keys", -(4 + first(1)) / 2, "83.0")
show("the same for the second form", -(4 + second(1)) / 2, "85.6")
show("opened keys from which the second form passes 1 at 2^128 calls of a solver", -second(128), "48.2")
show("bits left on MLWE at 2^64 keys", mlwe - 64, "117.0")
show("bits left on SelfTargetMSIS at 2^64 keys", stmsis - 64 - log2(1025), "112.3")
holds("400 views at N = 100 are admitted (4 N to 16 L) and do not fill keys of 256", 4 * 100 <= 400 <= 16 * SPAN[100] and 400 % SPAN[100] != 0)

print("freshet-adaptive.md, after Theorem 1: the budget, kappa U 2^-168")
for n, printed in ((25, "-137"), (100, "-128"), (128, "-126")):
    show(f"N = {n}", history(n) + keys(n) - 168, printed, "up")
show("without kappa, N = 128", keys(128) - 168, "-146")

print("freshet-lasting.md, after Theorem 1: Q = 2^60 attempts, up to 2^180 calls")
holds("F = 1.0022 exp(Q 2^-87.4) < 1.003", 1.0022 * exp(2.0 ** (60 - 87.4)) < 1.003)
small = lsum(-254 + log2(2.55), 2 * 180 - 513, 60 + 180 - 5360)  # moulin-signing.md, Theorem A, Pi_3
show("term of F for advantages that sum to 2^-128", log2(1.003) + 511 / 512 * lsum(log2(2.55) - 128, small), "-126.3", "up")
batch = {f: lsum(-130, log2(768 * (f + 1)) - 134) for f in (8, 63)}
show("eps_link for one batch, f = 8", batch[8], "-121.2")
show("eps_link for one batch, f = 63", batch[63], "-118.4")
show("2^60 attempts in batches of 32, f = 8", batch[8] + 60 - 5, "-66.2")
show("2^60 attempts in batches of 32, f = 63", batch[63] + 60 - 5, "-63.4")
show("2^30 views at five attempts, f = 8", batch[8] + VIEWS + log2(5) - 5, "-93.9")

price = int(re.search(r"search among challenges, D Q 2\^-(\d+)", (CALC / "security/freshet-lifts.out").read_text())[1])
print(f"freshet-quantum.md, after Table 1: the search among challenges at D Q 2^-{price} (freshet-lifts.out), N = 25")
lifted = log2(SPAN[25] + 1) + keys(25)
show("queries at which the bound ends at depth 2^64", price - lifted - 64, "131")
show("the same for history", price - lifted - 64 - history(25), "120", "down")
lock = {d: lsum(1 + (d + 128 - FIELD) / 2, (128 - FIELD) / 2) for d in (40, 64)}  # log2 x_lock at Q = 2^128
z = K + lifted + 64 + 128 - price
show("Theorem 1 at depth 2^64 and Q = 2^128, from Z and x_lock", 2 * lsum(z / 2, lock[64]), "-3")
holds(f"Theorem 2 for history: kappa Z = 2^{history(25) + z:.1f} passes 1", history(25) + z > 0)
for d in (40, 64):
    show(f"bits of the search on 2^10 identity keys under x_lock^2, depth 2^{d}", 2 * lock[d] - (10 + d + 128 - price), "10")

print("freshet-quantum.md, section 4: bytes of the polynomials of 2^30 views, 4T(f + 1) elements of 207 bits each")
for n, printed in ((25, "44"), (128, "48.5")):
    f = faults(n)
    show(f"N = {n}, {4 * (n - f) * (f + 1)} elements", VIEWS + log2(4 * (n - f) * (f + 1) * ceil(FIELD) / 8), printed)

print("all printed figures are met" if not bad else "the printed figures are MISSED")
sys.exit(1 if bad else 0)
