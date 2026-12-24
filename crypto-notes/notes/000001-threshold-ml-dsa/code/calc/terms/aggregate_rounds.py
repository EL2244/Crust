#!/usr/bin/env python3
"""python3 code/calc/terms/aggregate_rounds.py

Figures for proofs/aggregate-stores.md (damage to stores, stores with a key, the hedged salt),
ideas/chain/announced-lists.md (timers when cheaters fill the queues), ideas/ground/assumptions.md
(the finer step to the published problem) and security/attacks.md (counts of quantum calls, 428 cover rows).
Chances and counts are base-2 logarithms. Each line ends with the figure as the page prints it."""
import re
import sys
from fractions import Fraction as F
from math import ceil, comb, log2, sin
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
bad = 0


def read(name, pattern):
    """The first match of the pattern in a stored output of calc/."""
    return re.search(pattern, (CALC / name).read_text(), re.S).group(1).replace(",", "")


def check(label, value, printed, ok):
    global bad
    bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {label}: {value}; the page has {printed}")


def near(label, x, printed, digits=1):
    check(label, f"{x:.2f}", printed, round(x, digits) == printed)


def under(label, x, printed):
    check(label, f"{x:.2f}", f"under {printed}", x < printed)


def add(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


print("proofs/aggregate-stores.md, section 2, Lemma 1 (heads of 64 bytes, four sources of a byte)")
near("Q at which Q^3 4^64 2^-512 reaches 1", (512 - log2(4**64)) / 3, 128, 0)
check("torn heads, one run from one source and one from another", 65 * 4 * 4, 1040, 65 * 4 * 4 == 1040)
near("Q at which 1040 Q^3 2^-512 reaches 1", (512 - log2(1040)) / 3, 167.3)

print("proofs/aggregate-stores.md, section 2, with a key (32 bytes, none 0x00 or 0xFF)")
key = -32 * log2(254)
under("a guess of one key, 254^-32", key, -255)
under("a damaged key passes its damaged digest, 3^32 3^64 2^-512", 96 * log2(3) - 512, -359)
byte = F(2, 256) + F(254, 256) * F(1, 254)  # a byte known to be 0x00 or 0xFF, or a guess among the other 254 values
check("a byte of others meets a byte of a chain", byte, "3/256", byte == F(3, 256))
head = 64 * log2(byte)
under("a head of others meets a given value", head, -410.5)
under("the factor on Q_s^2 in beta, with collisions at 2^-513", add(head, -513), -410)
alpha = 28 + key
under("2^28 stores, n alpha at n = 2^227", 227 + alpha, 0)
under("2^28 stores, 4 d' Q_q alpha at d' Q_q = 2^225", 2 + 225 + alpha, 0)
print(f"     control, one bit more of either count gives {228 + alpha:.2f}, and both terms together give {2 + 227 + alpha:.2f}")
bad += not 228 + alpha > 0

print("proofs/aggregate-stores.md, section 5, between (a) and (b) (104 fresh bytes, salts of 56 bytes)")
check("min-entropy of uniform bytes, bits of a salt", f"{8 * 104}, {8 * 56}", "832, 448", (8 * 104, 8 * 56) == (832, 448))
near("Q at which (2 sqrt e)^2 reaches 1, e = Q 2^54 2^-256 (2^54 lists: aggregate-costs.md)", 256 - 54 - log2((1 + 1) ** 2), 200, 0)

print("ideas/chain/announced-lists.md, timers of Theorem 12 of relay-progress.md at N = 25, Phi = 0.1 s, mu = kappa + 1")
N, f, LAT, HOLD, JUDGE, PHI, KEEP = 25, 8, F(50, 1000), F(100, 1000), F(5, 1000), F(1, 10), 2  # as in chain/relay_progress.py
psi = (N + 2 * f + 3 + 1) * PHI


def timers(queue, timeout):
    turn = LAT + (N + f) * timeout + HOLD + 2 * LAT + queue + JUDGE  # B of (D2), section 1 of relay-progress.md
    return 3 * turn + 2 * psi + (N + 1) * PHI, 4 * turn + 2 * psi + (N + 2) * PHI


def both(label, pair, printed):
    check(label, " and ".join(f"{float(t):.2f}" for t in pair) + " s", "above {} and {} s".format(*printed), tuple(ceil(t) for t in pair) == printed)


empty = timers(0, F(200, 1000))
stored = [float(read("chain/relay_progress.out", rf"Phi = 0.10 s, mu = 45: .*?theta_{x} > ([\d.]+)")) for x in "la"]
check("control, empty queues against chain/relay_progress.out", " and ".join(f"{t:.2f}" for t in stored), "the same", all(abs(a - b) <= 0.01 for a, b in zip(empty, stored)))
both("empty queues, timeout 0.2 s", empty, (33, 40))
queue = F(int(read("chain/relay_draws.out", r"half of 1 Gbit/s.*?k = 3 ([\d,]+) ms")) + 2, 1000)  # with a tick 2 ms late (relay-draws.md)
timeout = F(26, 100)
ask = max(HOLD, LAT) + LAT + queue
check(f"premise T of relay-delivery.md at Q = {float(queue)} s", f"a = {float(ask)} s, 2 timeouts + f e = {float(2 * timeout + f * JUDGE)} s",
      "a timeout of 0.26 s, keep 2 s", ask < timeout and 2 * timeout + f * JUDGE <= KEEP)
both("filled queues at half of 1 Gbit/s, timeout 0.26 s", timers(queue, timeout), (39, 48))

print("ideas/ground/assumptions.md, the finer step of proofs/ladder-lemmas.md")
challenges = log2(comb(256, 49)) + 49  # ML-DSA-65: 49 signs among 256 places, c~ of 384 bits (FIPS 204, Table 1)
near("challenges", challenges, 225.35, 2)
near("the factor sqrt(N/2)/2^384 on each call", (challenges - 1) / 2 - 384, -271.8)

print("security/attacks.md, counts of quantum calls by lower-bounds/rounds-quantum.md")
one = log2(2.5) + challenges / 3
attempts = float(read("bounds/reductions.out", r"attempts for one stock signature: ([\d.]+)"))
near("Corollary 21 on one known commitment, 2.5 B^(1/3)", one, 76.4)
near(f"the same over p = 1/{attempts}", one + log2(attempts), 78.8)
P = int(read("moulin/params.out", r"P = (\d+), 44 bits"))
root = 1.5 * log2(P)
two = min(x / sin(x) ** 2 for x in (i / 10**4 for i in range(1, 15708)))  # two calls a step
single = float(read("bounds/rounds-quantum-onecall.out", r"limit ([\d.]+)"))  # one call a step
near("coins of Graupel's key generation, the chance P^-3 of each hash", -2 * root, -131.7)
near(f"the search at two calls a step, {two:.2f} P^(3/2)", root + log2(two), 66, 0)
near(f"the search at one call a step, {single} P^(3/2)", root + log2(single), 66, 0)

print("security/attacks.md, unaided Moulin with 428 cover rows")
draw = log2(comb(428, 2) * (P - 1)) - 3 * log2(P)
near("two zero rows in a rejected attempt, C(428, 2)(P - 1)/P^3", draw, -71.3)
near("over 2^60 attempts (ideas/test-hidden/moulin-unaided.md)", draw + 60, -11.3)

print("all figures are met" if not bad else "a check failed")
sys.exit(1 if bad else 0)
