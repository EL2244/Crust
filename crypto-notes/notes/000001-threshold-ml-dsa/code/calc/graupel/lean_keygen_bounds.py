#!/usr/bin/env python3
"""The classical bounds that Lean states for Graupel with no dealer, evaluated at the settings of lean/GUIDE-graupel.md.

Run: python3 code/calc/graupel/lean_keygen_bounds.py
The functions are those of lean/Moulin/Engine/Simulator (soundnessError, factor, the tails of hide), lean/Graupel/Statement/Claim
(calls, rejection, bound), Keygen/Whole/Statement/Claim (checks, price), Keygen/Links/Statement/Claim (guesses) and
Keygen/Links/Statement/Made (total, summed). Part 2 counts the terms on ML-KEM in Keygen/Joins/Statement/Resharing and Moving.
"""
from mpmath import mp, mpf, exp, log

mp.prec = 400
two, P = mpf(2), mpf(16476570255361)
p = lambda e: two ** mpf(e)
bits = lambda x: "2^%.2f" % float(log(x, 2))

calls = lambda q, m: 2 * q + p(21) * m + p(66)
bound = lambda n, eps, outer=0: outer + eps + (mpf("1.048") * (n / p(255) + p("-136.6"))) ** (mpf(4095) / 4096)
checks = lambda n: 2 / P**3 + p("-136.26") + p("-133.88") + p("-138.9") + 3 * n / P**12
price = lambda x: exp(p("-13.4")) * (exp(640 * p("-11.87")) * (x + p("-133.3"))) ** (mpf(639) / 640)
guesses = lambda q, m: 128 * m / p(256) + 3 * (q + 256 * m) ** 2 / p(512)


def all_rounds(runs, sessions=1, q=p(100), m=p(64), eps=p(-131), outer=0, outside=0):
    """outer is a term inside the price of each session, and outside is a term that is paid once."""
    qh = q + 8963 * m
    one = checks(qh + m) + price(bound(calls(qh + 3 * m, m + 1), eps, outer)) + guesses(q + 128 * m, m)
    engine = p(-93000) + runs * p("-130.7") + exp(runs * p("-75.77")) * (runs * p(-135) + sessions * one)
    return engine + 256 * m / p(256) + 6 * (q + 520 * m) ** 2 / p(512) + 768 * m / p(256) + outside


print("Part 1. All rounds on real messages: advantages 0, error 2^-131, 2^100 calls, 2^64 messages, no restart")
for h in (1, 25, 128):
    print("  one session of %d honest: %s" % (h, bits(all_rounds(h))))
print("  2^10 sessions of 128 honest: %s" % bits(all_rounds(128 * 2**10, 2**10)))
print("  one session of 1 honest at 2^128 calls: %s" % bits(all_rounds(1, q=p(128))))
assert p("-128.9") < all_rounds(1) < p("-128.8") and p("-123.7") < all_rounds(128) < p("-123.6")

print("Part 2. Resharing: IND-CCA at 2^-128, 2^32 capsules for each honest place of the line, 2^38 slots in key generation")
CCA, SLOTS = p(-128), p(38)
for name, places, sessions in (("256 places", 256, 1), ("256 places, 2^10 sessions", 256, 2**10), ("2^22 committees of 128", 2**29, 1)):
    moves = places * p(32)
    second = all_rounds(128 * sessions, sessions, outer=moves * CCA)
    one = all_rounds(128 * sessions, sessions, outer=(2 * moves + SLOTS) * CCA, outside=SLOTS * CCA)
    print("  %s: second keys, capsules of moves alone %s; one key, all capsules %s; factor on the spread at 2^64 messages %s" % (name, bits(second), bits(one), bits(2 * moves * (p(40) + p(64)))))
print("  control, one key with the capsules of moves counted once, 256 places: %s, under the figure above as it must be"
      % bits(all_rounds(128, outer=(p(40) + SLOTS) * CCA, outside=SLOTS * CCA)))
for name, sessions in (("256 places", 1), ("256 places, 2^10 sessions", 2**10)):
    print("  IND-CCA at 2^-126, %s: second keys, capsules of moves alone %s" % (name, bits(all_rounds(128 * sessions, sessions, outer=256 * p(32) * p(-126)))))
