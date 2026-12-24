"""Bytes, rounds and margins of the signers on cores that leave the hash alone (ideas/test-opened/nunatak-plain-cores.md).

Run:  python3 nunatak_plain_costs.py

Each entry is kB sent by the busiest party / kB received for a later signature, core-seconds and rounds after the message, in batches
of 32 attempts. The search runs over digits, matrices and masks. With short masks the top of the next attempt opens one round ahead.
"""
import sys

from _cores import Engine
from _plain_cores import band, best, best_band, element, gap, groups, price, wide

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


show = lambda x: "%.0f/%.0f, %.2g s, %.1f rounds" % x[:4]
print("1. Controls")
e = Engine(25, 12, 13)
x = price(e, 20, 16, 14, groups(e, 14)[1], e.matrices()[0], 63, 2, 9, 4, 3)
check("at the constants of the toy: %.2f attempts, %.2f cores and %.2f nonces, within 6%% of its 7.6, 4.95 and 1.62 over 270 releases" % x[4:7], all(abs(u / v - 1) < 0.06 for u, v in zip(x[4:7], (7.6, 4.95, 1.62))))
y = price(e, 20, 16, 14, groups(e, 14)[1], e.matrices()[0], 126, 1, 36, 1, 3)
check("control: with whole pieces at each signer in place of the joint parts an attempt count of %.1f misses the toy's by more than 6%%" % y[4], y[4] / 7.6 > 1.06)
check("masks of 288 and 18, and of 126 and 36 values lie %.1f and %.1f bits above the key (printed 65.6 or more)" % (gap(288, 18), gap(126, 36)), min(gap(288, 18), gap(126, 36)) >= 65.6 > gap(576, 9))
e = Engine(17, 8, 17)
x = band(e, 19, 17, 15, groups(e, 15)[0], 10, 11)
check("at the constants of the toy a band has at most %.0f places in the mean (104 found), and %.2f attempts sign once (5.4 found)" % (x[5], x[4]), 104 < x[5] < 115 and abs(x[4] / 5.4 - 1) < 0.1)

SEEDS = [(f"{f + 1} of {2 * f + 1}, all seeds", Engine(2 * f + 1, f, f + 1), None) for f in (2, 3, 4, 6, 8, 10, 12)]
KEYS = [(f"13 of 25, keys of {g}", Engine(25, 12, 13, g), None) for g in (7, 5, 3, 2)] + [(f"9 of 17, keys of {g}", Engine(17, 8, 9, g), None) for g in (5, 2)]
SPARE = [(f"8 corrupt of 25, packed, {'keys of %d' % g if g else 'all seeds'}, {'nine in turns among 17' if a else 'nine sign'}", Engine(25, 8, 9, g, 5), a) for a in (17, None) for g in (None, 5, 3, 2)]
SPARE += [("8 corrupt, 17 prepare, all seeds, nine in turns", Engine(17, 8, 9), 17), ("3 corrupt of 10, all seeds, four in turns among 7", Engine(10, 3, 4), 7)]
print("\n2. Short masks at a gap of 65.6 bits or more above the key: one stage | three stages | first signature; attempts, cores, nonces; b, b', b2, kept products, outputs, W, J, W', J'")
for name, e, a in SEEDS + KEYS + SPARE:
    one, three = best(e, 1, 65.6, among=a), best(e, 3, 65.6, among=a)
    first = min(best(e, 3, 65.6, among=a, first=K)[0] for K in (4, 8))
    print("  ", name, "|", show(one), "|", show(three), "| %.0f; %.1f, %.1f, %.2f;" % (first, *three[4:7]), three[8], flush=True)
print("3. Three stages at a gap of 50 bits or more above the key, and with masks of nine values:", [(n, round(best(e, 3, 50, among=a)[0]), round(best(e, 3, 0, among=a)[0])) for n, e, a in (SEEDS[4], SEEDS[6], KEYS[1], SPARE[0], SPARE[1])])
print("\n4. Wide masks on a band, 2f + 1 sign: one at a time | four at once | four at once with the band compared in secret; attempts, mean band, cap; b, b', b2, kept products, b_m, b'_m")
BAND = [("3 of 3 or more, 1 corrupt", Engine(3, 1, 3)), ("5, 2 corrupt", Engine(5, 2, 5)), ("7 of 10, 3 corrupt, 10 prepare", Engine(10, 3, 7)), ("17 prepare, 8 corrupt, seeds", Engine(17, 8, 17))]
BAND += [(f"17 of 25, packed, {'keys of %d' % g if g else 'all seeds'}", Engine(25, 8, 17, g, 5)) for g in (None, 5, 3, 2)] + [("25 sign, 12 corrupt, all seeds", Engine(25, 12, 25)), ("25 sign, keys of 5", Engine(25, 12, 25, 5))]
for name, e in BAND:
    x = best_band(e)
    print("  ", name, "|", show(x), "|", show(best_band(e, at_once=4)), "|", show(best_band(e, at_once=4, secret=True)), "; %.2f, %.0f, %d;" % x[4:7], x[8], flush=True)
print("5. Wide masks from squares in place of open digits, kB more an attempt at 17 of 25 (17 on seeds; packed on seeds; packed, keys of 5):", end=" ")
for e in (Engine(17, 8, 17), Engine(25, 8, 17, None, 5), Engine(25, 8, 17, 5, 5)):
    print(round((15 * 1280 + 13 * 1536) * element(e)[0][0] / 8000 - e.total([(wide(e, 5, 10), 1, 1280), (wide(e, 6, 11), 1, 1536)])[0]), end=" ")
e = Engine(25, 12, 13)
x = band(e, 20, 18, 15, groups(e, 15)[0], 11, 12)
print("\n6. A band with 13 signers beside 12 corrupt needs a MAC on each place of the masks: about %.0f kB with nine keys modulo q, on all seeds" % (x[0] + x[4] * 9 * 23 * 2816 / 8000))
sys.exit(1 if bad else 0)
