"""Costs of the sealed engine (proofs/resets-seeds.md) for Nunatak on cores and Serac.

Run:  python3 resets-seeds-costs-cores.py   (a second)

The signers are the guards. A short place on a small panel moves to a panel that holds them, a long one is sealed, and an input, a kept place or a
loose place is sealed or fresh. The rounds and senders are those of the programs of the builds, and rows with no build take the same shape.
Control: the shapes return the sealed rounds and tags that a count on each built program gave.
"""
import sys
from math import comb

TAG, LABEL = 32, (0.4 / comb(24, 12), 1.0 / comb(24, 12))      # core-seconds for one more label on one seed


def batch(kind, t, n, f, dealers, packed, fresh):
    """Bytes that a guard adds to what it sends, at most; bytes that it adds to what it receives; sealed rounds; labels.
    packed counts the rounds from 2 on with packed kept places only, and dealers holds the dealers with the guards among them."""
    d, own = dealers; slots = packed > 0
    seals, moved, tests, labels = [], 0, 0, 0
    if kind in ("nunatak", "attempts"):
        moved += 2 * 32 + (0 if slots else 32)                      # two coins, and Open
        seals += [d - (own == t)]; tests += own > 0                 # notes, with the quotients; a guard tests them only as a dealer
        if fresh and slots: labels += 0                             # the list shares the label of its round
        elif fresh: labels += 1
        else: seals += [d - (own == t)]; tests += own > 0
    if kind == "nunatak":
        seals += [n - 1] * 3 if slots else [f + 1 - 3 // t, f + 1, f + 1]      # the digits of g
        seals += [f]; tests += 1                                    # the cut sum
        if slots and fresh: labels += 1                             # tags on panels
        elif slots: seals += [n - 1]
    if kind == "attempts":
        seals += [] if slots and not fresh else [t - 1]; tests += 1      # the cut sum in round 2, which on slots rides on the seal of all
    if kind == "nonces":
        moved += 0 if slots else 32 + 544                           # Open in two rings
        seals += [n - 1] * 2 if slots else []                       # the places under lifted bits, and the star
    if kind == "kits":
        moved += 0 if slots else 32 + 1312
        seals += [n - 1] if slots else [f + 1]                      # the number under the mask
    if fresh: labels += packed
    else:
        for r in range(packed):                                     # a packed round is sealed by all, and its lists ride on this seal
            if kind in ("nunatak", "attempts") and r < 2: seals[r] = n - 1
            else: seals.append(n - 1)
    return moved + TAG * sum(seals), TAG * tests, len(seals), labels


BUILT = {("nunatak", 3, 5, 2, (2, 0), 0): (6, 14), ("nunatak", 2, 3, 1, (1, 0), 0): (6, 8), ("nunatak", 5, 9, 4, (9, 5), 0): (6, 35), ("nunatak", 9, 17, 8, (17, 9), 0): (6, 67), ("nunatak", 9, 25, 8, (14, 0), 25): (30, 704),
         ("attempts", 5, 9, 4, (9, 5), 0): (3, 20), ("attempts", 17, 25, 8, (20, 12), 23): (23, 552), ("nonces", 9, 13, 4, (0, 0), 62): (64, 768),
         ("kits", 5, 5, 2, (0, 0), 0): (1, 3), ("kits", 17, 25, 8, (0, 0), 90): (91, 2184)}
ok = True
for key, (rounds, tags) in BUILT.items():
    sent, _, got, _ = batch(*key, False)
    moved = {"nunatak": 96, "attempts": 96, "nonces": 576, "kits": 1344}[key[0]] if not key[5] else {"nunatak": 64, "attempts": 64}.get(key[0], 0)
    ok &= got == rounds and sent - moved == TAG * tags
print("control: the shapes meet the counts on the built programs:", ok)


def show(name, printed, n, f, parts, after):
    out = []
    for fresh in (False, True):
        both = [(batch(*p[:-1], fresh), p[-1]) for p in parts]
        sent, got, labels = (sum(b[i] / per for b, per in both) for i in (0, 1, 3))
        seeds = comb(n - 1, f)
        out.append("%s +%.2f kB (%.1f%%), +%.3f received" % ("fresh" if fresh else "sealed", (sent + after) / 1000, (sent + after) / printed / 10, got / 1000)
                   + (", labels %s a batch, %.3f to %.3f core-seconds" % ("/".join(str(b[3]) for b, _ in both), *(labels * seeds * x for x in LABEL)) if fresh else ""))
    print("   %s, %d kB | %s" % (name, printed, " | ".join(out)))


print("Nunatak on cores, three stages, batches of 32, 5.5 attempts a signature and one ahead: what a signer adds per signature")
for f, printed, d in ((2, 96, (2, 0)), (4, 132, (9, 5)), (6, 158, (13, 7)), (8, 184, (17, 9)), (12, 231, (25, 13))):
    show("%d of %d" % (f + 1, 2 * f + 1), printed, 2 * f + 1, f, [("nunatak", f + 1, 2 * f + 1, f, d, 0, 32 / 6.5)], 0)
for f, printed, d, packed in ((2, 62, 4, 24), (3, 62, 6, 25), (4, 63, 7, 25), (8, 64, 14, 25)):
    show("%d of %d on slots" % (f + 1, 3 * f + 1), printed, 3 * f + 1, f, [("nunatak", f + 1, 3 * f + 1, f, (d, 0), packed, 32 / 6.5)], 0)

print("Serac, two stages, batches of 128 attempts, 32 to 36 nonces and 256 kits; the second kind gates Top and each stage")
# T, N, f, printed kB, dealers, packed rounds, attempts, cores, nonces and kits a signature, nonces a batch
for t, n, f, printed, d, packed, a, c, y, k, size in (
        (3, 5, 2, 96, (2, 0), (0, 0, 0), 3.62, 2.78, 1.11, 1.99, 32), (5, 9, 4, 118, (9, 5), (0, 0, 0), 3.72, 2.85, 1.13, 2.03, 32),
        (9, 17, 8, 152, (17, 9), (0, 0, 0), 3.93, 2.99, 1.15, 2.11, 32), (13, 25, 12, 182, (25, 13), (0, 0, 0), 3.90, 2.98, 1.17, 2.12, 32),
        (5, 5, 2, 94, (2, 2), (0, 0, 0), 3.59, 2.76, 1.10, 1.98, 32), (17, 17, 8, 134, (17, 17), (0, 0, 0), 3.77, 2.87, 1.10, 2.02, 32),
        (25, 25, 12, 156, (25, 25), (0, 0, 0), 3.86, 2.93, 1.11, 2.05, 32), (9, 13, 4, 42, (9, 5), (22, 62, 90), 3.67, 2.81, 1.11, 2.01, 35),
        (17, 25, 8, 38, (20, 12), (23, 62, 90), 3.67, 2.81, 1.10, 2.00, 36), (9, 25, 8, 49, (20, 4), (23, 62, 90), 3.89, 2.97, 1.17, 2.11, 36)):
    parts = [("attempts", t, n, f, d, packed[0], 128 / (a + 1)), ("nonces", t, n, f, (0, 0), packed[1], size / y), ("kits", t, n, f, (0, 0), packed[2], 256 / k)]
    top, stage = (min(TAG * (t - 1), whole * f / t) if t > f + 1 else 0 for whole in (768, 2208))      # sealed, or whole from all signers
    after = top * (a + 1) + stage * 2 * c                              # one top more for the attempt ahead
    show("%d of %d, %d corrupt%s" % (t, n, f, " on slots" if packed[0] else ""), printed, n, f, parts, after)
    if after: print("      of which Top %.2f kB (%s) and stages %.2f kB; all sealed %.2f, all whole %.1f; Top as printed leaves %d bits unseen" % (
        top * (a + 1) / 1000, "sealed" if top == TAG * (t - 1) else "whole", stage * 2 * c / 1000, TAG * (t - 1) * (a + 1 + 2 * c) / 1000, ((a + 1) * 768 + c * 4416) * f / t / 1000, 8 * (768 // t)))
print("Key generation of Nunatak on cores, once: rho and Open from all holders (64 bytes) and t sealed, %s bytes at N = 5, 9, 17, 25" % ", ".join(str(64 + TAG * (f + 1)) for f in (2, 4, 8, 12)))
sys.exit(0 if ok else 1)
