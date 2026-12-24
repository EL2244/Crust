"""Adaptive corruption of the signers on cores: bits lost and bytes added (proofs/cores-adaptive.md).

Run:  python3 engine_adaptive_cores.py

Section 1 checks the counts by listing. Section 2 gives the factors in bits. Section 3 prices the round of approval. Section 4 prices
the wider masks that the plain form needs if a guess multiplies its terms of Mask.
"""
import sys
from functools import lru_cache
from itertools import combinations
from math import comb, log2

from _cores import Engine
from _plain_cores import JOINT, best, gap, groups, odd, price

gap = lru_cache(None)(gap)
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def worst(n, f, family):
    """One over the least chance, over sets U of f parties, that a uniform member of the family misses U."""
    least = min(sum(1 for B in family if not B & set(U)) for U in combinations(range(n), f))
    return len(family) / least if least else float("inf")


def apart(n, f, sets):
    """Whether the parties outside each run of f neighbours meet all signer sets, and those outside two runs never do."""
    runs = [set((i + j) % n for j in range(f)) for i in range(n)]
    meets = lambda rest: all(rest & S for S in sets)
    return all(meets(set(range(n)) - U) for U in runs) and not any(meets(set(range(n)) - U - V) for U, V in combinations(runs, 2))


print("1. Controls")
check("the sum over sets of up to 12 among 25 is 24 bits, as the signers' files print", round(log2(sum(comb(25, j) for j in range(13)))) == 24)
for f in (1, 2, 3, 4):
    n = 2 * f + 1
    arcs = [set((i + j) % n for j in range(f + 1)) for i in range(n)]
    pairs = [{i, (i + f) % n} for i in range(n)]
    check("f = %d: each pair meets all %d signer sets in turns, the factor is %d, and no family does better" % (f, n, n), all(all(B & S for S in arcs) for B in pairs) and worst(n, f, pairs) == n and apart(n, f, arcs))
    check("f = %d: one fixed set of f + 1 signers gives the factor f + 1" % f, worst(n, f, [{i} for i in range(f + 1)]) == f + 1)
check("control: single parties do not meet all sets in turns", not all({0} & set((i + j) % 5 for j in range(3)) for i in range(5)))
check("control: half of the pairs leave a set of two among five with no survivor", worst(5, 2, [{0, 2}, {1, 3}]) == float("inf"))
fam = [set(B) for B in combinations(range(7), 7 - 4 + 1)]
check("all sets of 4 signers among 7 with f = 2: C(7,2)/C(3,2) = 7", abs(worst(7, 2, fam) - comb(7, 2) / comb(3, 2)) < 1e-9)

ROWS = [("3 of 5", 5, 2), ("4 sign among 10", 10, 3), ("5 of 9", 9, 4), ("7 of 13", 13, 6), ("9 of 17", 17, 8), ("13 of 25", 25, 12), ("9 sign among 25", 25, 8)]
print("\n2. Bits: the guess of the set; sets of exactly f; one survivor of a fixed set of f + 1; turns among 2f + 1; all sets of f + 1")
for name, n, f in ROWS:
    print("   %-16s %5.1f %5.1f %5.1f %5.1f %5.1f" % (name, log2(sum(comb(n, j) for j in range(f + 1))), log2(comb(n, f)), log2(f + 1), log2(2 * f + 1), log2(comb(n, f))))
spare = 133 - log2(3 * 2**67)
check("Nunatak's least margin, 133 bits, less 3 * 2^67 terms leaves %.1f (printed: over 60), and %.1f after 24 bits" % (spare, spare - 24), spare > 60)

print("\n3. The round of approval: bytes sent by a signer for a message")
print("  ", [(name, 32 * f) for name, n, f in ROWS])



def masks(T, bar):
    """A wider list than the static script's: all widths that three divides, and the least width in each class of input bits."""
    ws = sorted(set(range(3, 400, 3)) | {1, 2, 4, 8, 16, 32})
    high = [(W, J) for W in ws for J in JOINT if T * (W - 1) + W * (J - 1) < 2500 and (W * J) % 9 == 0]
    low = [(W, J) for W in ws if W <= 72 for J in JOINT if (W * J) % 9 == 0 and W * J <= 108 and T * (W - 1) < 400]
    hv, need, out = sorted({W * J for W, J in high}), {}, set()
    for v2 in {W * J for W, J in low}:
        lo, hi = 0, len(hv)
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if gap(hv[mid], v2) >= bar else (mid + 1, hi)
        need[v2] = hv[lo] if lo < len(hv) else None
    for W2, J2 in low:
        for J in JOINT if need[W2 * J2] else ():
            seen = set()
            for W in sorted(W for W, j in high if j == J and W * J >= need[W2 * J2])[:40]:
                if odd(W) not in seen:
                    seen.add(odd(W))
                    out.add((W, J, W2, J2))
    return sorted(out)


def wider(e, bar, keep=4):
    ms = e.matrices()
    ms = sorted(ms, key=lambda m: e.total([(e.core(16, m), 1, 1536)])[0])[:2] + ms[:1]
    rough = lambda w: min(price(e, 19, bp, bp - 2, groups(e, bp - 2)[0], ms[0], *w, 3)[0] for bp in (16, 17))
    return min(price(e, b, bp, b2, d, m, *w, 3) for w in sorted(masks(e.T, bar), key=rough)[:keep] for m in ms for b in (17, 18, 19, 20)
               for bp in range(13, 19) for b2 in range(bp - 3, bp + 1) for d in groups(e, b2))


print("\n4. The plain form in three stages on all seeds, kB sent on a wider search of masks: at a gap of 65.6 bits or more above the key; raised by the sets of f; by the guess")
PRINTED = {"3 of 5": 140, "5 of 9": 208, "7 of 13": 280, "9 of 17": 336, "13 of 25": 438}
for name, n, f in ROWS:
    if n != 2 * f + 1:
        continue
    e = Engine(n, f, f + 1)
    old = best(e, 3, 65.6)
    check("%s: the static search gives %.0f kB, the printed %d" % (name, old[0], PRINTED[name]), round(old[0]) == PRINTED[name])
    out = [wider(e, 65.6 + add) for add in (0, log2(comb(n, f)), log2(sum(comb(n, j) for j in range(f + 1))))]
    out[0] = min(out[0], old)
    out[1] = min(out[1], out[2])      # masks that meet the larger gap meet the smaller one
    show = lambda x: "%.0f (+%.0f%%; %d, %d values; %.1f bits)" % (x[0], 100 * (x[0] / out[0][0] - 1), x[8][5] * x[8][6], x[8][7] * x[8][8], gap(x[8][5] * x[8][6], x[8][7] * x[8][8]))
    print("    ", name, "|", " | ".join(show(x) for x in out), flush=True)
sys.exit(1 if bad else 0)
