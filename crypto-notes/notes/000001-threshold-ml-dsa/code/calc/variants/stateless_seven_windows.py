"""Windows, ranges and chances of the stateless signer on fixed groups of seeds (proofs/stateless-seven.md, section 2).

Run:  python3 stateless_seven_windows.py   (under a minute)

Parts 1 to 3 repeat the steps of Lemmas 1 and 2 of proofs/stateless-four.md for 5 and 10 groups, at 18 and 27 values of m', over all values of a summand
and all sums of masks and dithers. Coverings, margins and the map F are those of _seven_values.py, and the laws of the masks are those of section 2.
Part 4 gives the chance that a pool of trits runs out. Part 5 gives the chances of the tests on uniform views, where (T2) is exact for a given c t0,
in the mean over 4,000 draws of c and a uniform t (_hint_share.py).
"""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, floor, log2

import numpy as np

import _fips204 as FI
from _hint_share import share
from _seven_values import G, G1, G2, KNOWERS, MARGINS, Q, preimage

BETA, NINE, bad = 196, [a + 3 * b for a in (-1, 0, 1) for b in (-1, 0, 1)], []
MASK = {7: {x + 9 * u + 54 * b - 95 for x in NINE for u in range(16) for b in (0, 1)}, 10: {x + 9 * u + 22 * b - 43 for x in NINE for u in range(8) for b in (0, 1)}}
LOW = [{x + 9 * b - 5 for x in NINE for b in (0, 1)}, {x + 9 * t for x in NINE for t in (-1, 0, 1)}]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def offsets(wide): return -16 * min(LOW[wide]), 16 * max(LOW[wide]) + 15


def lift(n, b):
    """Bounds on the start a0 of the window of Lemma 1, and a0 itself where all known summands lie highest or lowest above their cells."""
    x = np.arange(Q)
    cell = preimage(x) >> 23 - b
    above, first = x * 2**b - Q * cell, np.r_[True, cell[1:] != cell[:-1]]
    ends = [(n - 1) * Fraction(int(f(above)), 2**b) + Fraction(int(f(above[first])), 2**b) - Fraction(n // 2 * Q, 2**b) for f in (np.min, np.max)]
    seen = []
    for known in (int(above.argmin()), int(above.argmax())):
        lifted = x + (n - 1) * known - Q * (cell + (n - 1) * int(cell[known]) + n // 2 >> b)
        assert lifted.max() - lifted.min() == Q - 1 and len(np.unique(lifted)) == Q
        seen.append(int(lifted.min()))
    return ceil(ends[0]), floor(ends[1]), seen


def reach(k, n, law, lo, hi):
    """The least and the greatest (psi + top - dithers) / k - masks, for psi in [lo + k beta, q - hi - k beta), with all tops, dithers and masks that make it whole."""
    out = []
    for psi in (*range(lo + k * BETA, lo + k * BETA + k), *range(Q - hi - k * BETA - k, Q - hi - k * BETA)):
        out += [(psi + top - u) // k - m for top in range(k) for u in range((k - 1) * n + 1) if (psi + top - u) % k == 0 for m in (n * min(law), n * max(law))]
    return min(out), max(out)


def low_part(n, law, lo, hi): return tuple(x - G2 for x in reach(16, n, law, lo, hi))
def response(n, law, lo, hi): return tuple(x - G for x in reach(8, n, law, lo, hi))


def counted(n, law, up, down):
    """(T2) counts each hint that any masks give, and whether both of its bounds on r are met with equality."""
    y, u, m = np.ogrid[:16, :15 * n + 1, n * min(law):n * max(law) + 1]
    whole = np.broadcast_to((y - u) % 16 == 0, np.broadcast_shapes(y.shape, u.shape, m.shape))
    over, under = ((y + up * n) // 16 - (y - u) // 16 + m)[whole], ((y - u) // 16 - m + (down * n - y) // 16)[whole]
    return over.min() >= 0 and under.min() >= 0, over.min() == 0 == under.min()


def pool(n): return (lambda pairs: log2(sum(comb(pairs, k) * 3**k for k in range(n))) - 2 * pairs)(3 * n // 2 + 64)


@lru_cache(maxsize=None)
def low_tests(lo, hi, up, down):
    """Chances of (T1), and of (T1) with (T2), from the margins and the whole offsets."""
    width = Q - lo - hi - 32 * BETA
    counts = lambda u: sum(np.maximum(0, 16 * u + up + top - 15 - hi - 16 * BETA) + np.maximum(0, down - 16 * u - top + 1 - lo - 16 * BETA) for top in range(16)) / 16 / width
    return (width / Q)**1536, (width / Q)**1536 * share(counts)[0]


def tests(lo, hi, up, down, lo3, hi3): return *low_tests(lo, hi, up, down), (1 - (lo3 + hi3 + 16 * BETA) / Q)**1280


def chances(N, wide):
    n, m = len(KNOWERS[N]), MARGINS[N]
    return tests(m[2 + wide], m[2 + wide], *(n * x for x in offsets(wide)), m[0], m[1])


if __name__ == "__main__":
    edge = np.array([s * G2 + e for s in (-1, 1) for e in range(-3, 4)])
    check("a hint needs r + c t0 above gamma2 or at most -gamma2", all(((FI.high_bits(G * top + edge) == top) | (edge > G2) | (edge <= -G2)).all() for top in range(16)))
    check("control: the steps give the ranges of Lemma 2 at four pieces, z in %s and r in %s" % (response(4, {-126, 125}, 128, 64), low_part(4, LOW[0], 592, 592)),
          response(4, {-126, 125}, 128, 64) == (-524067, 524076) and low_part(4, LOW[0], 592, 592) == (-261690, 261691))
    for N, masks in KNOWERS.items():
        n, f, (lo, hi, *low) = len(masks), N // 3, MARGINS[N]
        covers = lambda family: all(any(not m & sum(1 << i for i in U) for m in family) for U in combinations(range(N), f))
        check("%d parties: %d groups of %d knowers miss each set of %d, and %d of them do not (control)" % (N, n, f + 1, f, n - 1), covers(masks) and not covers(masks[1:]) and {m.bit_count() for m in masks} == {f + 1})
        nonce, commit = lift(n, 17), lift(n, 15)
        check("  1. a0 lies in [%d, %d] for a nonce (met: %s), inside the margins %d and %d" % (*nonce, lo, hi), nonce[1] <= lo and -nonce[0] <= hi and nonce[0] <= min(nonce[2]) and max(nonce[2]) <= nonce[1])
        check("     and in [%d, %d] for w (met: %s), inside %d and %d" % (*commit, *low), max(commit[1], -commit[0]) <= min(low) and commit[0] <= min(commit[2]) and max(commit[2]) <= commit[1])
        check("     control: margins of one cell less miss the values met", max(nonce[2]) > lo - 64 and -min(nonce[2]) > hi - 64)
        z = response(n, MASK[N], lo, hi)
        check("  2. m has %d values from %d to %d, and z lies in %s, under %d" % (len(MASK[N]), min(MASK[N]), max(MASK[N]), z, G1 - BETA), max(map(abs, z)) < G1 - BETA and len(MASK[N]) == max(MASK[N]) - min(MASK[N]) + 1)
        for wide in (0, 1):
            (up, down), m = offsets(wide), low[wide]
            r, least = low_part(n, LOW[wide], m, m), (down * n + 1, up * n + 16)
            ends = np.array([G * top + x + e for top in range(16) for x in r for e in (-BETA, 0, BETA)]).reshape(16, -1)
            check("  3. %d values: offsets %d and %d a group count each hint; margin %d keeps r in %s, under %d" % (len(LOW[wide]), up, down, m, r, G2 - BETA),
                  counted(n, LOW[wide], up, down) == (True, True) and max(map(abs, r)) < G2 - BETA and (FI.high_bits(ends) == np.arange(16)[:, None]).all())
            inside = lambda a, b: max(map(abs, low_part(n, LOW[wide], a, b))) < G2 - BETA
            check("     the least margins are %d below and %d above, and one less fails at either end (control)" % least, inside(*least) and not inside(least[0] - 1, least[1]) and not inside(least[0], least[1] - 1))
        check("     control: 27 values under the narrow margin reach %s, and the narrow offsets miss hints" % (low_part(n, LOW[1], low[0], low[0]),),
              min(map(abs, low_part(n, LOW[1], low[0], low[0]))) >= G2 - BETA and not counted(n, LOW[1], *offsets(0))[0])
    check("4. a pool runs out with 2^%.1f at 5,632 trits and 2^%.1f at 7,168, both under 2^-244; control: 2^%.1f at 1,280" % (pool(5632), pool(7168), pool(1280)), max(pool(5632), pool(7168)) < -244 < pool(1280))
    four, wider = tests(592, 592, 576, 572, 128, 64), tests(893, 848, 832, 892, 128, 64)
    check("5. control: four pieces pass the low part with %.3f (%.3f at 27 values) and psi with %.2f, as section 6 and Theorem 1 of that file print" % (four[1], wider[1], four[2]),
          "%.3f %.3f %.2f" % (four[1], wider[1], four[2]) == "0.254 0.229 0.60" and "%.3f" % four[0] != "0.254")
    print("   parties; values of m' | (T1) | low part | psi | attempts for a signature")
    for N in KNOWERS:
        for wide in (0, 1):
            x = chances(N, wide)
            print("   %d; %d | %.4f | %.4f | %.4f | %.1f" % (N, len(LOW[wide]), *x, 1 / x[1] / x[2]))
    sys.exit(bool(bad))
