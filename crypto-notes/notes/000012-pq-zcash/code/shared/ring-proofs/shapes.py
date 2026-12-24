# Shapes of the ring proofs: the bits of every round, by the formulas of recursion/self-verifying-proof-format/levels.py,
# with the rounds that a region and a product lane add. "shapes.py search NB CAP E WORK" lists the shapes with the fewest calls.
import sys
from fractions import Fraction as Fr
from math import comb, isqrt, lgamma, log, log2

q = 2**192
# name: nb, e (all copies), last dimension k, levels (bits folded, tree height, queries, grinding), pin (seed pairs, A, log2 mu)
SHAPES = {
    "1 link": (8, 13, 100, [(6, 11, 36, 16), (3, 10, 17, 18)], (21, 167, 2)),
    "2 links": (9, 14, 200, [(6, 11, 41, 16), (3, 11, 17, 18)], (38, 334, 3)),
    "1 row": (8, 14, 120, [(6, 11, 37, 18), (3, 10, 18, 14)], (24, 196, 3)),
    "2 rows": (9, 15, 120, [(6, 11, 42, 18), (4, 11, 16, 16)], (27, 216, 3)),
    "4 rows": (10, 16, 240, [(6, 12, 42, 18), (4, 11, 18, 16)], (43, 423, 4)),
    "32 rows": (13, 19, 944, [(6, 13, 58, 18), (5, 11, 23, 18)], (123, 1517, 4)),
}


def bits(x):
    x = Fr(x)
    return log2(x.denominator) - log2(x.numerator)


def fold_count(n, k, a):
    """The least count of bad coins of a row fold, over the multiplicity w and the degrees d1, d2."""
    d0, best, w0 = k - 1, None, 1
    while Fr(a * a) < Fr(n * d0) * (1 + Fr(1, 2 * w0)) ** 2:
        w0 += 1
    for w in range(max(1, w0 // 2), w0 + 3):
        dm = (w * a - 1) // d0
        for d1 in range(max(1, dm * 7 // 10), dm + 1, max(1, dm // 400)):
            s0 = (d1 + 1) * w * a - d0 * d1 * (d1 + 1) // 2 - n * w * (w + 1) // 2
            if s0 <= 0:
                continue
            s1 = w * a * d1 * (d1 + 1) // 2 - d0 * d1 * (d1 + 1) * (2 * d1 + 1) // 6 - n * (w * (w - 1) * w // 2 - (w - 1) * w * (2 * w - 1) // 6)
            d2 = max(s1 // s0, d1, w - 1)
            c = 2 * d1 * d2 + Fr(d1 * (1 + 4 * d0 * d2) * (n - d0), a - d0) + d1 * (1 + n - a)
            best = c if best is None or c < best else best
    return best


def upper(k, d, t, g, below, more):
    """A level above the last: the agreement a that gives 132 bits at the points, the list size, and the bits of both rounds."""
    n = t << d
    f = lambda x: Fr(1, 2**g) * (Fr(x - 1, n) ** t + Fr(below * (t + more), q))
    lo, hi = isqrt(n * (k - 1)) + 1, n
    if f(lo) > Fr(1, 2**132):
        return None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if f(mid) <= Fr(1, 2**132) else (lo, mid - 1)
    size = n * (lo - k + 1) // (lo * lo - n * (k - 1))
    return size, bits((fold_count(n, k, lo) + 2 * size) / q), bits(f(lo))


def last(k, lv, pin):
    (kl, d, t, g), (rho, a, mm) = lv, pin
    n, r, w, k2 = t << d, rho - 1, 3 << kl, k + (3 << mm) - 1
    assert a >= k + 3 * rho - 2 and k % (1 << mm) == 0 and a <= n
    seeds = Fr(w, 2**64) ** rho * Fr(comb(n, k + 2 * r + 1), comb(a - rho, k + r))
    return bits(seeds), bits(Fr((k >> mm) + r - 1, q)), bits(Fr(1, 2**g) * (Fr(max(a, k2 + r) - 1, n) ** t + Fr(t, q)))


def report(name):
    nb, e, k, lv, pin = SHAPES[name]
    size, out = 1, []
    for l in range(len(lv) - 2, -1, -1):
        dim = k << sum(x[0] for x in lv[l + 1 :])
        size, fold, points = upper(dim, *lv[l][1:], size, l + 2 < len(lv))
        out += [fold, points] + ([bits(Fr(comb(size, 2) * ((dim << lv[l][0]) - 1), q))] if l else [])
    free = max(0, nb + 2 - e)
    ring = {"rho": 2**e, "x'": 5, "gamma": 16, "gates": 8, "pi": 4 * 2**free + 8, "blocks": 2, "alpha": 17}
    front = {"skip": 126, "switch": 2**31}
    least = lambda v: min(192 - log2(size * x) for x in v.values())
    tail = last(k, lv[-1], pin)
    print(f"{name}: blocks {dim // 4}, list {size}, ring rounds {least(ring):.1f}, other front rounds {least(front):.1f},",
          "levels", " ".join(f"{x:.2f}" for x in out), "last", " ".join(f"{x:.2f}" for x in tail),
          f"least {min(out + list(tail) + [least(ring), least(front)]):.2f}")


def lc(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def cheapest(v):
    """Those of (calls, work, ..) that no other beats in both."""
    out = []
    for x in sorted(v):
        if not out or x[1] < out[-1][1]:
            out.append(x)
    return out


def above(k, width, lows, more):
    """Puts a level that folds 2^k rows of width words above each of lows = (calls, work, dimension, list size, levels, ..)."""
    dim, leaf, found = lows[0][2] << lows[0][4][0][0], width // 8 + 1, []
    for d in range(8, 16):
        for g in range(8, 23, 2):
            for t in range(12, 120):
                n = t << d
                if n > 3 * dim and t * log2(n / dim) / 2 + g > 132.6:
                    u = upper(dim, d, t, g, max(x[3] for x in lows), more)
                    if u and u[1] >= 132:
                        work = n * (leaf + 1) * 2.2 + 2**g
                        found += [(t * (leaf + d) + 2 * x[4][0][0] + 2 + x[0], work + x[1], dim, u[0], [(k, d, t, g)] + x[4]) + x[5:] for x in lows]
                        break
    return cheapest(found)


def search(nb, cap, e, work):
    """work bounds the prover's compressions and their equivalent in encoding, in millions. The calls leave out the front."""
    found = []
    for mid, k1, mm in ((a, b, c) for a in (0, 3, 4, 5) for b in (3, 4, 5) for c in (2, 3, 4)):
        k = -(-4 * cap >> mid + k1 + mm) << mm
        if not 64 <= k <= min(1100, 1 << nb + 2 - k1 - mid):
            continue
        lows = []
        for d in range(8, 16):
            for g in range(8, 21, 2):
                for t in range(8, 40):
                    n = t << d
                    a = int(n * 2 ** ((g - 132.02) / t)) + 1
                    ok = lambda rho: a >= k + 3 * rho - 2 and a >= k + (3 << mm) + rho - 2 and \
                        rho * (64 - log2(3 << k1)) - lc(n, k + 2 * rho - 1) + lc(a - rho, k + rho - 1) >= 132.02
                    rho = next((r for r in range(2, max(2, (a - k) // 3 + 1)) if ok(r)), None)
                    if rho and a <= n:
                        calls = t * ((3 << k1) // 8 + 1 + d) + (2 * rho + (k + rho + 3 * (k >> mm) + k + (3 << mm)) * 1.04) / 8
                        lows.append((calls, n * ((3 << k1) // 8 + 2) * 2.2 + 2**g, k, 1, [(k1, d, t, g)], k, (rho, a, mm)))
                        break
        lows = cheapest(lows)
        found += above(6, 52, above(mid, 3 << mid, lows, 0) if mid else lows, mid > 0)
    found = [(round(x[0]), x[1], x[5], x[4], x[6]) for x in found]
    best = 1e99
    for x in sorted(x for x in found if x[1] <= work * 1e6):
        if x[1] < best:
            best = x[1] * 0.93
            print(x[0], round(x[1] / 1e6, 2), (nb, e) + x[2:])


if __name__ == "__main__":
    if len(sys.argv) not in (1, 6) or sys.argv[1:2] not in ([], ["search"]):
        sys.exit("usage: shapes.py [search NB CAP E WORK]")
    if len(sys.argv) > 1:
        search(*map(int, sys.argv[2:5]), float(sys.argv[5]))
    else:
        for s in SHAPES:
            report(s)
