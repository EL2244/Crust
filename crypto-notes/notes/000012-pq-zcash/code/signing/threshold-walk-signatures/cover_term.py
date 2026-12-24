"""Evaluates the cover term of Section B in floating point, for the figures in Sections F and G."""

from math import comb, exp, lgamma, log, log1p, log2, sqrt

G = 12  # grinding bits


def cover(r, layers, w, a):
    """min(1, P(r, J)) from Theorem 2, for an alphabet of a digits."""
    p, prev = float(r), 0
    for j in layers:
        stay = a ** -min(j - prev, w)
        p *= stay + (j > w) * (1 - stay) * (r - 1) * a**-w
        prev = j
    return min(1, p)


def all_classes(r, L, h, w, classes, a=4):
    return sum(cover(r, range(z, L - h, classes), w, a) for z in range(classes))


def load(r, q, M):
    """The probability that r of q paths fall in a given one of M instances."""
    return exp(sum(log((q - i) / M) for i in range(r)) - lgamma(r + 1) + (q - r) * log1p(-1 / M))


def bits(L, h, w, classes, q, a=4):
    """-log2 of the cover term. The sum leaves out loads far from the mean."""
    M = a**h
    mean = q / M
    loads = range(max(1, int(mean - 12 * sqrt(mean))), min(q, int(mean + 25 * sqrt(mean) + 120)) + 1)
    return G - log2(sum(load(r, q, M) * all_classes(r, L, h, w, classes, a) for r in loads))


def nodes(L, h, w, a=4):
    return sum(a**j for j in range(h)) + a**h * sum(a ** min(i, w) for i in range(L - h))


def least(f):
    """The least L with f(L) >= 128, by bisection."""
    lo, hi = 50, 200
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if f(mid) >= 128 else (mid, hi)
    return hi


def main():
    print("# L = 96: h w classes | nodes | bits at q = 2^8, ..., 2^16 (2^13 after the first row)")
    for h, w, c in [(2, 6, 3), (2, 6, 2), (2, 6, 1), (3, 5, 3), (2, 5, 3)]:
        top = 16 if (h, w, c) == (2, 6, 3) else 13
        print(h, w, c, "|", nodes(96, h, w), "|", *(f"{bits(96, h, w, c, 2 ** k):.2f}" for k in range(8, top + 1)))

    print("# (L, h, w) = (96, 2, 6), q = 2^11: classes | bits")
    for c in (1, 2, 3, 4, 5, 10):
        print(c, "|", f"{bits(96, 2, 6, c, 2 ** 11):.3f}")

    print("# (h, w) = (2, 6), q = 2^11: classes | least L for 128 bits")
    for c in (1, 2, 3):
        print(c, "|", least(lambda L: bits(L, 2, 6, c, 2**11)))

    print("# 3-of-5, with theta = 10 and q = 3 q_1: classes | bits at L = 96, q_1 = 2^10 | least L for 128 bits")
    for c in (2, 3):
        f = lambda L: bits(L, 2, 6, c, 3 * 2**10) - log2(10)
        print(c, "|", f"{f(96):.2f}", "|", least(f))

    print(
        "# larger quorums at L = 96, q_1 = 2^10: t n | theta | bits of theta times the cover term, square and triangle"
    )
    for t, n in ((4, 7), (5, 9), (6, 11)):
        theta = comb(n, t - 1)
        print(t, n, "|", theta, "|", *(f"{bits(96, 2, 6, c, (n - t + 1) * 2 ** 10) - log2(theta):.2f}" for c in (2, 3)))

    print("# 2-of-3 at the main parameters: the largest q_1 with a cover term of 128 bits")
    lo, hi = 2**10, 2**11
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if bits(96, 2, 6, 3, 2 * mid) >= 128 else (lo, mid)
    print(lo)

    print(
        "# separate signers, (h, w) = (4, 4), 2^10 signatures each: honest signers | bits at L = 73, 74 | least L for 128 bits"
    )
    for honest in (2, 3):
        f = lambda L: bits(L, 4, 4, 1, 2**10) - log2(honest)
        print(honest, "|", f"{f(73):.2f} {f(74):.2f}", "|", least(f))

    print("# 2-of-3, w = 6, q_1 = 2^20, h = 7: least L for 128 bits | log2 nodes | table in GB")
    L = least(lambda L: bits(L, 7, 6, 3, 2**21))
    print(L, "|", f"{log2(nodes(L, 7, 6)):.1f}", "|", f"{16 * nodes(L, 7, 6) / 1e9:.0f}")

    print("# 256-bit labels, two digits, (h, w) = (4, 12), three classes, q = 2^11: least L for 128 bits | table in MB")
    L = least(lambda L: bits(L, 4, 12, 3, 2**11, a=2))
    print(L, "|", f"{32 * nodes(L, 4, 12, a=2) / 1e6:.0f}")

    print(
        "# fullest instance at (96, 2, 6), q = 2^11: paths r | log2 of the keys per instance with r or more | bits from that instance"
    )
    tail = sum(load(k, 2**11, 16) for k in range(205, 400))
    print(205, "|", f"{-log2(16 * tail):.1f}", "|", f"{G - log2(all_classes(205, 96, 2, 6, 3) / 16):.1f}")


if __name__ == "__main__":
    main()
