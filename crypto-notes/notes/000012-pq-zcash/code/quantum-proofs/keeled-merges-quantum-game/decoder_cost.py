# Multiplications in GF(2^64) of the list decoder in decoder.c, by formula, and a comparison with its counts in
# decoder.out.
from functools import lru_cache
from math import ceil


def lg(x):
    return (x - 1).bit_length()


def threshold(n, k, l):
    """The least A at which polynomials of degree l in Y and weighted degree below A outnumber the n conditions."""
    lo, hi = k, n + k
    while lo < hi:
        A = (lo + hi) // 2
        lo, hi = (lo, A) if sum(max(A - j * (k - 1), 0) for j in range(l + 1)) > n else (A + 1, hi)
    return lo


def interpolation(n, l):
    """Step 1 for one row. Exact when no column is absent and no point is met in advance, and an upper bound otherwise."""
    L = l + 1

    @lru_cache(None)
    def node(m, points, last):
        if m == 5:
            return sum(73 + l + L * L * (t + 1) + L * (31 - t) for t in range(points)) + 81 * L * L
        N, rows = 2 ** (m - 1), 1 if last else L
        values = 1 + N * (m - 1) // 2
        if points <= N:
            return node(m - 1, points, last) + rows * L * values
        return (
            node(m - 1, N, False)
            + node(m - 1, points - N, last)
            + L * L * (values + N)
            + rows * L * (values + L * (2 * N + 1) + N * m + 1)
        )

    return n * (l - 1) + node(lg(n), n, True)


def bound(n, k, l):
    """Upper bounds for the four steps, for one row."""
    A = threshold(n, k, l)
    a, kk = lg(A), lg(k)
    choice = ceil(2 * l * A / 2**a) * (l + 1) * a * 2 ** (a - 1) + l * l * (7 * l + 1) * A
    products = sum((3 * m + 5) * 2**m for m in range(kk + 1))
    roots = (
        64 * l * (64 * l + 8 * l * l + 200)
        + (l + 1) * a * 2 ** (a - 1)
        + l * ((2 * l + 3) * products + 73 + kk * 2 ** (kk - 1))
    )
    return interpolation(n, l), choice, roots, l * ceil(n / 2**kk) * kk * 2 ** (kk - 1)


if __name__ == "__main__":
    print("n k l A test: counted / bound, for the four steps over four rows")
    for line in open("decoder.out"):
        x = line.split()
        n, k, l, A = map(int, x[:4])
        counted = list(map(int, x[-4:]))
        b = [4 * y for y in bound(n, k, l)]
        assert A == threshold(n, k, l) and all(c <= y for c, y in zip(counted, b)) and x[6] == x[8]
        print(n, k, l, A, x[4], *("%.3f" % (c / y) for c, y in zip(counted, b)))
    print("n = 2^21: 1/rate, l, agreement, bits a position, products a column and row, share of step 1")
    for r, l in ((16, 2), (16, 4), (64, 2), (64, 3), (64, 5), (64, 7), (64, 10), (256, 7), (256, 15)):
        from math import log2

        n = 2**21
        A = threshold(n, n // r, l)
        b = bound(n, n // r, l)
        print(r, l, "%.4f %.2f %d %.2f" % (A / n, -log2(A / n), sum(b) / n, b[0] / sum(b)))
