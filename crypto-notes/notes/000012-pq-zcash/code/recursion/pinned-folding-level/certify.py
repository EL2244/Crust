#!/usr/bin/env python3
"""Round errors of the shapes in shapes.txt: Theorem A at a pinned level in exact integers, the closed-form
Johnson bound at the other levels, and the rounds of Theorem B. Also checks that the parts of a hiding zone of variant L fit."""
from fractions import Fraction
from math import ceil, comb, isqrt, log2
from pathlib import Path

Q = 2**192


def bits(x):
    x = Fraction(x)
    return log2(x.denominator) - log2(x.numerator)


def johnson(n, dim, t, g, first, previous_length, next_list):
    """The best threshold among the multiplicities 2^2..2^10: (bits, list size)."""
    best, d = (0, 0), dim - 1
    for e in range(2, 11):
        m = 2**e
        a = -(-(isqrt(n * d * (2 * m + 1) ** 2 - 1) + 1) // (2 * m))
        assert a <= n
        lst = Fraction(n * (a - d), a * a - n * d)
        fold = Fraction(8, 3) * n * Fraction(2 * m + 1, 2) ** 3 * Fraction(n, d) * Fraction(Q, Q - 1)
        other = lst * 2**31 if first else lst * lst * previous_length
        queries = (Fraction(a - 1, n) ** t + (t + 1) * next_list / Q) / 2**g
        best = max(best, (min(bits(queries), bits((fold + other) / Q)), lst))
    return best


def certify(name, s):
    options, s = s.split("@")[0].split(":")
    s, _, pin = s.partition("/")
    nb, size, lanes, zk, _, _, nfin, *rest = map(int, s.split(","))
    levels = [rest[i : i + 4] for i in range(0, len(rest), 4)]
    layered, k0 = options == "L", levels[0][0]
    wb = 7 if layered else 8
    m = [nb + wb - sum(v[0] for v in levels[: l + 1]) for l in range(len(levels))]
    rows = (size >> max(0, wb - k0) << max(0, k0 - wb)) if layered else size
    out, lst = [], Fraction(1)
    for l, (k, d, t, g) in reversed(list(enumerate(levels))):
        n, dim = t << d, nfin << (m[l] - m[-1])
        if pin and l == len(levels) - 1:
            rho, a, mm = map(int, pin.split(","))
            r, mu, w = rho - 1, 1 << mm, (3 << k if l else rows + 3 * zk)
            assert dim + 3 * r + 1 <= a <= n and dim % mu == 0
            theta = max(a, dim + 3 * mu - 1 + r) - 1
            out.append(("seeds", bits(Fraction(w, 2**64) ** rho * Fraction(comb(n, dim + 2 * r + 1), comb(a - rho, dim + r)))))
            out.append(("zeta", bits(Fraction(r + dim // mu, Q - 2**128))))
            out.append(("queries", bits((Fraction(theta, n) ** t + Fraction(t, Q)) / 2**g)))
            if l == 0:
                out.append(("ring switch", bits(Fraction(2**31, Q))))
        else:
            b, lst = johnson(n, dim, t, g, l == 0, 1 << m[l - 1] if l else 0, lst)
            out.insert(0, (f"level {l}", b))
    if layered:
        out.append(("Theorem B", bits(lst * max((lanes + 2) << (nb + 6), 3 * lanes + 5) / Fraction(Q))))
    if layered and zk:
        xb, lo = max(0, k0 - 7), max(0, 7 - k0)
        pads = 2 * (nb + 12) + 6 + 2 * lanes + 3 * (2 * nb + 40) + 15
        first_cell = ((64 << xb) - 8 - 3 * ceil(pads / 64)) >> xb
        assert k0 >= 6 and levels[0][2] <= (first_cell << lo) - 2 * k0
    least = min(b for _, b in out)
    print(f"{name}: least {least:.2f}; " + ", ".join(f"{k} {b:.2f}" for k, b in out))
    assert least >= 132


for line in (Path(__file__).parent / "shapes.txt").read_text().splitlines():
    if line and not line.startswith("#"):
        *name, shape = line.split()
        certify(" ".join(name), shape)


def reach(bound):
    """log2 of the number of oracle queries at which an increasing bound reaches 1."""
    low, high = 0.0, 256.0
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(2**mid) < 1 else (low, mid)
    return low


print(
    f"the baseline's Theorem 2 at 132 bits, log2 queries at which the bound reaches 1:"
    f" classical {reach(lambda n: n / 2**132 + n * n / 2**257):.2f},"
    f" quantum {reach(lambda n: 10 * n * n * (2.0**-132 + n / 2**256)):.2f}"
)
