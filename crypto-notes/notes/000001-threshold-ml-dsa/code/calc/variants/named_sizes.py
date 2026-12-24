#!/usr/bin/env python3
"""The layout that returns the measured sizes of Glaze's argument, and the least proof size it finds for a witness of a given number of entries.

Run: python3 named_sizes.py   (needs numpy; under a minute)
A proof has one fresh tree over the field of 2^64 - 2^32 + 1, constraints of degree 2 on sums, digests of 32 bytes and salts of 24.
Each error per hash call lies under 2^-129, but the two combinations, at 2^-128. kB is 1,000 bytes.
Controls: the layout returns 55.5 kB for Glaze's proof and 32.9 kB for the lean one, as glaze_lean.py does, and misses them with other counts. Runs of Glaze's proof give 55.6 kB.
"""
from functools import lru_cache
from math import ceil, lgamma, log, log2

lb = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2) if 0 <= k <= n else float("-inf")
cd = lambda a, b: -(-a // b)


@lru_cache(None)
def nodes(q, n):
    whole = lb(n, q)
    return sum((n >> j) * 2 * (2 ** (lb(n - 2 ** (j - 1), q) - whole) - 2 ** (lb(n - 2 ** j, q) - whole)) for j in range(1, int(log2(n)) + 1))


def layout(rows, sent, s, beta, n, q, eta, rho, lp, fe, hb, sb, deg):
    """Bytes of one proof. deg is the degree of constraints on whole rows, or None if all constraints are on sums."""
    dw, d2 = s + lp - 1, 3 * s + 2 * lp - 3
    d1 = deg * dw - s if deg else -1
    nu = rows + rho * (cd(d2 + 1 - lp, s) + (cd(max(1, d1 + 1 - lp), s) if deg else 0))
    nc = cd(nu, beta)
    return fe * (eta * (nc + q) + sent + rho * (d1 + 1 + d2) + lp * (nu + beta * q) + q * beta * s) + sb + nodes(q, n) * hb + q * sb + hb + 10, nc


@lru_cache(None)
def best(entries, sent, bits=129, hb=32, rho=2):
    """The least size in bytes, with packing, layers, tree and positions."""
    out, lp = (1e18,), 3 if bits < 160 else 4
    for s in (16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512):
        rows = cd(entries, s)
        for beta in range(1, 13):
            nc = layout(rows, 0, s, beta, 8192, 1, 1, rho, lp, 8, hb, 24, None)[1]
            for n in (2 ** 13, 2 ** 14, 2 ** 15):
                q = next((q for q in range(4, 200) if nc + q < n // 2 and lb(nc + q - 1, q) - lb(n, q) - 12 <= -bits), None)
                if q:
                    eta = ceil((lb(n, nc + q + 1) + bits) / 64)
                    out = min(out, (layout(rows, sent, s, beta, n, q, eta, rho, lp, 8, hb, 24, None)[0], s, beta, n, q, eta, nc + q - 1))
    return out


def main():
    built, lean = layout(146, 1706, 16, 4, 8192, 27, 20, 5, 6, 5.5, 48, 24, 9)[0], layout(69, 764, 14, 3, 8192, 25, 16, 5, 6, 5.5, 48, 24, 2)[0] + 101 * 26 / 8
    wrong = layout(69, 764, 14, 3, 8192, 27, 20, 5, 6, 5.5, 48, 24, 2)[0] + 101 * 26 / 8
    ok = abs(built - 55542) < 2 and abs(lean - 32933) < 2 and abs(wrong - 32933) > 2000
    print(f"control: {built:.0f} and {lean:.0f} B (runs of the first give 55.6 kB in the mean); with Glaze's counts on the lean rows, which must miss: {wrong:.0f}")
    print("controls hold" if ok else "A CONTROL FAILED")


if __name__ == "__main__":
    main()
