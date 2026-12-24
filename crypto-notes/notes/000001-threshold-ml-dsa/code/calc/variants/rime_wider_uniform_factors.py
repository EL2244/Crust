"""How the uniform distribution on n values splits into independent parts, for section 6 of proofs/rime-wider.md (n = 9).

Run: python3 rime_wider_uniform_factors.py
The generating function 1 + x + ... + x^(n-1) has the real factors x^2 - 2 cos(2 pi k / n) x + 1, and x + 1 for even n. A part is a product of some of them.
Coefficients are computed to 60 digits. Each is an algebraic integer of degree 3 at most whose conjugates are at most 70 in size, so it is zero or at least 1/4,900.
The control is n = 8, which is a sum of three parts, on {0, 1}, {0, 2} and {0, 4}.
"""
import sys
from itertools import product

from mpmath import cos, mp, mpf, pi

mp.dps = 60


def times(f, g):
    return [sum(f[i] * g[k - i] for i in range(len(f)) if 0 <= k - i < len(g)) for k in range(len(f) + len(g) - 1)]


def parts(n, count):
    """All ways to give each real factor to one of count parts, as lists of the parts' coefficients."""
    factors = [[mpf(1), -2 * cos(2 * pi * k / n), mpf(1)] for k in range(1, (n + 1) // 2)] + [[mpf(1), mpf(1)]] * (1 - n % 2)
    for place in product(range(count), repeat=len(factors)):
        out = [[mpf(1)] for _ in range(count)]
        for f, i in zip(factors, place):
            out[i] = times(out[i], f)
        yield out


show = lambda f: " + ".join("1" if k == 0 else "x" if k == 1 else f"x^{k}" for k, c in enumerate(f) if c > 0.5)
found = {}
for n in (9, 8):
    two = list(parts(n, 2))
    assert all(abs(c) < 1e-50 or abs(c) >= 1 / 4900 for x in two for c in x[0])
    good = lambda x: all(c > -1e-50 for f in x for c in f)
    passing = [x[0] for x in two if good(x)]
    assert all(abs(c) < 1e-50 or abs(c - 1) < 1e-50 for f in passing for c in f)
    found[n] = len({tuple(sorted(map(show, x))) for x in parts(n, 3) if good(x) and min(map(len, x)) > 1})
    print(f"n = {n}: {len(two)} products, of which {len(passing)} have non-negative coefficients and a cofactor with such coefficients:", "; ".join(sorted(map(show, passing), key=len)))
    print(f"       splits into three parts that are not constant: {found[n]}")
print("ok  " if found[9] == 0 else "FAIL", "nine values do not split into three parts")
print("ok  " if found[8] == 1 else "FAIL", "control: eight values do")
sys.exit(found != {9: 0, 8: 1})
