# finds weights (j0, W) that certify each agreement A in exact arithmetic; prints s, log N, start, certified A, log
# ratio, j0, W
from fractions import Fraction as Fr
from math import *
from multiprocessing import Pool

p, m, k, l = 65521, 48, 35841, 59888


def Phi(s, j0, W):
    r = s - 1 - j0
    if r == 0:
        return Fr(1)
    return 1 - sum(
        Fr(
            (-1) ** (r - i) * (i * l - W) ** (s + 1),
            l ** (s + 1) * i ** (s + 2 - r) * factorial(i - 1) * factorial(r - i),
        )
        for i in range(1, r + 1)
        if i * l > W
    )


def lg(x):
    f = lambda n: (log2(n >> (n.bit_length() - 60)) + n.bit_length() - 60) if n.bit_length() > 60 else log2(n)
    return f(x.numerator) - f(x.denominator)


def val(s, A, j0, W):
    u = [(m + s - 1 - 2 * j if j < m else 0) + max(0, j - j0) for j in range(s)]
    mu = l * (k - 1) // A + 1
    F = Phi(s, j0, W)
    return (k - 1) * l ** (s + 1) * F * prod(u) / Fr((mu + W + sum(u)) ** (s + 1)) if F > 0 else Fr(1, 10**9)


def best(s, A):
    tau = (k - 1) / A
    us = lambda j0: [(m + s - 1 - 2 * j if j < m else 0) + max(0, j - j0) for j in range(s)]
    cd = sorted((sum(log((tau + max(0, j - j0)) / u) for j, u in enumerate(us(j0))), j0) for j0 in range(min(m, s)))
    js = set(j for _, j in cd[:5]) | ({s - 1} if s <= m else set())
    b = (Fr(0), 0, 0)
    for j0 in js:
        if j0 == s - 1:
            b = max(b, (val(s, A, j0, 0), j0, 0))
            continue
        om = [max(0, j - j0) for j in range(s)] + [0, 0]
        w0 = l * sum(o / (tau + o) for o in om) / sum(1 / (tau + o) for o in om)
        lo, hi = 0.5 * w0, 2.5 * w0 + l / 8
        for _ in range(14):
            a, c = lo + 0.382 * (hi - lo), lo + 0.618 * (hi - lo)
            if val(s, A, j0, int(a)) > val(s, A, j0, int(c)):
                hi = c
            else:
                lo = a
        W = int((lo + hi) / 2)
        b = max(b, (val(s, A, j0, W), j0, W))
    return b


def cert(a):
    s, lN, A = a
    for d in range(0, 40):
        v, j0, W = best(s, A + d)
        if v > 2**lN:
            return s, lN, A, A + d, round(lg(v), 3), j0, W
    return s, lN, A, None


# fmt: off
J = [
    (20, 128, 41885), (26, 128, 17116), (32, 128, 10020), (38, 128, 7112), (44, 128, 5739), (50, 128, 5110),
    (58, 128, 4533), (66, 128, 4125), (75, 128, 3784), (86, 128, 3474), (100, 128, 3183), (120, 128, 2889),
    (150, 128, 2598), (200, 128, 2308),
]
# fmt: on
if __name__ == '__main__':
    assert l < p and l * (k - 1) <= p * p // 2
    with Pool() as P:
        R = P.map(cert, J, 1)
    for r in R:
        print(r, flush=True)
