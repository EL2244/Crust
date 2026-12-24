# Security bits with labels and 2^32 blocks in the ledger settings: supply, a registrar with 2^16 places,
# blocks as ticks, cohorts of one. cap = steps a block, J = grid width, B = bytes a hash value,
# extra = error a query added by cohorts of one in their other rounds.
from math import log2

W = 255.0
k1 = 64


def kap(T):
    return 2 ** (T - 120) + 2 ** (2 * T - 249) + 2 ** (2 * T - 255)  # error of the final proof (Section 2)


# Sum of the round errors (Section 5): the worst last-round error of node_sizes.py, plus the errors of rounds 2 to 7
# for each of two slots. Each of those is the degree of the round's check over the field size, about 2^128.
se = 2**-101.4 + 2 * (2**-126.4 + 2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)


def err(T, b, n, cap, J, B, unif, extra=0):
    k2 = 14 * J
    n0 = (k1 + 1) * (k2 + 1) - 1
    n1 = 2 * k1 + 2 * k2 + 9 * k1 * k2 // 8
    N = 32 + log2(cap)
    Nc = log2(2 * 4096 * cap)
    U = 2**20
    Q = 2 ** (T - b) * n
    t = 2 ** (T - W)
    nl = n1 if unif else n0
    X = 2 * nl * Q
    e = Q * se + extra * 2**T + (U + (8 + 65280) * Q) * t
    y = (1 + 40 * 2**Nc) * t
    best = 9
    for x in range(160, 400):
        nu = x / 4
        Z = nl * Q * 2 ** (2 * nu - 256)
        E = 2 * 2 ** (N - nu)
        d = 2 * y * X if B is None else max(2 * y * X, e + Z)
        v = (
            kap(T)
            + 1.5 * 2 ** (2 * T - 256)
            + d
            + 2 * (e + y * X + Z)
            + (13 if unif else n0) * E
            + (0 if B is None else (2 + 4 * X) * 2 ** (T - (4 * B - 1)))
        )
        best = min(best, v)
    return best


def solve(f, tgt):
    lo, hi = 30.0, 126.0
    for _ in range(20):
        m = (lo + hi) / 2
        if f(m) <= tgt:
            lo = m
        else:
            hi = m
    return int(lo * 100) / 100


def row(b, n, cap, J, B, extra=0):
    return (b,) + tuple(
        solve(lambda T: err(T, b, n, cap, J, B, u, extra), tg) for u, tg in ((0, 0.5), (0, 2**-20), (1, 2**-20))
    )


print('setting, cap, bytes, [(b, bits at 1/2, at 2^-20, at 2^-20 with uniform directions)]')
for name, n, J, bs in (
    ('supply, n = 128', 128, 27, (30, 24)),
    ('registrar, n = 2^16', 2**16, 29, (30, 24)),
    ('blocks as ticks, n = 2^15', 2**15, 29, (33, 40, 50)),
):
    for cap in (9600, 19200):
        for B in (None, 56):
            print(name, cap, B, [row(b, n, cap, J, B) for b in bs])
# cohorts of one: 24 grinding bits at the evaluation round, 20 at the last round, 10 elsewhere
ex = 2**-20 * 2**-101.4 + 2**-10 * 2 * (2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)
print('cohorts of one, rounds counted apart', row(24, 1, 4800, 27, None, ex))
print('cohorts of one, cheapest header for all rounds', row(10, 1, 4800, 27, None))
print('supply beside cohorts of one', [row(b, 128, 19200, 27, 56, ex) for b in (30, 24)])
