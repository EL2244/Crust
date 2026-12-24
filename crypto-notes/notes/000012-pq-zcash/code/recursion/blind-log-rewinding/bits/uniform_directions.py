# Security bits with uniform directions (ptr = 0) and with pointers read first (ptr = 1).
# b grinding bits, n places a round, 2^N logged steps, 2^Nc steps a label, B bytes a hash value.
from math import log2, lgamma, log

W = 255.0
k1 = 64
k2 = 378
l1, l2, l3 = 2 * k1, 2 * k2, 9 * k1 * k2 // 8
nl = l1 + l2 + l3
L = 2**18


def over(l, m, L):
    k = 2 * l
    return (lgamma(k + 2 * m) - lgamma(k)) / log(2) + 2 * m * log2(1.1 / 0.9 / L) - lgamma(2 * m + 1) / log(2)


def overrun(L):
    return sum(2 ** over(*a, L) for a in ((l1, 4), (l2, 4), (l3, 8)))


print('log2 lines', log2(nl), 'log2 overrun', log2(overrun(L)))


def kap(T):
    return 2 ** (T - 120) + 2 ** (2 * T - 249) + 2 ** (2 * T - 255)  # error of the final proof (Section 2)


# Sum of the round errors (Section 5): the worst last-round error of node_sizes.py, plus the errors of rounds 2 to 7
# for each of two slots. Each of those is the degree of the round's check over the field size, about 2^128.
se = 2**-101.4 + 2 * (2**-126.4 + 2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)


def err(T, b, n, N, Nc, ptr, B=None, tgt=0.5, extra=0, L=L, delta=None):
    o = overrun(L)
    Q = 2 ** (T - b) * n
    t = 2 ** (T - W)
    X = 2 * nl * Q
    e = Q * se + extra * 2**T + (1 + (8 + 65280) * Q) * t
    U = 2 * 2 ** (N - Nc) if N > Nc else 1
    base = kap(T) + 1.5 * 2 ** (2 * T - 256) + 2 * e + 2 * U * t
    best = 9
    for nu in [x / 4 for x in range(160, 400)]:
        Z = nl * Q * 2 ** (2 * nu - 256)
        E = 2 * 2 ** (N - nu)
        if not ptr:
            y = (1 + 40 * 2**Nc) * t
            if B is None:
                v = base + 4 * y * X + 2 * Z + 13 * E
            else:
                d = max(2 * y * X, e + Z)
                v = base + d + 2 * y * X + 2 * Z + 13 * E + (2 + 4 * X) * 2 ** (T - (4 * B - 1))
        else:
            y = (1 + L + 40 * (2**Nc + 2 * L)) * t
            f = 4 * y * 32 * Q + 3 * Z + 71 * E + 2 * 2**N * o
            if B is None:
                d = delta or (X * t) ** 0.5
                v = base + f + d + X * t / d
            else:
                v = min(
                    base + f + d + X * t / d + (2 + X + X * (2 * e + 2 * U * t + f) / d) * 2 ** (T - (4 * B - 1))
                    for d in [tgt / 2 ** (i / 2) for i in range(1, 24)]
                )
        best = min(best, v)
    return best


def solve(f, tgt):
    lo, hi = 30.0, 126.0
    for _ in range(22):
        m = (lo + hi) / 2
        if f(m) <= tgt:
            lo = m
        else:
            hi = m
    return int(lo * 100) / 100


N10 = log2(10 * 365.25 * 86400 * 64)
NH = 32 + log2(4800)
ep = log2(2 * 4096 * 4800)
print(
    'log2 error at T = 2^68.2 (honest grinding of 2^32 blocks), uniform:', round(log2(err(68.2, 30, 64, NH, ep, 0)), 1)
)
print('n, setting, [(b, bits at 1/2, bits at 2^-20)]')
for n, sh in ((64, 0), (128, 1)):
    for name, N, Nc, p in (
        ('uniform, one label, ten years', N10, N10, 0),
        ('uniform, one label, 2^32 blocks', NH, NH, 0),
        ('uniform, labels, 2^32 blocks', NH, ep, 0),
        ('pointers, one label, ten years', N10, N10, 1),
        ('pointers, one label, 2^32 blocks', NH, NH, 1),
        ('pointers, labels, 2^32 blocks', NH, ep, 1),
    ):
        print(
            n,
            name,
            [
                (
                    b,
                    solve(lambda T: err(T, b, n, N + sh, Nc + sh, p), 0.5),
                    solve(lambda T: err(T, b, n, N + sh, Nc + sh, p), 2**-20),
                )
                for b in (30, 26, 24)
            ],
        )
print('setting, b, [(bytes a value, bits at 1/2)], labels, 2^32 blocks')
for name, N, Nc, p in (('uniform', NH, ep, 0), ('pointers', NH, ep, 1)):
    for b in (30, 24):
        print(name, b, [(B, solve(lambda T: err(T, b, 64, N, Nc, p, B), 0.5)) for B in (32, 54, 56, 58, 60, 62)])
# cohorts of one: 24 grinding bits at the evaluation round, 20 at the last round, 10 elsewhere
ex = 2**-20 * 2**-101.4 + 2**-10 * 2 * (2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)
print('pointers, cohorts of one, bits at 1/2', solve(lambda T: err(T, 24, 1, NH, ep, 1, extra=ex), 0.5))
print(
    'pointers, b = 26, 2^14 steps a block, bits at 1/2 with labels and with one:',
    [solve(lambda T: err(T, 26, 64, 46, Nc, 1), 0.5) for Nc in (27, 46)],
)
print('pointers, labels, 2^32 blocks: log2 L, log2 2No, log2 error at T = 2^68.2, bits at 1/2')
for lg in (18, 19):
    print(
        lg,
        round(1 + NH + log2(overrun(2**lg)), 1),
        round(log2(err(68.2, 30, 64, NH, ep, 1, L=2**lg)), 1),
        solve(lambda T: err(T, 30, 64, NH, ep, 1, L=2**lg), 0.5),
    )
print('the same at L = 2^18: log2 delta, bits at 1/2, log2 mean time of Ext, T X_1 (1 + eps* / delta)')
for delta in (None, 2**-5):
    T = solve(lambda T: err(T, 30, 64, NH, ep, 1, delta=delta), 0.5)
    X, t = 2 * nl * 2 ** (T - 30) * 64, 2 ** (T - W)
    d = delta or (X * t) ** 0.5
    star = err(T, 30, 64, NH, ep, 1, delta=d) - kap(T) - 1.5 * 2 ** (2 * T - 256) - d - X * t / d
    print(round(log2(d), 1), T, round(T + log2(X * (1 + star / d)), 1))
