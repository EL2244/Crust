# Security bits of the extraction bound with unit directions: largest log2 T (Q = n T / 2^b) at error 1/2 and 2^-20.
# b grinding bits, n places a round, 2^N logged steps, 2^Nc steps a label, B bytes a hash value.
from math import log2

W = 255.0
k1 = 64
k2 = 378
n0 = (k1 + 1) * (k2 + 1) - 1


def kap(T):
    return 2 ** (T - 120) + 2 ** (2 * T - 249) + 2 ** (2 * T - 255)  # error of the final proof (Section 2)


# Sum of the round errors (Section 5): the worst last-round error of node_sizes.py, plus the errors of rounds 2 to 7
# for each of two slots. Each of those is the degree of the round's check over the field size, about 2^128.
se = 2**-101.4 + 2 * (2**-126.4 + 2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)


def err(T, b, n, N, Nc, B=None, parts=False):
    Q = 2 ** (T - b) * n
    t = 2 ** (T - W)
    X = 2 * n0 * Q
    U = 2 * 2 ** (N - Nc) if N > Nc else 1
    e = Q * se + (U + (8 + 65280) * Q) * t
    y = (1 + 40 * 2**Nc) * t
    best = (9, 0)
    for nu in [x / 4 for x in range(160, 400)]:
        Z = n0 * Q * 2 ** (2 * nu - 256)
        E = 2 * 2 ** (N - nu)
        d = 2 * y * X if B is None else max(2 * y * X, e + Z)
        v = (
            kap(T)
            + 1.5 * 2 ** (2 * T - 256)
            + d
            + 2 * (e + y * X + Z)
            + n0 * E
            + (0 if B is None else (2 + 4 * X) * 2 ** (T - (4 * B - 1)))
        )
        best = min(best, (v, nu))
    return (best, 4 * y * X) if parts else best[0]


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
print('log2 n0, ((error, log2 nu), last term) at T = 2^114.8:', log2(n0), err(114.8, 30, 64, NH, ep, parts=True))
print('log2 error at T = 2^68.2 (honest grinding of 2^32 blocks):', round(log2(err(68.2, 30, 64, NH, ep)), 1))
print('n, setting, [(b, bits at 1/2, bits at 2^-20)]')
for n, sh in ((64, 0), (128, 1)):
    for name, N, Nc in (
        ('one label, ten years', N10, N10),
        ('one label, 2^32 blocks', NH, NH),
        ('labels, ten years', N10, ep),
        ('labels, 2^32 blocks', NH, ep),
    ):
        print(
            n,
            name,
            [
                (
                    b,
                    solve(lambda T: err(T, b, n, N + sh, Nc + sh), 0.5),
                    solve(lambda T: err(T, b, n, N + sh, Nc + sh), 2**-20),
                )
                for b in (30, 26, 24)
            ],
        )
print('b, [(bytes a value, bits at 1/2)], labels, 2^32 blocks')
for b in (30, 24):
    print(b, [(B, solve(lambda T: err(T, b, 64, NH, ep, B), 0.5)) for B in (32, 54, 56, 58, 60)])
print(
    'b = 26, 2^14 steps a block, bits at 1/2 with labels and with one:',
    [solve(lambda T: err(T, 26, 64, 46, Nc), 0.5) for Nc in (27, 46)],
)
