# Security bits when a line ends at g agreeing votes and values are not bounded.
# b grinding bits, n places a round, 2^N logged steps, 2^Nc steps a label, B bytes a hash value.
from math import log2, comb

W = 255.0
k1 = 64


def kap(T):
    return 2 ** (T - 120) + 2 ** (2 * T - 249) + 2 ** (2 * T - 255)  # error of the final proof (Section 2)


# Sum of the round errors of the merge proof (blind-log-rewinding.md, Section 5). The last round of the worst type
# dominates; ../blind-log-rewinding/bits/node_sizes.py computes its 2^-101.4. Each of the six middle rounds
# adds a polynomial's degree over 2^128, once for each of two slots.
se = 2**-101.4 + 2 * (2**-126.4 + 2**-119.7 + 2**-118.9 + 2**-119.4 + 2**-126 + 2**-116.1)


def err(T, b, n, N, Nc, g, B=None, Kb=256, k2=378):
    n0 = (k1 + 1) * (k2 + 1) - 1
    Q = 2 ** (T - b) * n
    t = 2 ** (T - W)
    X = g * n0 * Q
    U = 2 * 2 ** (N - Nc) if N > Nc else 1
    e = Q * se + (U + (8 + 65280) * Q) * t
    y = (1 + 40 * 2**Nc) * t
    a = (g + 2) / (2 * g + 2)
    c = (2 ** (g / 2 - 1) * comb(2 * g - 1, g)) ** (1 / (g + 1))
    r = Q / 2**Kb
    Z = n0 * (comb(g + 1, 2) * r + (2 * 2**N * r) ** 0.5 + c * 2 ** (N * a) * r ** (1 - a))
    d = 2 * y * X if B is None else max(2 * y * X, e + Z)
    return (
        kap(T)
        + 1.5 * 2 ** (2 * T - 256)
        + d
        + 2 * (e + y * X + Z)
        + (0 if B is None else (2 + 4 * X) * 2 ** (T - (4 * B - 1)))
    )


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
print('setting, g, [(b, bits at 1/2, bits at 2^-20)]')
for name, N, Nc in (
    ('one label, ten years', N10, N10),
    ('one label, 2^32 blocks', NH, NH),
    ('labels, 2^32 blocks', NH, ep),
):
    for g in (2, 3, 4, 8):
        print(
            name,
            g,
            [
                (b, solve(lambda T: err(T, b, 64, N, Nc, g), 0.5), solve(lambda T: err(T, b, 64, N, Nc, g), 2**-20))
                for b in (30, 24)
            ],
        )
print(
    '(g, log2 error) at T = 2^68.2 (honest grinding of 2^32 blocks)',
    [(g, round(log2(err(68.2, 30, 64, NH, ep, g)), 2)) for g in (2, 4, 8)],
)
print(
    'supply, n = 128, cap 19200, 56-byte values: (g, b, bits at 2^-20)',
    [(g, b, solve(lambda T: err(T, b, 128, NH + 2, ep + 2, g, 56), 2**-20)) for g in (3, 4) for b in (30, 24)],
)
