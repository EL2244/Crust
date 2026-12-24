#!/usr/bin/env python3
# Search for tag levels of least bytes under a modelled work budget. usage: tag_shapes.py words mask(0/1) budget [bytes
# a call costs in the last layer]
import sys, itertools
from math import log2, ceil, lgamma, log, exp

# chosen relative costs of a tag query, a point, a try and a folding step; the budget counts 10^9 units. They only steer
# the search: no bound or timing depends on them
C_TAG, C_POINT, C_TRY, C_FOLD, SLACK = 42, 6, 30, 4, 1.1
lf = lambda n: lgamma(n + 1) / log(2)
LQ = 126
Jb = (
    lambda e, j, b: -b + LQ - log2(j + 1) + j * (LQ - 128) - (lf(e + 1) - lf(e + 1 - j))
)  # lg of the J term at Q = 2^126


def tries(N, S, t):
    b, r = divmod(S, t)
    return (1 - exp(-N / 2 ** (b + 1))) ** -r * (1 - exp(-N / 2**b)) ** -(t - r)


def level(K, A, t, mask, last):
    k = ceil(K / A) + mask * (t + 1)
    best = None
    for j in (12, 14, 16):
        kk = k + (j - 1) * mask * last
        cs = 2 ** ceil(log2(kk))
        c = C_TAG + C_POINT + (A + mask * last) * log2(cs) / 2
        for e in range(j, 400):
            S = ceil(132 + t * log2(kk + e - 1))
            if S > 512:
                break
            Nm = min(2 ** ((S - (Jb(e, j, 0) + 6)) / t), 2**28)  # J term <= 2^-6
            o = min(
                (
                    (m * cs * c * SLACK + C_TRY * tries(m * cs, S, t), m * cs)
                    for m in {max(1, int(Nm / cs * f / 32)) for f in range(6, 33)}
                    if m * cs <= Nm
                ),
                default=None,
            )
            if o and (best is None or o[0] + k * j * A * C_FOLD < best[0]):
                best = (o[0] + k * j * A * C_FOLD, k, kk, e, j, S, o[1])
            if e > 60 and e > 0.05 * k:
                break
    tm, k, kk, e, j, S, N = best
    return (
        tm,
        t * (128 * (A + mask * last) + ceil(log2(N))) + 27,
        k + j - 1,
        dict(
            A=A,
            k=k,
            t=t,
            e=e,
            j=j,
            S=S,
            N=N,
            bits=round(S - t * log2(kk + e - 1), 2),
            J=round(Jb(e, j, S - t * log2(N)), 1),
            tries=round(log2(tries(N, S, t)), 1),
        ),
    )


K1, mask, bud = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
pF = float(sys.argv[4]) if len(sys.argv) > 4 else 8.7
import functools

level = functools.lru_cache(None)(level)
best = None
for L in (2, 3, 4, 5):
    for As in itertools.product((3, 4, 5), repeat=L):
        p = 1
        for a in As:
            p *= a
        if not 150 < K1 / p < 700 or (mask and As[-1] > 4) or list(As) != sorted(As, reverse=True):
            continue
        for ts in itertools.product(range(6, 14), repeat=L):
            if any(not 0 <= x - y <= 2 for x, y in zip(ts, ts[1:])):
                continue
            K = K1
            T = B = 0
            d = []
            for i, (A, t) in enumerate(zip(As, ts)):
                x = level(K, A, t, mask, i == L - 1)
                T += x[0]
                B += x[1]
                K = x[2]
                d.append(x[3])
                if T > bud * 1e9:
                    break
            else:
                v = B / 8 + pF * 16 * K / 136
                if best is None or v < best[0]:
                    best = (v, B / 8, K, T / 1e9, d)
print(
    sys.argv[1:],
    'total %.0f clear %.0f end words %d (%d calls) work %.1f'
    % (best[0], best[1], best[2], ceil(16 * best[2] / 136), best[3]),
)
for x in best[4]:
    print('  ', x)
