# The wallet proof of set W, on the polynomial-multiplier test (A >= k + 3m, degree 37; 29 in the last line), first as
# it is and then with the layout of set A: tops, m_3 at its exact size, k_0 = 1,620 or 1,625, and optionally subsets of
# strata.
# Each tuple is (bytes, mu, t, A, m, hash calls, committed words of the block proof), at K = 128, 256, 512 epochs.
# "classical cut" has the looser errors that the classical bound allows, and no encrypted witness.
# "small witness" is the witness of six blocks in Section 7 of random-modulus-rows.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from payment_proof import *


def seeded(bl, ct, mu, t, l, st, k0, nb=64, po=1088, E1=119.46, E6=113.2, E7=110.95, d=37, m3=None):
    k = k0 * mu
    A = int(l * P(-(E7 + 1e-4) / t)) + 1
    f = lambda m: (m + 1) * (32 - lg(d + 1)) - lC(l, k + 2 * m + 1) + lC(A - m - 1, k + m)
    top = (A - k) // 3
    m = next((m for m in range(1, top + 1) if A - m - 1 >= k + m and f(m) >= E1), None)
    if m is None or A < k + 128 * mu + m or 128 - lg(k0 + 16 * m) < E6 - 0.005:
        return None
    pl = sum(bl)
    wide = ceil(128 * 17 / (16 * (mu - 1)))
    Mc = ceil(pl * 16 / mu)
    ms = [64, 32, m3 or 4 * len(bl) + 1]
    lv = ceil(lg(l / st))
    msg = (
        [32 + po + ct + nb * st, 4 * (k + m)]
        + [16 * (5 * x - 4) for x in ms]
        + [16 * k0 + 16 * sum(x - 1 for x in ms), 2 * (k + 128 * mu)]
    )
    c0 = 32 + 2 * (wide + 4)
    col = c0 + 2 * Mc
    body = sum(msg) - nb * t + 28 + t * (col + nb * lv)
    mc = sum((y + (64 if i else 0)) // 136 + 1 for i, y in enumerate(msg))
    cc = ceil(c0 / 128) + ceil(2 * Mc / 128)
    return body, mu, t, A, m, mc + t * (cc + lv) + 5, 25 * (mc + 5) + t * (ceil(col / 8) + 9 * (cc - 1) + 16 * lv) - 56


print('W', seeded([32] * 21, 17088, 8, 62, 63488, 62, 1664, m3=128))
for nm, b, ct in (('128f', 13, 17088), ('S0', 2, 18384)):
    for sub in (0, 1):
        o = []
        for K in (128, 256, 512):
            bl = [23] * (K // 32) + [32] * b
            c = []
            for mu, k0 in ((8, 1620), (4, 1625)):
                for t in range(36, 65):
                    for l, st in (
                        [(65536, 64)] if sub else [(1024 * t, t)] if mu == 8 else [(65536 // t // 8 * 8 * t, t)]
                    ):
                        x = seeded(bl, ct, mu, t, l, st, k0)
                        if x:
                            c.append(x)
            o.append(min(c))
        print(nm, 'subsets' if sub else 'one point a stratum', o)
for nm, b, ct in (('128f', 13, 17088), ('S0', 2, 18384)):
    print(
        nm,
        'classical cut',
        [
            min(
                x
                for mu, k0 in ((8, 1620), (4, 1625))
                for t in range(36, 65)
                for x in [
                    seeded(
                        [23] * (K // 32) + [32] * b, ct, mu, t, 65536, 64, k0, nb=62, po=416, E1=111, E6=111, E7=108.7
                    )
                ]
                if x and (mu == 8 or b < 5)
            )
            for K in (128, 256, 512)
        ],
    )
print(
    'small witness, six blocks',
    min(x for t in range(36, 65) for x in [seeded([32] * 6, 8000, 4, t, 65536 // t // 8 * 8 * t, t, 1664, d=29)] if x),
)
