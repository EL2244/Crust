# last_level.py: an estimate of the tuned proofs if their last level were the polynomial-multiplier test (Theorem 1 of its
# page, with powers, Q = 2^64, 140 bits a round). The upper levels, and the last level's grinding and encoded bytes, are kept.
import os, sys
from math import lgamma, log, log2

sys.path.append(os.path.dirname(os.path.abspath(__file__)) + '/../../../sets/pruned-epoch-nonspend')
from round_errors import lv

X = 140
cd = lambda a, b: -(-a // b)
lg = lambda x: (x - 1).bit_length()
lb = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
# bytes of t openings: a column, a path in a tree of ternary steps, and a share of the top
opened = lambda w, t, d: t * (8 * w + 32 * (4 * (d // 3) + max(0, d % 3 - 1)) + 32 * (2 if d % 3 else 1))
# bytes and calls of a last level as built; a sumcheck round takes 48 bytes and one call
fold = lambda w, k, t, d: (opened(w, t, d) + 24 * k + 48 * 4 + 24, lv(w, t, d) + cd(3 * k + 1, 8) + 5)


def seeds(w, t, d, N, H, rho, rounds):
    by = opened(w, t, d) + 8 * N + 24 * H + 48 * rounds + 24
    return by, lv(w, t, d) + cd(N + 1, 8) + cd(3 * H, 8) + cd(rho, 4) + rounds + 1


def tested(cells, room, g):
    "the last level with the fewest calls for this many cells, within the encoded bytes"
    o = []
    for k in (128, 256, 512, 1024, 2048):
        w = cd(cells, k)
        for d in range(10, 18):
            for t in range(8, 40):
                n = t << d
                A = int(n * 2 ** ((g - X - 0.002) / t)) + 1
                if 8 * n * w > room:
                    break
                ok = lambda rho: rho * (log2(w) - 64) + lb(n, k + 2 * rho - 1) - lb(A - rho, k + rho - 1) <= -X
                rho = next((x for x in range(2, (A - k) // 3 + 2) if ok(x)), 0)
                for mu in (8, 16, 32, 64) if rho else ():
                    N, G, H, rounds = k + rho - 1, k + 2 * mu, k // mu, lg(mu) + lg(w)
                    if G + rho - 1 <= A:
                        by = opened(w, t, d) + 8 * N + 8 * G + 24 * H + 48 * rounds
                        c = lv(w, t, d) + cd(N, 8) + cd(G + 1, 8) + cd(3 * H, 8) + cd(rho, 4) + rounds + 1
                        o.append((by, c, f'k {k} w {w} t {t} n {n} g {g} rho {rho} A {A} mu {mu}'))
    return min(o, key=lambda x: (x[1], x[0]))


# the count of bytes reproduces the difference between the two measured proofs by folds at 4,096 rows
a = opened(64, 44, 15) + opened(39, 32, 14) + opened(48, 24, 13) + 24 * 128
b = opened(32, 43, 16) + opened(39, 34, 14) + opened(48, 26, 13) + 24 * 256
print('openings and clear rows of the two proofs by folds differ by', a - b, 'bytes; measured', 130024 - 126040)
# rows; for each proof its measured bytes and calls (calls.out), its last level as built, and that level's w, k, n, grinding
for rows, *pair in (
    (
        4096,
        (126040, 2152, fold(48, 256, 26, 13), 48, 256, 26 << 13, 14),
        (106288, 1841, seeds(56, 28, 14, 1079, 64, 8, 10), 56, 1024, 28 << 14, 19),
    ),
    (
        16384,
        (146512, 2482, fold(48, 512, 24, 15), 48, 512, 24 << 15, 14),
        (128896, 2216, seeds(54, 26, 16, 2151, 64, 8, 11), 54, 2048, 26 << 16, 17),
    ),
):
    r = []
    for name, (by, c, (b0, c0), w, k, n, g) in zip(('folds', 'seeds'), pair):
        b1, c1, shape = tested(w * k, 8 * n * w, g)
        r.append((by, c, by - b0 + b1, c - c0 + c1))
        print(
            rows, name, 'last level', b0, 'B', c0, 'calls; tested', b1, 'B', c1, 'calls |', shape, '| proof', *r[-1][2:]
        )
    s = [100 * (1 - y / x) for x, y in zip(*r)]
    print(rows, 'seeds save, as built: bytes %.1f%% calls %.1f%%; with the test: bytes %.1f%% calls %.1f%%' % tuple(s))
