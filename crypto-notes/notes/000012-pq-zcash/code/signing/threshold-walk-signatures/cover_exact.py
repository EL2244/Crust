"""Exact cover probability with three layer classes at (h, w, g) = (2, 6, 12), L = 96, by a dynamic program on sampled keys."""

import numpy as np, math

rng = np.random.default_rng(1)
w = 6
l = 93
W = 4**w


def inst(r):
    s = rng.integers(0, 4, (r, l))
    win = np.zeros(r, dtype=np.int64)
    out = []
    wins = [win.copy()]
    for i in range(l):
        win = ((win << 2) | s[:, i]) & (W - 1)
        wins.append(win.copy())
    for z in range(3):
        v = np.zeros(W)
        v[0] = 1.0
        lg = 0.0
        for i in range(0, l + 1):
            if i > 0:
                u = v.reshape(4, W // 4).sum(0) / 4
                v = np.repeat(u, 4)
            if i % 3 == z:
                m = np.zeros(W)
                m[wins[i]] = 1
                v = v * m
                t = v.sum()
                lg += math.log2(t)
                v /= t
        out.append(lg)
    return out


def tot(o):
    return math.log2(sum(2.0 ** (x + 150) for x in o)) - 150


for r in (128, 150, 175, 200, 225, 256):
    a = np.array([tot(inst(r)) for _ in range(300)])
    print(
        r,
        'mean-of-p bits',
        -(math.log2(np.mean(2.0 ** (a + 150))) - 150) + 12 + 4,
        'median',
        -np.median(a) + 16,
        'sd',
        a.std(),
        'min',
        -a.max() + 16,
        flush=True,
    )
for q in (2048, 4096):
    ks = []
    for k in range(150):
        rs = rng.multinomial(q, [1 / 16] * 16)
        ks.append(math.log2(sum(2.0 ** (tot(inst(r)) + 150) for r in rs) / 16) - 150 - 12)
    ks = -np.array(ks)
    print(
        q,
        len(ks),
        'keys: mean-of-p',
        -(math.log2(np.mean(2.0 ** (-ks + 150))) - 150),
        'median',
        np.median(ks),
        'min',
        ks.min(),
        'max',
        ks.max(),
        flush=True,
    )
