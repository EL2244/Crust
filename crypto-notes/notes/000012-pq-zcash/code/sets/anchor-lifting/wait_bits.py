# Entropy of the anchor l given the height h: exponential blocks of mean 75 s, templates late by d seconds, anchors on a
# grid g.
import numpy as np, math

rng = np.random.default_rng(5)
N = 400000
T = np.cumsum(rng.exponential(75, N))


def H(p):
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


for d in (15, 30, 45):
    for g in (1, 8, 64):
        tot = 0
        wt = 0
        marg = {}
        for h in range(200, 12200):
            a, b = T[h - 1] - d, T[h] - d
            i = np.searchsorted(T, a)
            j = np.searchsorted(T, b)
            cut = np.concatenate([[a], T[i:j], [b]])
            w = np.diff(cut)
            lab = (np.arange(i, j + 1) - 10) // g
            m = {}
            for x, y in zip(lab, w):
                m[x] = m.get(x, 0) + y
                k = (h % g, h // g - x)
                marg[k] = marg.get(k, 0) + y
            v = np.array(list(m.values()))
            tot += (b - a) * H(v / v.sum())
            wt += b - a
        # no timestamps: H(l | h)
        hh = 0
        for r in range(g):
            v = np.array([y for (a_, x), y in marg.items() if a_ == r])
            hh += v.sum() / wt * H(v / v.sum())
        print('late', d, 'grid', g, 'H(l|h) %.2f  H(l|h, block times, lateness) %.2f' % (hh, tot / wt))
for g in (8, 64):
    print(
        'grid',
        g,
        'mean extra wait %.1f minutes; a late payment shows up to %d bits'
        % ((g - 1) / 2 * 75 / 60, math.log2(4096 / g)),
    )
