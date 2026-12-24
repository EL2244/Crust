# A local search for inputs to Lemma 13 that need a constant above 2 ln 2, and the constant of the general case.
import math
import numpy as np

rng = np.random.default_rng(1)

# The continuous form of the lemma: w and p are step functions on cells of geometric width,
# and KERNEL[a, b] is the integral of 1/(x + y) over cell a times cell b.
edges = np.concatenate([[0], np.geomspace(1e-3, 1e3, 49)])
widths = np.diff(edges)
middles = (edges[1:] + edges[:-1]) / 2
sums = edges[:, None] + edges[None, :]
primitive = np.where(sums > 0, sums * np.log(np.maximum(sums, 1e-300)), 0)
KERNEL = primitive[1:, 1:] - primitive[1:, :-1] - primitive[:-1, 1:] + primitive[:-1, :-1]


def ratio(w, p):
    """The left side of Lemma 13 over sqrt(|w| |p|)."""
    return (np.minimum(1, np.outer(w, p)) * KERNEL).sum() / math.sqrt((w @ widths) * (p @ widths))


def climb(steps=6000):
    """Start from truncated power laws, change one of them on a run of cells, and keep what raises the ratio."""
    slope, cut = rng.uniform(0, 1.2), rng.uniform(1, 300)
    w = middles**-slope * (middles < cut)
    p = middles**-rng.uniform(0, 1.2) * (middles < rng.uniform(1, 300))
    value = ratio(w, p)
    for _ in range(steps):
        w2, p2 = w.copy(), p.copy()
        target = w2 if rng.random() < .5 else p2
        a = rng.integers(len(widths))
        b = a + 1 + rng.integers(len(widths) - a) if rng.random() < .5 else a + 1
        move = rng.random()
        if move < .6:
            target[a:b] *= math.exp(rng.normal() * rng.choice([.02, .2, 1]))
        elif move < .8:
            target[a:b] = 0
        else:
            target[a:b] = target[max(a - 1, 0)]
        if w2.sum() == 0 or p2.sum() == 0:
            continue
        new = ratio(w2, p2)
        if new > value:
            w, p, value = w2, p2, new
    return value


def factor(u):
    """The integral of e^(L/2) over nu, when the chord in the proof of Lemma 13 ends at u in place of 2."""
    slope = (1 - math.exp(-u)) / u
    return (slope - math.exp(-u)) * math.exp(u / 2) + 2 * math.exp(-u / 2)


print('largest ratio found %.6f, against 2 ln 2 = %.6f' % (max(climb() for _ in range(40)), 2 * math.log(2)))
best, at = min((factor(u / 100), u / 100) for u in range(50, 400))
print('best end of the chord %.2f: factor %.5f (cosh 1 = %.5f), K = %.4f, 1/K^2 = %.4f'
      % (at, best, math.cosh(1), 2 * math.log(2) * best, 1 / (2 * math.log(2) * best)**2))
