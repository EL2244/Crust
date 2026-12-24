"""Part of certificates_cheaper_inputs.py: late falls against the check with a fold and cross terms, in a model with no messages.

One claim <K, Y> + W = g on one slot, one fold of four chunks with kept values at degree D_w, cross terms and the last lists. A field of 32,003 elements stands for the field of six values.
The 77,520 sets of late falls among 21 helpers outnumber these elements, so some set passes in most batches.
"""
import itertools

import numpy as np

from _cert_cheap_wide import forms

P = 32003


def inv(a): return pow(int(a) % P, -1, P)


def lag(src, x):
    out = []
    for y in src:
        num = den = 1
        for z in src:
            if z != y:
                num, den = num * (x - z) % P, den * (y - z) % P
        out.append(num * inv(den) % P)
    return np.array(out, np.int64)


def through(src, v, dst): return np.array([int((lag(src, x) * v % P).sum() % P) for x in dst], np.int64)
def fits(xs, v, deg): return bool((through(xs[:deg + 1], v[:deg + 1], xs) == v % P).all())


def batch(r, n, f, tested, false):
    """Helper 1 is corrupt and deals its part off degree. The coordinator picks f - 1 more falls after it has read the lists."""
    xs, Dw = list(range(1, n + 1)), n - 1 - f
    poly = lambda deg: sum(int(c) * np.array([pow(x, i, P) for x in xs]) % P for i, c in enumerate(r.integers(0, P, deg + 1))) % P
    cover, L0 = lambda: poly(n - 2) * np.array(xs) % P, lag(xs, 0)
    slot, at0 = lambda v: int((L0 * (v % P) % P).sum() % P), lambda v, deg: int(through(xs[:deg + 1], v[:deg + 1], [0])[0])
    K, Y, W = [poly(f) for _ in range(4)], [poly(Dw) for _ in range(4)], poly(Dw)
    Ks, Ys, W1, W2 = poly(f), poly(Dw), poly(Dw), poly(Dw)
    deal = [r.integers(0, P, n) if false else poly(Dw)] + [poly(Dw) for _ in xs[1:]]
    out = [sum(pow(i + 1, o, P) * deal[i] % P for i in range(n)) % P for o in range(6)]
    sets = np.array(list(itertools.combinations(range(1, n), f - 1)))
    if tested and not all(fits(xs[1:], (poly(Dw) + sum(int(c) * o % P for c, o in zip(r.integers(0, P, 6), out)))[1:] % P, Dw) for _ in range(4)):
        sets = sets[r.integers(0, len(sets), 1)]          # the test passes only if these helpers fall now, before the coins
    g, gam = (slot(sum(k * y % P for k, y in zip(K, Y)) + W - cover()) + false) % P, r.integers(1, P)
    Y, W, g = [gam * y % P for y in Y], gam * W % P, gam * g % P
    at = lambda V, e: sum(int(l) * v % P for l, v in zip(lag([1, 2, 3, 4], e), V)) % P
    kept = {e: (slot(at(K, e) * at(Y, e) % P - x - cover()) + x) % P for e, x in zip((1, 2, 3, 5, 6, 7), out)}
    kept[4] = (g - W - kept[1] - kept[2] - kept[3]) % P
    rho = int(r.integers(8, P))
    k1, y1, Wn = at(K, rho), at(Y, rho), -sum(int(l) * kept[e] % P for l, e in zip(lag(list(range(1, 8)), rho), range(1, 8))) % P
    c1, c2, z = slot(Ks * y1 % P + k1 * Ys % P + W1 - cover()), slot(Ks * Ys % P + W2 - cover()), int(r.integers(1, P))
    Kh, Yh, Wh = (k1 + z * Ks) % P, (y1 + z * Ys) % P, (Wn + z * W1 + z * z % P * W2) % P
    want = (z * c1 + z * z % P * c2 - at0(Kh, f) * at0(Yh, Dw)) % P
    M = np.array([[(x - c) * inv(-c) % P for x in xs] for c in xs], np.int64)
    w = np.tile(L0 * Wh % P * M[0] % P, (len(sets), 1))
    for t in range(f - 1):
        w = w * M[sets[:, t]] % P
    hit = np.nonzero(w.sum(1) % P == want)[0]
    if not len(hit):
        return False
    left = [x for i, x in enumerate(xs) if i and i not in sets[hit[0]]]
    new = through(left, Wh[[a - 1 for a in left]], xs)
    return all(new[a - 1] == Wh[a - 1] for a in left) and fits(xs, Kh, f) and fits(xs, Yh, Dw) and fits(xs, new, Dw) and at0(new, Dw) == want


def late_falls(net): return any([batch(net.rng, 21, 8, forms(net, "sharings of the check in the test of degree"), True) for _ in range(3)])
def true_claim(net): return batch(net.rng, 21, 8, True, False)
