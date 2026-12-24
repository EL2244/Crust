"""What one attempt with band opening shows, on toys with all draws enumerated (proofs/band-opening.md, steps 1 and 2 of Lemma 3).

Run: python3 band_small_views.py     (about three minutes)
A toy has a prime q = 4 gamma2 + 1, n coefficients of y and one of w = A y, the factor 2 in place of 8 and 16, beta = 1, v0 = gamma2 - 1 and y0 = gamma2.
The challenge is 1 or -1, by each of the four functions of w1. The value t0 is public and drawn apart from the key. There is no ring, hash or signature.
The gap is the sum of |real - simulated| over the views that do not stop, and apart over those that do, so the two add to at most 2. It is counted in integers, and the largest over the four functions is printed.
The bound is that of step 2 by squares, with all frequencies in one class. The ratio of step 1 is compared on each opened view.
"""
import sys
from itertools import product
from math import sqrt
import numpy as np
from numba import njit


@njit
def views(q, W, Wp, cap, A, s1, s2, t0, o, w1, c, hits, uniform, digit, every, short):
    """All draws with this w1 and c. Gives q times the number of draws times the gap, on opened and on stopped views, the simulated weight of each band, and the views off the ratio."""
    n, g2, half = len(A), (q - 1) // 4, (q + 1) // 2
    v0, B, e = g2 - 1, g2 - 2, c * t0
    lo, hi = max(o + 2, 2 * (v0 - B) - w1), min(o + q - 2, 2 * (v0 + B + 1) - w1)
    cut = 2 * (g2 - e + 1 + v0) - w1 if e > 0 else 2 * (-g2 - e - (w1 == 0) + 1 + v0) - w1
    J = np.zeros(q, np.int64)
    for z in range(q):
        J[z] = every or z - 2 * (Wp - 1) < lo or z >= hi or (e != 0 and lo < cut < hi and z - 2 * (Wp - 1) < cut <= z)
    first, shown = np.zeros(q + 1, np.int64), np.zeros(2 * q * Wp, np.int64)      # for each w, the places (psi', m' if it is in the band) that its draws of u and m' give
    for w in range(q):
        first[w + 1] = first[w]
        for u in range(2):
            x = (2 * (w + v0) + u * digit) % q
            if (u * digit - (x - q if x >= o + q else x)) % 2 == w1:
                for m in range(Wp):
                    z = (x - 2 * c * s2 + 2 * m) % q
                    shown[first[w + 1]] = z * Wp + m * J[z]
                    first[w + 1] += 1
    omega = np.zeros(q * Wp, np.int64)      # the value Omega of step 1
    for z in range(q):
        for m in range(Wp):
            X = (z - 2 * m + 2 * c * s2 - o) % q + o if J[z] else z + 2 * c * s2
            omega[z * Wp + m] = ((X - (X + w1) % 2) * half - v0) % q
    U, gap, stop, off, weight = q if uniform else 1, 0, 0, 0, np.zeros(2 << n, np.int64)
    t, ended, touched = np.zeros(q * Wp, np.int64), np.zeros(q, np.int64), np.zeros(q * Wp, np.int64)
    psi, order, part = np.zeros(n, np.int64), np.zeros(n, np.int64), np.zeros((n, W), np.int64)
    digits, mod, place = np.zeros((W ** n, n), np.int64), np.arange(n * q) % q, np.arange(q * Wp) // Wp
    for a in range(W ** n):
        for i in range(n):
            digits[a, i] = a // W ** i % W
    for at in range(q ** n):
        I = k = 0
        for i in range(n):
            psi[i] = at // q ** i % q
            if every or (psi[i] < 2 + 2 * (W - 1) and not short) or psi[i] >= q - 2:
                I, order[k], k = I | 1 << i, i, k + 1
            for m in range(W):
                part[i, m] = A[i] * ((psi[i] - 2 * c * s1[i] - 2 * m) % q // 2 - g2) % q      # the term of y_i in A y
        j = k
        for i in range(n):
            if not I >> i & 1:
                order[j], j = i, j + 1
        room, full = n + 1 if every else cap - k, W ** (n - k) * U      # a view opens if J[z] <= room
        for key in range(W ** k):
            base, used = 0, 0
            for i in range(k):
                base += part[order[i], digits[key, i]]
            for rest in range(W ** (n - k)):
                w = base
                for i in range(k, n):
                    w += part[order[i], digits[rest, i - k]]
                for p in range(0 if uniform else first[mod[w]], first[q] if uniform else first[mod[w] + 1]):
                    v = shown[p]
                    if J[place[v]] > room:
                        ended[place[v]] += 1
                    else:
                        touched[used], used = v, used + (t[v] == 0)
                        t[v] += 1
            if len(hits) > 1 and room >= 0:
                b = base
                for i in range(k, n):
                    b += A[order[i]] * (psi[order[i]] // 2 - c * s1[order[i]] - g2)
                for z in range(q):
                    for m in range((Wp if J[z] else 1) if J[z] <= room else 0):
                        off += t[z * Wp + m] != hits[I | J[z] << n, (b - omega[z * Wp + m]) % q]
            for p in range(used):      # |a| = 2 max(a, 0) - a, and views that no draw gives have a < 0
                v = touched[p]
                gap += 2 * max(q * t[v] - full * (1 if J[place[v]] else Wp), 0) - q * t[v]
                t[v] = 0
        for z in range(q):
            if J[z] > room:
                stop += abs(q * ended[z] - W ** n * Wp * U)
                ended[z] = 0
            else:
                gap += W ** n * Wp * U
                weight[I | J[z] << n] += 1
    return gap, stop, weight, off


def shut(q, W, Wp, A):
    """For each band, how many values of the shut masks give each value of A m - m'."""
    n = len(A)
    hits = np.zeros((2 << n, q), np.int64)
    for band in range(2 << n):
        for m in product(*(range(1 if band >> i & 1 else W) for i in range(n)), range(1 if band >> n else Wp)):
            hits[band, (A @ m[:n] - m[n]) % q] += 1
    return hits


def gaps(toy, hits=np.zeros((1, 1), np.int64), uniform=False, digit=1, every=False, short=False):
    """The largest gaps on opened and on stopped views, the largest bound, whether each gap keeps its bound, the views off the ratio, and the least share of attempts that do not stop."""
    q, W, Wp, cap, A = toy[:5]
    one = {(w1, c): views(*toy, w1, c, hits, uniform, digit, every, short) for w1 in (0, 1) for c in (1, -1)}
    draws, square = q ** (len(A) + 1) * W ** len(A) * 2 * Wp * (q if uniform else 1), ((q * hits / hits.sum(1, keepdims=True).clip(1) - 1) ** 2).mean(1)
    out = []
    for c0, c1 in product((1, -1), repeat=2):
        a, b = one[0, c0], one[1, c1]
        out.append(((a[0] + b[0]) / draws, (a[1] + b[1]) / draws, sum(sqrt(p / (2 * q ** (len(A) + 1)) * s) for p, s in zip(a[2] + b[2], square))))
    return (*map(max, zip(*out)), all(g <= bound for g, _, bound in out), sum(x[3] for x in one.values()), sum(min(one[w1, c][2].sum() for c in (1, -1)) for w1 in (0, 1)) / (2 * q ** (len(A) + 1)))


rng, good = np.random.default_rng(1), True
for q, n, W, Wp, cap, whole in ((17, 3, 3, 2, 1, True), (61, 2, 8, 4, 1, True), (97, 2, 12, 6, 1, True), (61, 3, 8, 4, 1, False)):
    for o in (0, -1):
        A, s1 = rng.integers(1, q, n), np.append(1, rng.integers(-1, 2, n - 1))
        toy = (q, W, Wp, cap, A, s1, int(rng.choice([-1, 1])), int(rng.choice([-1, 1]) * rng.integers(2, q // 8 + 1)), o)
        hits = shut(q, W, Wp, A)
        true, every, short = gaps(toy, hits), gaps(toy, every=True), gaps(toy, hits, short=True)
        ok = true[3] and true[4] == 0 and short[4] > 0 and every[0] > 1.5
        text = "at least %.2f of attempts go on; gap of the circuit %.3f, bound %.3f, stopped views %.3f, views off the ratio %d (%d with no band at the low end of psi); all masks open %.3f" % (true[5], true[0], true[2], true[1], true[4], short[4], every[0])
        if whole:
            flat, bare, both = gaps(toy, uniform=True), gaps(toy, uniform=True, digit=0), gaps(toy, uniform=True, every=True)
            ok = ok and flat[0] == flat[1] == both[0] == 0 and bare[0] > true[5] / 2
            text += "; with w uniform %g, stopped views %g, with no digit u %.3f, stopped views %.3f, with all masks open %g" % (flat[0], flat[1], bare[0], bare[1], both[0])
        good &= ok
        print("%s q %d, n %d, widths %d and %d, cap %d, offset %d: %s" % ("ok  " if ok else "FAIL", q, n, W, Wp, cap, o, text), flush=True)
sys.exit(0 if good else 1)
