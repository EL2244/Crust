"""Counts and checks for proofs/leaks-to-keys.md: shown wraps give the key, and an open mask of Gyre shows them.

Run: python3 leaks-to-keys.py
"""
from itertools import product
from math import comb, exp, log, log2, sqrt

import numpy as np

Q, N, TAU, BETA = 8380417, 256, 49, 196
rng = np.random.default_rng(7)
checks = []


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


# 1. Counts. alpha is the signed sum of 48 of the 255 other coefficients, and its distribution reads only the counts of sizes.
def spread(counts):
    top = 48 * (len(counts) - 1)
    w = np.zeros((49, 2 * top + 1))
    w[0, top] = 1
    for a, n in enumerate(counts):
        new = np.zeros_like(w)
        for r in range(min(n, 48) + 1):
            for j in range(r + 1):
                new[r:] += comb(n, r) * comb(r, j) / 2**r * np.roll(w[:49 - r], a * (2 * j - r), axis=1)
        w = new
    return np.arange(-top, top + 1), w[48] / comb(255, 48)


def wraps(eta, k, polys):
    counts = [round(N * (1 if a == 0 else 2) / (2 * eta + 1)) for a in range(eta + 1)]
    counts[0] += N - sum(counts)
    b, size, square, rate = Q / k, 0, 0, 0
    for a in range(eta + 1):
        x, p = spread([n - (i == a) for i, n in enumerate(counts)])
        mean_size = float(p @ (abs(x + a) + abs(x - a))) / 2
        size, rate = max(size, mean_size), rate + counts[a] / N * mean_size * k / Q
        square = max(square, float(p @ ((x + a) ** 2 + (x - a) ** 2)) / 2)
    looks = lambda g1, g2: (8 * (TAU * b * g1 + TAU**2 * g2) / TAU + 2 * TAU * (b + eta)) * log(1024 * polys) / TAU
    return size, TAU * b * size + TAU**2 * square, rate, looks(size, square), looks(sqrt(49.2) * eta, 49.2 * eta**2)


print("1. counts on [-4, 4]: k, polynomials | mean size, attempts for one wrap, log2 of looks for a key with the mean number of each value, and for each key")
rows = {}
for k, polys in [(8, 5), (16, 6)]:
    size, V, rate, typical, worst = rows[k] = wraps(4, k, polys)
    print(f"   {k}, {polys} | {size:.1f}, {1 / (1 - exp(-N * polys * rate)):.0f}, {log2(typical):.2f}, {log2(worst):.2f}")
check("the mean size lies under the root of eta^2 + 48.2 rho^2", rows[16][0] <= sqrt(16 + 48.2 * 20 / 3))
fail = 2 * N * 5 * exp(-(2**26) * log(1024 * 5) / rows[8][4])
print(f"   the bound on failure at k = 8 and 2^26 looks, for each key: {fail:.4f}")
check("it lies under 0.154", fail < 0.154)


def play(k, attempts, margin=0, s=None):
    """Mean over simulated attempts on one polynomial, a stock one by default. Only places near the cut are drawn."""
    s, zone = rng.integers(-4, 5, N) if s is None else s, k * BETA
    n, total = rng.binomial(attempts * N, 2 * zone / Q), np.zeros(N)
    for start in range(0, n, 1 << 16):
        m = min(1 << 16, n - start)
        pos = np.argpartition(rng.random((m, N), dtype=np.float32), TAU, axis=1)[:, :TAU]
        sign = rng.choice(np.array([-1, 1], np.int8), (m, TAU))
        v, depth, low = (sign * s[pos]).sum(1), rng.integers(0, zone, m), rng.random(m) < 0.5
        eps = np.where(low, k * v > depth, 0) - np.where(low, 0, -k * v > depth)
        eps = eps * (depth >= k * margin)
        hit = eps != 0
        np.add.at(total, pos[hit], sign[hit] * eps[hit, None])
    return s, total * Q / k / (TAU * attempts)


s, est = play(16, 1 << 20)
err, bound = np.mean((est - s) ** 2), rows[16][1] / TAU**2 / 2**20
print(f"   2^20 attempts at k = 16: mean square error {err:.3f}, bound {bound:.3f}")
check("the error lies between half the bound and the bound", 0.5 < err / bound < 1.1)
s, est = play(8, 1 << 22, s=rng.choice([-4, 4], N))
err, bound = np.mean((est - s) ** 2), (TAU * Q / 8 * sqrt(49.2) * 4 + TAU**2 * 49.2 * 16) / TAU**2 / 2**22
print(f"   2^22 attempts at k = 8, all coefficients of size 4: mean square error {err:.3f}, bound for each key {bound:.3f}")
check("the error lies under the bound for each key", err < bound)
s, est = play(16, 1 << 20, margin=BETA)
check("control, the full margin: no wrap shows", not est.any())

# 2. Guesses.
guesses = log2(sum(comb(1280, i) * 360**i for i in range(1, 101)))
near = 16 * BETA / Q
print(f"2. wrong guesses: 2^{guesses:.0f} vectors, each short with chance 2^{768 * log2((2**20 + 1) / Q):.0f}")
print(f"   places near the cut in Gyre: {1280 * near:.2f} in the mean, {(1 + near) ** 1280:.2f} guesses, over 100 places with chance under 2^{log2(comb(1280, 101)) + 101 * log2(near):.1f}")


def times(a, b):
    """The product in Z_q[X]/(X^256 + 1)."""
    full = np.convolve(a.astype(object), b.astype(object))
    return np.array([(full[i] - (full[i + N] if i < N - 1 else 0)) % Q for i in range(N)], dtype=np.int64)


centre = lambda x: (x + Q // 2) % Q - Q // 2
A = rng.integers(0, Q, (6, 5, N))
apply = lambda v: np.array([sum(times(A[i][j], v[j] % Q) for j in range(5)) % Q for i in range(6)])
scale = lambda c, v: np.array([times(c % Q, p % Q) for p in v])
s1, s2 = rng.integers(-4, 5, (5, N)), rng.integers(-4, 5, (6, N))
t = (apply(s1) + s2) % Q
Y0, V0 = Q // 16, 261880


def attempt(shown):
    """One attempt of the online game with three places put near the cut. Returns the size of the test at the true and at the best wrong guess."""
    c = np.zeros(N, np.int64)
    c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    cs1, cs2 = centre(scale(c, s1)), centre(scale(c, s2))
    xi = rng.integers(16 * BETA, Q - 16 * BETA, (5, N))
    xi[0, np.argmax(cs1[0])], xi[1, np.argmin(cs1[1])], xi[2, np.argmax(cs1[2])] = Q - 1, 0, 5
    m, m2, u = rng.integers(-288, 288, (5, N)), rng.integers(-9, 9, (6, N)), rng.integers(0, 16, (6, N))
    x = (16 * (apply(xi // 8 - Y0 - m) + m2 + V0) + u) % Q
    psi, psi2 = (xi + 8 * cs1) % Q, (x - 16 * cs2) % Q
    true = (xi + 8 * cs1 - psi) // Q
    places = [(p, 1 if psi[p] < 8 * BETA else -1) for p in zip(*np.nonzero((psi < 8 * BETA) | (psi >= Q - 8 * BETA)))]
    sizes, ct = {}, scale(c, t)
    for bits in product((0, 1), repeat=len(places)):
        eps = np.zeros_like(psi)
        for bit, (p, side) in zip(bits, places):
            eps[p] = bit * side
        z = (psi + Q * eps) // 8 - Y0 - (m if shown else 0)
        sizes[bits] = ((eps == true).all(), int(abs(centre(16 * (apply(z) - ct + V0) - psi2)).max()))
    return int(abs(true).sum()), len(places), min(v for ok, v in sizes.values() if ok), min(v for ok, v in sizes.values() if not ok)


for shown in (True, False):
    wrapped, places, right, wrong = attempt(shown)
    print(f"   mask {'shown' if shown else 'hidden'}: {wrapped} wraps among {places} places, size {right} at the true guess and at least {wrong} at wrong ones")
    check("the true guess alone passes" if shown else "control, a hidden mask: no guess passes", (right <= 144 and wrong > 2**19 - 144) if shown else min(right, wrong) > 144)
print(f"{sum(checks)} of {len(checks)} checks hold")
