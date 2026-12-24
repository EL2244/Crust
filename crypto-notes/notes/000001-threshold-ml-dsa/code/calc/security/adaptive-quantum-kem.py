#!/usr/bin/env python3
# Prints the figures of proofs/adaptive-quantum-kem.md and tests its lemmas on small cases.
# Run: python3 code/calc/security/adaptive-quantum-kem.py
# Most tests have a control that must fail. Expected output: adaptive-quantum-kem.out
from math import comb, cosh, exp, log, log2, pi, sinh, sqrt, tanh

import numpy as np

sigma = lambda s: sinh(s) / sqrt(cosh(s))


def ladder(logD):
    """least c = J sigma(s) + 1 with J s = (ln D) / 2; returns c, J, s and the factor b of the search term"""
    half = logD * log(2) / 2
    c, J = min((J * sigma(half / J) + 1, J) for J in range(1, int(half) + 3))
    s = half / J
    return c, J, s, 1 + sigma(s) * (1 - exp(-half)) / (2 * sinh(s / 2))


print("Table 1: log2 D, J, s, c_D, log2 c_D^2, b; log2 of 4 D; 0.472 ln D + 1")
for k in (8, 16, 32, 56, 64, 88, 128):
    c, J, s, b = ladder(k)
    print("%4d %3d %.3f %6.2f %5.1f %.2f  %5.1f  %6.2f" % (k, J, s, c, 2 * log2(c), b, k + 2, 0.472 * k * log(2) + 1))
depths = [log2(d) for d in range(16, 4096)] + [k / 8 for k in range(96, 2048)]
slope = lambda ks: max((ladder(k)[0] - 1) / (k * log(2)) for k in ks)
assert slope(depths) <= 0.472 and slope([k for k in depths if k >= log2(82)]) <= 0.47 and max(ladder(k)[3] for k in depths) <= 2
print("largest (c_D - 1) / ln D: %.4f from D = 16 on, %.4f from D = 82 on" % (slope(depths), slope([k for k in depths if k >= log2(82)])))
print("control, the slope 0.47 from D = 16 on:", "fails as wanted" if slope(depths) > 0.47 else "DID NOT FAIL")
print("least sigma(s)/s: %.4f; floor of the family 2 sqrt(2)/pi: %.4f" % (min(sigma(i / 1000) / (i / 1000) for i in range(1, 4000)), 2 * sqrt(2) / pi))

print("Table 3: log2 of the ML-KEM term at Q = 2^128, D = 2^32; a search costs 4 D Q / 2^256 for each target")
Q, D = 128, 32
c, J, s, b = ladder(D)
unit = D + Q - 256
rows = [("17 of 25, one key run", log2(600), 0, log2(600), log2(25), 8),
        ("two committees of 128, 2^23 key runs", 16, 23, 39, 31, 191),
        ("2^20 keys, 2^8 senders, 2^23 key runs", 28, 23, 39, 31, None),
        ("changing committees, 25 parties, 2^41 runs", log2(600), 41, log2(600) + 41, log2(24) + 41, None)]
for name, pairs, r, made, to_one, times in rows:
    old = 2 + D + 2 + pairs + r + unit
    rates = 2 * log2(62) + pairs + r + log2(4 + 8) + unit

    def weak(targets):  # Theorem K1 in units of D Q / 2^256, for named inputs
        return log2((c * sqrt(4 * targets) + 4 * sqrt(2)) ** 2 + 4 * targets + 9) + unit
    find = log2((c * c + 1) * 4 * 2**to_one) + unit
    phases = "%.1f" % (log2((4 * (2 * times + 1) + 1) * 2**pairs * (4 * 2**r + 4)) + unit) if times else "none"
    print("%-43s N0-Q %.1f (void from 2^%.0f), many rates %.1f, places %.1f (2^%.0f), made %.1f (2^%.0f), phases %s, find game %.1f, static %.1f"
          % (name, old, Q - old, rates, weak(2 ** (pairs + r)), Q - weak(2 ** (pairs + r)), weak(2**made), Q - weak(2**made), phases, find, 2 + to_one + unit))
    print("%-43s opened: search %.1f, lattice by the linear rule %.1f, or %.1f with the root of D; xi %.1f"
          % ("", 2 + made + unit, D + made + Q + 21 - 245.5, D / 2 + made + Q + 21 - 245.5, Q + 1 + made - 249))
print("opened form, failures for one key: 4 D Q 2^-174.8 = 2^%.1f" % (2 + D + Q - 174.8))
print("128 messages with one secret: 2^256 / 128! = 2^%.0f" % (256 - sum(log2(i) for i in range(1, 129))))
print("guessing the set at 17 of 25: %.1f bits; pairs times c_D^2: %.1f bits" % (log2(sum(comb(25, j) for j in range(9))), log2(600) + 2 * log2(c)))
print("phases win to F = %d on one side and F = %d on both" % ((c * c / 4 - 1) // 2, (c * c - 1) // 2))
for t in (8, 1):  # the advantage is t times the search term eta, which the factor 4(2F+1) meets too
    f = (c * t**0.5 + 2) ** 2 / (t + 1)
    print("  at an advantage of %d eta: F = %d and F = %d" % (t, (f / 4 - 1) // 2, (f - 1) // 2))
for t in (128, 1):  # against named inputs, where the search term of Theorem K1 does not count cells
    f = c * c * t / (t + 1)
    print("  named, at an advantage of %d eta: F = %d and F = %d" % (t, (f / 4 - 1) // 2, (f - 1) // 2))

print("Table 4: log2 of the ciphertexts that the reserve bears (reserves 52.4 and 31.1 bits)")
for k, reserve in ((30, 52.4), (54, 31.1)):
    cc = ladder(k)[0]
    print("D = 2^%d: N0-Q %.1f, weak tests %.1f, both sides %.1f, static hybrid %.1f"
          % (k, reserve - k - 2, reserve - log2(cc * cc + 1), reserve - 2 * log2(2 * cc + 1), reserve))
print("many rates at D = 2^30: %.1f; both sides at D = 2^32: %.1f bits" % (52.4 - log2(62 * 62 * 3), 2 * log2(2 * c + 1)))

print("Table 2: N, f, ordered pairs, best size m of the planted set and its loss, loss at m = 2")
for N, f in ((5, 1), (10, 3), (25, 8), (100, 33), (128, 42), (100, 1)):
    loss, m = min((comb(N, m) / comb(N - 2 - f, m - 2), m) for m in range(2, N - f + 1))
    print("%4d %3d %6d %3d %8.1f %6d   1.85 (f + 2)^2 = %.0f" % (N, f, N * (N - 1), m, loss, comb(N, 2), 1.85 * (f + 2) ** 2))

rng = np.random.default_rng(1)


def unitary(n):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q * (np.diag(r) / abs(np.diag(r)))


def run(steps, v, w):
    for U, P in steps:
        v = U @ (v - (1 - w) * (P @ v))
    return v


def bound(F, depth, J, s):
    return sigma(s) * sum(sqrt(max(F(tanh((j - 0.5) * s)), 0)) for j in range(1, J + 1)) + sqrt(depth) * exp(-J * s) * sqrt(max(F(tanh(J * s)), 0))


worst = 0.0
for trial in range(300):  # Lemma 1 on random runs: small rotations, so that a find is rare
    n, depth = 4, int(rng.integers(2, 40))
    steps = []
    for t in range(depth):
        H = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        vals, vecs = np.linalg.eigh(H + H.conj().T)
        U = vecs @ np.diag(np.exp(1j * 0.05 * rng.random() * vals)) @ vecs.conj().T
        steps.append((U, np.diag([0, 1, rng.integers(0, 2), 0]).astype(complex)))
    v = np.array([1, 0, 0, 0], complex)
    F = lambda w: 1 - np.linalg.norm(run(steps, v, w)) ** 2
    gap = np.linalg.norm(run(steps, v, 1) - run(steps, v, 0))
    for J, s in ((0, 1), (1, 0.7), (1, 1.5), (2, 0.9), (3, 0.5)):
        worst = max(worst, gap / bound(F, depth, J, s))
    for y, z in ((0, 0.5), (0.3, 1.5), (1, 2.5)):
        step = np.linalg.norm(run(steps, v, tanh(y)) - run(steps, v, tanh(z))) ** 2
        worst = max(worst, step / (4 * sinh((z - y) / 2) ** 2 * sqrt(F(tanh(y)) * F(tanh(z)))))
print("Lemma 1 and its elementary form on 300 random runs:", "pass" if worst <= 1 + 1e-9 else "FAIL")
print("elementary constant at D = 2^32, J = 22: %.2f; c_D^2 at D = 2^48: %.0f" % (1 + 44 * sinh(32 * log(2) / 88), ladder(48)[0] ** 2))


def extremal(depth, eta):
    """coefficients of P = eta g and of the outer Q with |P|^2 + |Q|^2 = 1 on the circle"""
    p = np.zeros(depth + 1)
    k = np.arange(1, depth + 1)
    p[k] = eta / k * (1 - k / (depth + 1))
    M = 64 * (depth + 1)
    c = np.fft.ifft(np.log(1 - abs(np.fft.fft(p, M)) ** 2) / 2).real
    c[1:M // 2] *= 2
    c[M // 2:] = 0
    return p, np.fft.ifft(np.exp(np.fft.fft(c))).real[:depth + 1]


def strip(p, q):
    """peel the layers off: returns rotations R_d, ..., R_1, the first vector and the largest dropped coefficient"""
    V, out, drop = np.array([p, q]), [], 0.0
    while V.shape[1] > 1:
        a, b = V[:, 0] / np.linalg.norm(V[:, 0])
        R = np.array([[b, -a], [a, b]])
        V = R @ V
        drop = max(drop, abs(V[0, 0]), abs(V[1, -1]))
        V = np.array([V[0, 1:], V[1, :-1]])
        out.append(R)
    return out, V[:, 0], drop


print("log2 (D + 1), gap over the root of the largest chance of a find, 0.45 (ln D - 0.43), c_D")
for k in (6, 10, 14):
    depth = 2**k - 1
    p, q = extremal(depth, 0.01)
    val = lambda a, w: np.polynomial.polynomial.polyval(w, a)
    grid = np.array([tanh(x / 4) * np.exp(1j * t) for x in range(0, 40) for t in (0, 0.001, 0.01, 0.1, 0.5, 1, pi / 2, pi)])
    top = max(1 - abs(val(p, grid)) ** 2 - abs(val(q, grid)) ** 2)
    gap = sqrt((val(p, 1.0) - p[0]) ** 2 + (val(q, 1.0) - q[0]) ** 2)
    print("%3d %.2f %.2f %.2f" % (k, gap / sqrt(top), 0.45 * (log(depth) - 0.43), ladder(k)[0]))
    assert gap / sqrt(top) <= ladder(k)[0]
print("control, a constant 2 in place of c_D at D = 2^14:", "fails as wanted" if gap / sqrt(top) > 2 else "DID NOT FAIL")
p, q = extremal(63, 0.01)
rot, first, drop = strip(p, q)
steps = [(R.T.astype(complex), np.diag([1, 0]).astype(complex)) for R in reversed(rot)]
same = max(np.linalg.norm(run(steps, first.astype(complex), w) - np.array([np.polyval(p[::-1], w), np.polyval(q[::-1], w)])) for w in (0, 0.5, 0.9, 1))
print("it is a run of 63 layers on one qubit:", "pass" if same < 1e-9 and drop < 1e-9 else "FAIL")
last = np.linalg.norm(np.diag([1, 0]) @ run(steps[:-1], first.astype(complex), 1)) ** 2
print("a test at the last layer alone finds %.2f of the squared gap" % (last / (np.polyval(p[::-1], 1) ** 2)))

N, ok, broke = 4096, True, False  # Lemma 2 on Grover's search for one marked point
for w in (0, 0.5, 0.9, 0.99):
    for depth in (1, 5, 20, 50):
        a, rest, find = 1 / sqrt(N), sqrt(1 - 1 / N), 0.0
        for t in range(depth):
            find += (1 - w * w) * a * a
            a = -w * a
            dot = a / sqrt(N) + rest * sqrt(1 - 1 / N)
            a, rest = 2 * dot / sqrt(N) - a, 2 * dot * sqrt(1 - 1 / N) - rest
        ok &= find <= 4 * depth / N * (1 + w) / (1 - w)
        broke |= w >= 0.9 and find > 4 * depth / N
print("Lemma 2 on Grover's search:", "pass" if ok else "FAIL")
print("control, the bound for full tests at strength 0.9 and above:", "fails as wanted" if broke else "DID NOT FAIL")

keys, guesses = 16, 8  # named inputs: eight classical guesses that stop the run, then one slot on a ninth key
live = [k for k in range(keys) if all(k != g for g in range(guesses))]  # the hidden keys that no guess stops
hit, alive = live.count(guesses) / keys, len(live) / keys
print("named inputs, the weight after classical guesses:", "pass" if hit <= alive / keys / (1 - guesses / keys) + 1e-12 else "FAIL")
print("control, with no factor 1 / (1 - n mu):", "fails as wanted" if hit > alive / keys else "DID NOT FAIL")

worst, low = 0.0, 0.0  # Theorem K2: the weight on minus moves only at controlled layers, so the phases telescope
for trial in range(100):
    n, cells, phases = 6, 3, 3
    plan = [[(unitary(n), int(rng.integers(0, cells))) for t in range(4)] for k in range(phases)]
    opened = [int(rng.integers(1, phases + 1)) for j in range(cells)]  # cell j is exposed at the end of this phase

    def minus(k, j):
        v0 = v1 = np.eye(n)[0].astype(complex)
        for ph in range(1, k + 1):
            for U, cell in plan[ph - 1]:
                flip = np.ones(n)
                if ph <= opened[cell] and (ph < k or cell >= j):
                    flip[cell] = -1
                v0, v1 = U @ (flip * v0), U @ v1
        return np.linalg.norm(v0 - v1) ** 2 / 4
    total = sum(minus(k, j) - minus(k, j + 1) for k in range(1, phases + 1) for j in range(cells) if k <= opened[j])
    worst = max(worst, abs(total - minus(phases, 0)))
    low = max(low, abs(sum(minus(opened[j], j) - minus(opened[j], j + 1) for j in range(cells)) - minus(phases, 0)))
print("Theorem K2, the telescope over phases and cells:", "pass" if worst < 1e-12 else "FAIL")
print("control, one step for each cell at its own exposure:", "fails as wanted" if low > 0.1 else "DID NOT FAIL")