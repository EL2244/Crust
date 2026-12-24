"""Numbers for proofs/lower-bounds/signer-bytes.md and ideas/walls/signer-bytes.md (bytes, rounded down).

Run:  python3 signer-bytes.py              prints the tables and checks small cases
      python3 signer-bytes.py --controls   drops one hypothesis in each check; each must then fail

Column (c) of Table 2 takes the local limit of the return chance under fresh challenges. The last part samples the main peak
of that chance, the integral of its characteristic function near zero, at full size and with a fixed seed. It says nothing
on other peaks. About two minutes.
"""
import math
import sys

import numpy as np
from scipy.optimize import linprog

CONTROLS = "--controls" in sys.argv
N, TAU, GRID = 1280, 49, 1 << 17
X = np.arange(GRID) / GRID


def spectrum(eta):
    k = 2 * eta + 1
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(X == 0, 1.0, np.sin(np.pi * k * X) / (k * np.sin(np.pi * X))) ** 2


def walk(eta, steps):
    w = np.array([1.0])
    for _ in range(steps):
        w = np.convolve(w, np.ones(2 * eta + 1) / (2 * eta + 1))
    return w


SPEC = {e: spectrum(e) for e in (1, 4)}
STEPS = list(range(1, 200)) + list(range(200, 4000, 5))
LOGK = {e: {v: -N * math.log2(float(np.mean(SPEC[e] ** v))) for v in STEPS} for e in (1, 4)}
exact = lambda e, p: N * math.log2(2 * e / (p ** (-1 / N) - 1)) - 1
error = lambda e, p, x: max(LOGK[e][v] + 2 * v * math.log2(p - x) - v * math.log2(p + x) for v in STEPS) - 1
limit = lambda e, v, tau, n=N: n / 2 * math.log2(4 * math.pi * v * tau * e * (e + 1) / 3)
fresh_at = lambda e, p, x, v: limit(e, v, TAU) + 2 * v * math.log2(p - x) - (v - 1) * math.log2(p + x) - 1
fresh = lambda e, p, x: max(fresh_at(e, p, x, v) for v in STEPS)


def entropy(v):
    if v > 200000:
        return 0.5 * math.log2(2 * math.pi * math.e * v * 20 / 3)
    m = 1 << math.ceil(math.log2(160 * math.sqrt(v) + 64))
    p = np.zeros(m); p[:9] = 1 / 9
    w = np.fft.irfft(np.fft.rfft(p) ** v, m); w = w[w > 1e-300]
    return float(-(w * np.log2(w)).sum())


def best_pass(eta, size, xi):
    """Largest pass rate in one dimension, c = 1, responses on an interval of the given size, error xi."""
    us, ys = range(-eta, eta + 1), list(range(-eta, size + eta))
    g, f = len(ys), len(ys) + size
    d = f + len(us) * size; n = d + len(us) * size
    rows, rhs = [], []
    def row(pairs, b):
        r = np.zeros(n)
        for i, a in pairs: r[i] += a
        rows.append(r); rhs.append(b)
    row([(i, 1) for i in range(g)], 1); row([(i, 1) for i in range(g, f)], 1)
    for a, u in enumerate(us):
        for z in range(size):
            row([(f + a * size + z, 1), (ys.index(z - u), -1)], 0)
            for s in (1, -1): row([(f + a * size + z, s), (g + z, -s), (d + a * size + z, -1)], 0)
    row([(i, 1 / len(us)) for i in range(d, n)], xi)
    cost = np.zeros(n); cost[f:d] = -1 / len(us)
    return -linprog(cost, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=(0, None), method="highs").fun


print("Theorem 1:", (25599 - 320) // 8, "B with 320 bits of slack,", (25599 - 265) // 8, "B with 265")
print("Theorem 2, key part on [-4, 4]; on [-1, 1]; error p/100:  p, (a), (b), (c)")
for p in (0.5, 0.2, 2 ** -10, 2 ** -20):
    print("  %.3g" % p, *["%d; %d" % tuple(int(h(e) // 8) for e in (4, 1)) for h in
          (lambda e: exact(e, p), lambda e: error(e, p, p / 100), lambda e: fresh(e, p, p / 100))], sep="  |  ")
print("  (b) at p = 0.2, error/p = 2^-40, 0.1, 0.5:", [int(error(4, .2, .2 * r) // 8) for r in (2 ** -40, .1, .5)])
print("  (b) at p = 2^-40 on [-1, 1]:", int(error(1, 2 ** -40, 2 ** -40 / 100) // 8))
for q in (1, 2 ** 10, 2 ** 16):
    v0 = round(N * math.log2(math.e) * q / 2)
    print("Theorem 3, one bit over", q, "attempts:", int((max(N * entropy(v) - (v - 1) / q for v in (v0, v0 + 1, v0 + 2)) - 1) // 8), "B")
# Where this range ends. If each z lies within the verifier's bound b and the nonce is drawn before c, small shifts of variance
# v leak at least v pi^2 / (2 b^2) nats a coefficient, by the least Fisher information on an interval.
floor = lambda v, b: v * math.pi ** 2 / (2 * b * b)
each = N * floor(TAU * 20 / 3, 2 ** 19 - 196) / math.log(2)
print(f"Theorem 3, responses that verify: {each:.3g} bits an attempt, one bit after 2^{-math.log2(each):.1f} attempts")


def least_leak(b, eta, steps):
    """The least information on the shift over all nonces with y + shift in [-b, b], by alternating minimisation."""
    k, p = walk(eta, steps), np.ones(2 * (b - eta * steps) + 1)
    for _ in range(40000):
        g = np.correlate(np.log(np.convolve(p / p.sum(), k)), k, "valid")
        p = np.exp(g - g.max())
    p /= p.sum()
    z = np.convolve(p, k)
    return float((p * np.log(p)).sum() - (z * np.log(z)).sum())


ends = 1 <= least_leak(480 if CONTROLS else 240, 4, 3) / floor(20, 240) < 1.05
print("the floor against all nonces on one coefficient, b = 240:", ends)
# Responses that pass the verifier's test |z| < 2^19 - 196: the least leak that Theorem 3 allows under fresh challenges (Gaussian
# entropy), and an upper bound on the leak of a nonce with cos^2 weights, by one coefficient's exact entropies
EDGE = 2 ** 19 - 196
box = N * math.log2(2 * EDGE - 1)
lowest = max((N / 2 * math.log2(2 * math.pi * math.e * TAU * 20 / 3 * v) - box) / (v - 1) for v in 2.0 ** np.arange(25, 32, 0.01))
nonce = np.cos(math.pi * np.arange(197 - EDGE, EDGE - 196) / (2 * (EDGE - 196))) ** (0 if CONTROLS else 2)
nonce /= nonce.sum()
passed = np.convolve(nonce, walk(4, TAU))
smooth = N * (math.fsum(nonce * np.log2(nonce)) - math.fsum(passed[passed > 0] * np.log2(passed[passed > 0])))
print(f"accepted responses: {box / 8:.1f} B, leak at least 2^{math.log2(lowest):.2f} bit, cos^2 nonce at most 2^{math.log2(smooth):.2f} bit")
inside = len(passed) == 2 * EDGE - 1 and box / 8 < 2819 + 449 and 2 ** -19.2 < lowest < 2 ** -19.1 and 2 ** -16.5 < smooth < 2 ** -16.4
# A comparison alone: Nilas's row for 17 signers, with Gaussian share and nonce (weights 1, 7 and 1, 7, 49, 346, 631 at base 12.8)
su, sy = 12.8 * math.hypot(1, 7), 12.8 * math.hypot(1, 7, 49, 346, 500 if CONTROLS else 631)
rng, roots = np.random.default_rng(2), np.exp(1j * math.pi * (2 * np.arange(256) + 1) / 256)


def challenge():
    c = np.zeros(256)
    c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    return c


leak = np.mean([2.5 * np.log2(1 + abs(np.polyval(challenge(), roots)) ** 2 * su ** 2 / sy ** 2).sum() for _ in range(300)])
least = (max(N / 2 * math.log2(2 * math.pi * math.e * v * su ** 2) - (v - 1) * leak for v in range(2, 2000)) - 1) // 8
spread = N / 2 * math.log2(2 * math.pi * math.e * (sy ** 2 + TAU * su ** 2)) / 8
print(f"Nilas at 17 signers: nonce {sy:.0f}, leak {leak:.1f} bits, bound {least:.0f} B, entropy {spread:.0f} B")
nilas = round(sy) == 9233 and round(leak, 1) == 4.3 and round(least, -1) == 1870 and round(spread) == 2436
ok = abs(float(np.mean(SPEC[4] ** 7)) / float((walk(4, 7 + CONTROLS) ** 2).sum()) - 1) < 1e-9
print("return chance, transform against convolution:", ok)
checks = [ok, nilas, ends, bool(inside)]
for eta, size in ((1, 4), (2, 6), (4, 10)):
    p0 = best_pass(eta, size, 1.0 if CONTROLS else 0.0)
    checks.append(abs(p0 - 1 / (1 + 2 * eta / size)) < 1e-7)
    xi = 0.01; p = best_pass(eta, size, 1.0 if CONTROLS else xi)
    checks.append(all((p - xi) ** (2 * v) <= size * float((walk(eta, v) ** 2).sum()) * (p + xi) ** v * (1 + 1e-9) for v in range(1, 60)))
print("small cases:", checks)


def peak(eta, v, tau, runs, deg=256, polys=5, uniform=True, spread=True, reach=0.5):
    """log2 of the main peak over its local limit, with a standard error. Draw v challenges, then a point from the normal
    density that they give, and weigh it by the true characteristic function and by the volume of that density."""
    s2, k, turn, logs = eta * (eta + 1) / 3, 2 * eta + 1, np.exp(1j * math.pi * np.arange(deg) / deg), np.empty(runs)
    for r in range(runs):
        c = np.zeros((v, deg))
        np.put_along_axis(c, np.argsort(rng.random((v, deg)), axis=1)[:, :tau], rng.choice([-1.0, 1.0], (v, tau)), 1)
        c = np.fft.fft(c * turn)  # values at the roots of X^deg + 1
        power = (abs(c) ** 2).sum(0)
        point = np.fft.fft(rng.normal(size=(polys, deg)) * turn) / np.sqrt(8 * math.pi ** 2 * s2 * power)
        x = math.pi * (np.fft.ifft(c[:, None] * point) * turn.conj()).real
        logs[r] = uniform * (np.log((np.sin(k * x) / (k * np.sin(x))) ** 2) + 4 * s2 * x * x).sum() - spread * polys / 2 * np.log(power / (v * tau)).sum()
        if abs((np.fft.ifft(point) * turn.conj()).real).max() > reach:
            logs[r] = -np.inf
    w = np.exp(logs - logs.max())
    return (logs.max() + math.log(w.mean())) / math.log(2), w.std() / w.mean() / math.sqrt(runs) / math.log(2)


rng = np.random.default_rng(3)
if not CONTROLS:
    print("Column (c) with the main peak sampled: p, key part, steps, draws; bits over the limit; bytes before and after")
    for p in (0.5, 0.2, 2 ** -10, 2 ** -20):
        for e in (4, 1):
            v = max(STEPS, key=lambda v: fresh_at(e, p, p / 100, v))
            runs = 200000 // v
            more, se = peak(e, v, TAU, runs)
            print("  %.3g, [-%d, %d], %d, %d; %.2f +- %.3f; %.2f, %.2f" % (p, e, e, v, runs, more, se, fresh(e, p, p / 100) / 8, (fresh(e, p, p / 100) - more) / 8))
# The sampler against exact values: challenges of weight 1 at full size, and a grid round zero in degree 4 at weight 3
one = [abs(peak(e, 46, 1, 1000, uniform=not CONTROLS)[0] - (limit(e, 46, 1) - LOGK[e][46])) < 0.05 for e in (4, 1)]
grid = np.stack(np.meshgrid(*[np.linspace(-0.16, 0.16, 33)] * 4, indexing="ij"), -1).reshape(-1, 4)
times = lambda c: np.array([[c[i - j] * (1 if i >= j else -1) for j in range(4)] for i in range(4)])
shape = np.mean([np.prod((1 + 2 * np.cos(2 * math.pi * grid @ times((1, a, b, 0)).T)) ** 2 / 9, axis=1) for a in (1, -1) for b in (1, -1)], axis=0)
four = abs(peak(1, 8, 3, 20000, 4, 1, spread=not CONTROLS, reach=0.165)[0] - (math.log2((shape ** 8).sum() * 0.01 ** 4) + limit(1, 8, 3, 4))) < 0.01
met = [bool(x) for x in one + [four]]
print("the sampler meets exact values:", met)
checks += met
sys.exit(0 if (not any(checks) if CONTROLS else all(checks)) else 1)
