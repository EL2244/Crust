"""Figures of proofs/lower-bounds/signer-bytes-inside.md, and those outside the tables of signer-bytes.md (bytes, rounded down).

Run:  python3 signer-bytes-inside.py
"""
import math
import sys

import numpy as np

N, TAU, GRID, Q = 1280, 49, 1 << 17, 8380417
X = np.arange(GRID) / GRID
STEPS = np.array(list(range(1, 200)) + list(range(200, 4000, 5)))


def log_return(spectrum):
    """-log2 of the chance that two sums of v key parts are equal. The mean on the grid is exact below degree GRID."""
    power, out, want = np.ones(GRID), [], set(STEPS.tolist())
    for v in range(1, int(STEPS[-1]) + 1):
        power *= spectrum
        if v % 50 == 0:
            power[power < 1e-200] = 0
        if v in want:
            out.append(-N * math.log2(float(power.mean())))
    return np.array(out)


with np.errstate(divide="ignore", invalid="ignore"):
    STOCK = log_return(np.where(X == 0, 1.0, np.sin(np.pi * 9 * X) / (9 * np.sin(np.pi * X))) ** 2)
WIDE = log_return(np.prod([np.cos(np.pi * a * X) for a in (1, 2, 4, 8, 15)], axis=0) ** 2)


def any_nonce(p, xi, lam=1.0, d=0, key=STOCK, over=None):
    """Lemma 1(a): the least length in bits, with xi for xi_1 and over for xi_2 (xi if not given)."""
    over = xi if over is None else over
    return float(np.max(key + STEPS * (2 * math.log2(p - xi) - math.log2(p + over) - math.log2(lam)))) - 1 - d


def own_width(p, sigma, lam=1.0, d=0):
    """Lemma 1(b), for a nonce whose masses are at most those of a normal density of width sigma."""
    return N * math.log2(sigma * math.sqrt(2 * math.pi)) + math.log2(p / lam) - 1 - d


def eta(a):
    """Lemma 3 at the power 1 - 1/a and K = 1."""
    return (1 - 1 / a) ** (a - 1) / a


def hoeffding(terms, size, scale, a):
    """log2 of the chance that one of 1,280 scaled sums of symmetric terms passes a."""
    return math.log2(2 * N) - a * a / (2 * terms * (size * scale) ** 2) / math.log(2)


checks = []
print("Lemma 3: eta at 512 and at 450: %.3e, %.3e" % (eta(512), eta(450)))
grid = np.linspace(1e-6, 1, 200001)
checks.append(abs(float(np.max(grid ** (511 / 512) - grid)) - eta(512)) < 1e-9)
xs = np.arange(-4000, 4001)
for sigma, shift in ((40.0, 0.5), (300.0, -0.5)):
    wide = math.sqrt(sigma * sigma + sigma / 2)
    log_ratio = math.log(wide / sigma) - (xs - shift) ** 2 / (2 * sigma ** 2) + xs ** 2 / (2 * wide ** 2)
    checks.append(float(log_ratio.max()) <= 1 / (2 * sigma) and float(log_ratio.max()) > 0.9 / (2 * sigma))
checks.append(int(any_nonce(0.2, 0.002) // 8) == 1084)

print("Table 1: p* (less 2^-20, rounded down), xi_1, xi_2, J (rounded up), further bits; bytes for any nonce and at the dither's width; both at 0.9 p*")
rows = []
for name, m, v in (("2 of 2", 1.5944, 2228), ("2 of 3", 1.6908, 2255), ("2 of 4", 1.7838, 2282), ("2 of 5", 1.8640, 2309),
                   ("3 of 3", 1.7459, 1612), ("3 of 4", 1.9853, 1669), ("3 of 5", 2.2670, 1707), ("4 of 4", 1.8880, 1280),
                   ("4 of 5", 2.3412, 1339), ("5 of 5", 2.0245, 1072)):
    rows.append(("Rime, " + name, 0.97 * 0.9885 / (8 * m) - 2.0 ** -40, 0.0, 0.03 / m + 2.0 ** -48, 1.0, 0, math.sqrt(32e5 * v)))
for name, keys, batch, signs, s_e, s_r, top in (("unaided Moulin, 17 of 25", 0.9555, 0.9966, 0.566, 11432, 10058, 0.607),
                                                ("unaided Moulin, 128 of 128", 0.9365, 0.9752, 0.353, 10731, 9728, 0.546)):
    p = (keys * batch * signs) ** (1 / (1 - 2.0 ** -14)) / 1.001
    xi = eta(512) + top * math.sqrt(N / 16) / s_r + 2.0 ** -60
    rows.append((name, p, xi, xi + 0.01 * top, math.exp(N / (2 * s_e)) * (1 + 2.0 ** -60), 1156, math.sqrt(s_e * s_e + s_e / 2)))
for name, signs in (("Graupel, 17 signers", 0.502), ("Graupel, 128 signers", 0.4346)):
    p = 0.992 * (signs ** (4096 / 4095) / math.exp(2 ** -5.42) - 2.0 ** -37)
    xi = eta(450) + 2.0 ** -22
    rows.append((name, p, xi, xi + 0.008 * 0.5675, 1.0 + 2.0 ** -200, 512, 7887.62))
up = lambda x, k: math.ceil(x * 10 ** k - 1e-9) / 10 ** k
lower = []
for name, p, xi, over, lam, d, sigma in rows:
    p, xi, over, lam = math.floor((p - 2.0 ** -20) * 1000) / 1000, up(xi, 4), up(over, 4), up(lam, 3)
    cells = [x // 8 for r in (p, 0.9 * p) for x in (any_nonce(r, xi, lam, d, over=over), own_width(r, sigma, lam, d))]
    print("  %s: %.3f, %.4f, %.4f, %.3f, %d; %d, %d; %d, %d" % (name, p, xi, over, lam, d, *cells))
    if d:
        lower.append((cells[0] - any_nonce(p - 0.005, xi, lam, d, over=over) // 8, cells[1] - own_width(p - 0.005, sigma, lam, d) // 8))
print("bytes lost in the last four rows at p* - 0.005:", ", ".join("%d and %d" % x for x in lower))
print("the standard's nonce at p = 1/6: %d B" % ((20 * N + math.log2(1 / 6) - 1) // 8))
print("at p = 0.2 and error p/100, with 512, 1,024 and 1,156 further bits: %d, %d, %d" %
      tuple(any_nonce(0.2, 0.002, d=d) // 8 for d in (512, 1024, 1156)))
print("log2 of the chance that a uniform vector is short: %.1f" % (N * math.log2(2 ** 20 / Q)))
print("log2 of the chance of a coefficient past 3.8 million: Moulin %.1f, Graupel %.1f" %
      (hoeffding(11264, 33843, 1 / 10, 3.8e6), hoeffding(20480, 2 * (137 + 202), 4.72705, 3.8e6)))

roots = math.floor(256 * 7 / math.log2(Q))
one = max(math.log2(math.comb(256, j)) + (256 - j) * (5 * math.log2(17) + 6 * math.log2(16401 / Q)) for j in range(roots + 1))
print("Lemma 7: at most %d common roots; log2 of the chance of a second short key: %.0f" % (roots, one + math.log2(roots + 1)))

print("signer-bytes.md, outside its tables:")
print("  (b) on the lopsided key at p = 0.6, error p/100: %d; after a key test of rate 0.991: %d" %
      (any_nonce(0.6, 0.006, key=WIDE) // 8, any_nonce(0.6, 0.006, lam=0.991 ** -2, key=WIDE) // 8))
for label, p in (("0.5", 0.5), ("0.2", 0.2), ("2^-10", 2.0 ** -10)):
    xi, mean = p / 100, 0.0
    for size in range(0, 1400):             # the largest chance of a pass on messages of at most this many bytes
        lo, hi = xi, p
        if any_nonce(hi, xi) > 8 * size + 7:
            for _ in range(40):
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if any_nonce(mid, xi) > 8 * size + 7 else (mid, hi)
            mean += 1 - hi / p
    print("  mean length of a passing message at p = %s, error p/100: %d" % (label, mean))


def clipped(nu, log_m):
    """Mass that a Gaussian test loses to its clip, relative to the pass rate, at a shift of nu deviations."""
    tail = lambda x: math.erfc(x / math.sqrt(2)) / 2
    a = log_m / nu - nu / 2
    return tail(a) - math.exp(log_m) * tail(a + nu)


for label, error in (("p/100", 0.01), ("2^-40 p", 2.0 ** -40)):
    lo, hi = 1e-3, 3.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if clipped(mid, math.log(5)) < error else (lo, mid)
    sigma = math.sqrt(N * TAU * 20 / 3) / lo
    print("  entropy of a Gaussian response at p = 0.2, error %s, shifts of mean length: %d" %
          (label, round(N / 16 * math.log2(2 * math.pi * math.e * sigma * sigma), -1)))
print("  fresh challenges, by the Gaussian entropy: %d more" % (N / 16 * math.log2(TAU)))
print("checks:", checks)
sys.exit(0 if all(checks) else 1)
