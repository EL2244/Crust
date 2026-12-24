#!/usr/bin/env python3
"""The exact distributions of Moulin's public values in the model (security/moulin-distributions.md, Table 1).

Run: python3 statistics-laws.py

The constants are those of specs/moulin-signing.md. The rows "wide" are the lopsided key of its appendix.
"""
import itertools
import math
from fractions import Fraction
import numpy as np
from mpmath import mp, mpf, exp

mp.dps = 60
LD = np.longdouble
q = 8380417
P = 240 * q * 2**13 + 1
BLOCK = 11264
W1 = [3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430]
W2 = [102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440]
# name, window, bound B on the deviation of theta
ROWS = [("small", 1341888974713, 10705314658420, 0.05226282), ("large", 1608560234020, 10207528307714, 0.06271583),
        ("wide, up to 32", 1101273326709, 11154463868027, 0.04283114), ("wide, up to 128", 1516013002906, 10380283139127, 0.05908816)]

out = 1 - Fraction(P, 2**44)
print(f"a candidate mask is out of range with chance {float(out):.7f}, and an attempt is void with {float(out**2):.7f}")

K = 12


def cumulants(w1):
    """An entry of a block is <W1, signs>/2 + <W2, signs>/2 * (ones among seven bits). Its moments are exact."""
    moments = [0] * (K + 1)
    for signs in itertools.product((1, -1), repeat=14):
        a, b = (sum(w * s for w, s in zip(ws, signs)) // 2 for ws in (w1, W2))
        for ones in range(8):
            x, y = a + b * ones, math.comb(7, ones)
            for k in range(1, K + 1):
                y *= x
                moments[k] += y
    moments = [Fraction(1)] + [Fraction(m, 2**21) for m in moments[1:]]
    kappa = [Fraction(0)] * (K + 1)
    for n in range(1, K + 1):
        kappa[n] = moments[n] - sum(math.comb(n - 1, k - 1) * kappa[k] * moments[n - k] for k in range(1, n))
    return kappa, {k: float(kappa[k]) / float(kappa[2]) ** (k / 2) for k in range(4, K + 1, 2)}


kappa, std = cumulants(W1)
variance = BLOCK * kappa[2]
print(f"variance of a nonce coordinate {variance}; odd cumulants vanish: {all(kappa[k] == 0 for k in range(1, K, 2))}")
print("standardized cumulants of an entry:", ", ".join(f"k{k} {v:.2e}" for k, v in std.items()))
print(f"control, with one weight changed from -16632 to -16000: k4 {cumulants(W1[:3] + [-16000] + W1[4:])[1][4]:.2e}")

# The noise E is J times a number of 6,144 values, plus four uniform numbers of 31 bits.
J, unit = 2**31, 6 * int(variance)
cut = [int(mp.nint(mpf(2)**46 / (1 + exp(mpf(2**i * J) / unit)))) for i in range(11)]
w = exp(-mpf(2**42) / unit)
top = [int(mp.nint(mpf(2)**46 * x / (1 + w + w * w))) for x in (w + w * w, w * w)]
mass = np.array([1], dtype=LD)
for c in cut:
    p = LD(c) / LD(2**46)
    mass = np.concatenate([mass * (1 - p), mass * p])
p1, p2 = LD(top[0] - top[1]) / 2**46, LD(top[1]) / 2**46
mass = np.concatenate([mass * (1 - p1 - p2), mass * p1, mass * p2])
below = np.concatenate([[LD(0)], np.cumsum(mass)])


def cdf(x):
    """Pr[E < x], with the four uniform numbers in their continuous form (an error of order 2^-62)."""
    x = x - LD(0.5)
    i = np.floor(x / J).astype(np.int64)
    total = below[np.clip(i - 4, 0, 6144)]
    for k in range(5):
        j = i - k
        t = (x - j.astype(LD) * J + 2) / J
        share = sum((-1)**n * math.comb(4, n) * np.maximum(t - n, 0)**4 for n in range(5)) / 24
        total = total + np.where((j >= 0) & (j < 6144), mass[np.clip(j, 0, 6143)] * np.minimum(share, 1), 0)
    return total


def accept(v, lo, hi, theta):
    """Pr[b = 1 | v, theta]: theta + E must lie in v less an admitted cell."""
    total, shift = np.zeros(len(v), dtype=LD), LD(theta) * unit
    for j in range(120):
        least, most = (v - (min((j + 1) * 2**37, P) - 1)) % P, (v - j * 2**37) % P
        admitted = (least <= most) & (lo <= least) & (most < hi)
        total += np.where(admitted, cdf(most.astype(LD) + 1 - shift) - cdf(least.astype(LD) - shift), 0)
    return total


def ramp(x):
    """E[max(0, x - E)]."""
    t = (LD(x) - np.arange(6144, dtype=LD) * J + 2) / J
    inner = sum((-1)**n * math.comb(4, n) * np.maximum(np.minimum(t, 4) - n, 0)**5 for n in range(5)) / 120
    return (mass * np.where(t > 4, t - 2, inner)).sum() * J


def mean_accept(lo, hi):
    """Pr[b = 1] at theta = 0: a mask at distance u from the start of a cell of width w passes if lo + w - 1 <= E + u < hi."""
    total = LD(0)
    for width, count in ((2**37, 119), (P - 119 * 2**37, 1)):
        total += count * sum(sign * (ramp(x + 0.5) - ramp(x + 0.5 - width)) for sign, x in ((1, hi), (-1, lo + width - 1)))
    return float(total / P)


def tail(t, s, z):
    """E[exp(t Z); Z > z] for Z normal with mean -s^2/2 and deviation s, where z is in units of theta."""
    mean = -s * s / 2
    return mp.exp(t * mean + t * t * s * s / 2) * mp.erfc((z - mean - t * s * s) / (s * mp.sqrt(2))) / 2


for name, lo, hi, B in ROWS:
    v = np.arange(0, P, P // 2003, dtype=np.int64)
    p0 = accept(v, lo, hi, 0)
    mean = mean_accept(lo, hi)
    t_max, t_cap = (lo - 4 * J) / unit, (3 * 2**42 - hi) / unit
    few = v[::8]
    error = max(float(abs(accept(few, lo, hi, t) / (p0[::8] * np.exp(LD(t))) - 1).max()) for t in np.linspace(-t_cap, t_max, 13))
    print(f"row {name}: mean of b {mean:.6f}; p0(v) from {float(p0.min()):.3f} to {float(p0.max()):.3f}; "
          f"relative gap to p0(v) e^theta under 3e-14 on the grid: {error < 3e-14} (the proof allows 2^-41 = 4.5e-13)")
    outside = float(abs(accept(few, lo, hi, t_max + 0.05) / (p0[::8] * np.exp(LD(t_max + 0.05))) - 1).max())
    print(f"   control, with theta 0.05 above its range: gap {outside:.3f}")
    # Rows of the Hadamard matrix are orthogonal, so the second cumulant drops out of the covariance.
    mix = (std[4] * B**4 / (4 * BLOCK) + std[6] * 90 / 720 * B**6 / BLOCK**2 + std[8] * 1470 / 40320 * B**8 / BLOCK**3)
    spread = math.sqrt(math.exp(B * B) - 1)
    clipped = mp.sqrt(tail(2, B, t_max) - 2 * mp.exp(t_max) * tail(1, B, t_max) + mp.exp(2 * t_max) * tail(0, B, t_max))
    rest = 2**-41 * mean * math.exp(B * B / 2) + 0.738 * float(clipped) + float(mp.sqrt(mp.erfc((t_cap - B * B / 2) / B / mp.sqrt(2))))
    scale = mean * (1 - mean)
    print(f"   correlation of two accept bits of a block: {mean**2 * mix / scale:.1e} from the mix, and at most "
          f"{(2 * mean * spread * rest + rest**2) / scale:.1e} from the errors of the test (normal tails)")
    print(f"   with any joint normal law of the two thetas it is at most {mean**2 * spread**2 / scale:.4f}")
print(f"correlation of the squared norms of y' in two attempts of a block: {std[4] * 1536 / (2 * BLOCK):.1e}")
