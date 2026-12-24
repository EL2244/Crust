"""Figures and checks for proofs/moulin-signing-false-value.md.

Run: python3 false_value.py
"""
import random
from math import comb, erfc, exp, log2, pi, sqrt

import numpy as np

P = 240 * 8380417 * 2**13 + 1
VAR, J, OMEGA, CELL, LO, HI = 472433829120, 2**31, 3 * 2**42, 2**37, 1341888974713, 10705314658420
U = 6 * VAR
TH = (35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929, 34757904388039, 34331561979729,
      33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763, 2514429550063)
Phi = lambda x: erfc(-x / sqrt(2)) / 2
phi = lambda x: exp(-x * x / 2) / sqrt(2 * pi)
good = []


def check(name, ok, *values):
    good.append(ok)
    print("ok  " if ok else "FAIL", name, *values)


def admitted(v):
    ends = ((CELL * j, min(CELL * (j + 1), P)) for j in range(120))
    return frozenset(j for j, (lo, hi) in enumerate(ends) if LO <= (v - hi + 1) % P <= (v - lo) % P < HI)


def noise_cdf():
    """Pr[E < x] on a grid of step J/16, from the thresholds and four uniform summands."""
    mass = np.array([1.0])
    for i in range(11):
        p = TH[i] / 2**46
        mass = np.concatenate([mass * (1 - p), mass * p])
    top = (1 - TH[11] / 2**46, (TH[11] - TH[12]) / 2**46, TH[12] / 2**46)
    mass = np.concatenate([mass * t for t in top])
    x = np.arange(65) / 16
    hall = sum((-1) ** k * comb(4, k) * np.clip(x - k, 0, None) ** 4 for k in range(5)) / 24
    spikes = np.zeros(16 * len(mass))
    spikes[::16] = mass
    return np.concatenate([[0.0], np.cumsum(np.convolve(spikes, np.diff(hall)))])


print("1. The bit on a value of the coordinator's choice")
edges = [min(CELL * j, P) for j in range(121)]
sizes = {len(admitted((x + y + k) % P)) for x in edges for y in (LO, HI) for k in (-2, -1, 0, 1)}
check("at each breakpoint a value admits a run of 67 or 68 cells", sizes == {67, 68}, sorted(sizes))
cdf = noise_cdf()
F = lambda x: np.interp(x, np.arange(len(cdf)) * (J / 16), cdf, left=0.0, right=1.0)
z = np.linspace(-9, 9, 3601)
w = np.exp(-z * z / 2)
w /= w.sum()


def chance(beta, h, run):
    theta = beta * z - beta * beta / 2
    return float(w @ (F(U * (h - theta)) + 1 - F(U * (h - theta) - run + P)))


g0 = 1280 * 20 / 3 + 16 * 1536 * 20 / 3
spread = sqrt(256 * (20 / 3) ** 2 * (5 + 256 * 6))
beta = sqrt(100 * 49 * g0 / VAR)
hs = (np.arange(41) / 40 - 0.5) * CELL / U
slope = [(chance(beta * 1.01, h, 68 * CELL) - chance(beta * 0.99, h, 68 * CELL)) / (0.02 * beta) for h in hs]
norm = 1 / (1 - exp(-OMEGA / U))
ideal = [norm * phi(h / beta + beta / 2) for h in hs]
mean = np.mean([chance(beta, h, 68 * CELL) for h in hs])
print(f"half a cell {CELL / U / 2:.4f}, beta at the mean key {beta:.4f}, chance of the bit {mean:.3f}, constant of the density {norm:.4f}")
check("slope in beta on the exact noise, least and largest", min(slope) > 0.3, f"{min(slope):.3f} {max(slope):.3f}")
check("the formula for an exponential from 0 meets it within 3%", max(abs(a / b - 1) for a, b in zip(slope, ideal)) < 0.03)
true = [(w @ (F(HI - U * (b * z - b * b / 2)) - F(LO - U * (b * z - b * b / 2)))) for b in (beta * 0.99, beta * 1.01)]
check("control: on the true window the slope is under 1e-6", abs(true[1] - true[0]) / (0.02 * beta) < 1e-6)
r, squares = random.Random(1), []
while len(squares) < 400:
    c = np.zeros(256, dtype=np.int64)
    c[r.sample(range(256), 49)] = [r.choice((1, -1)) for _ in range(49)]
    s = sum((int(c[j:] @ c[:256 - j]) - int(c[:j] @ c[256 - j:])) ** 2 for j in range(1, 128))
    if s <= 1250:
        squares.append(s / 127)
info = np.mean(np.square(slope)) * (100 / (VAR * beta)) ** 2 * np.mean(squares) / (mean * (1 - mean))
spread0 = sqrt((1280 + 256 * 1536) * (708 / 9 - (20 / 3) ** 2))
info0 = np.mean(np.square(slope)) * (50 * 49 / (VAR * beta)) ** 2 / (mean * (1 - mean))
print(f"attempts for a standard error of {spread0:.0f}, the spread over keys, on Gamma'_0: 2^{log2(1 / info0 / spread0**2):.1f}")
print(f"on another coefficient, of {spread:.0f}: 2^{log2(1 / info / spread**2):.1f}; of 1/7: 2^{log2(49 / info):.1f}")
check("the value lo_j + W_hi - 1 admits the run that starts at cell j", all(j in a and (j - 1) % 120 not in a for j in range(120) for a in [admitted((CELL * j + HI - 1) % P)]))

print("2. Responses with no test")
width = sqrt(VAR / 40**2 + 2 * 1810**2)
lo, hi = 0.0, 9.0
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if (1 - 2 * Phi(-mid)) ** 1536 < 0.5 else (lo, mid)
print(f"width {width:.0f}; all 1,536 coefficients round rightly with chance 1/2 at {hi:.2f} errors, after 2^{log2((2 * hi * width) ** 2 / 49):.1f} responses")
print("all checks hold" if all(good) else "a check failed")
