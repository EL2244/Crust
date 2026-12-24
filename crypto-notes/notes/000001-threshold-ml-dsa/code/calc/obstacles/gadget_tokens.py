"""The computed numbers of proofs/gadget-tokens.md: matrices, rows of parameters, tries of the opening sampler and factors.

Run: python3 gadget_tokens.py
"""
import importlib.util
import os
from math import ceil, comb, e, exp, floor, log, log2, pi, prod, sqrt
from pathlib import Path

import numpy as np

spec = importlib.util.spec_from_file_location("theta", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "short-keys", "_theta.py"))
theta = importlib.util.module_from_spec(spec)
spec.loader.exec_module(theta)

q, gamma2, code, parities = 8380417, 261888, 19, 3
total, key, full = (124000, 24500), (64, 8), 5900000  # Whiteout's set Wide: widths of the summed nonce, of the key, and its budget

# Shifts: ternary vectors of weight 80 in R^5. A difference has a polynomial of squared norm at most 320.
shifts = log2(comb(1280, 80)) + 80
roots = int(128 * log(320) / log(q))
apart = 2 * shifts + log2(comb(1536, 16)) + (6 * (256 - roots) - 16) * log2((4 * (gamma2 + 256) + 1) / q)
print(f"shifts 2^{shifts:.1f}; a difference vanishes at {roots} roots at most; not separating 2^{apart:.0f}; a string is hit with 2^{13 - shifts:.1f}")

theta4 = 2 * sum(exp(-2 * pi**2 * 4 * k * k) for k in range(1, 4))
print(f"one hint costs exp(2^{log2(2816 * 2 * theta4 / (1 - theta4)):.2f}) for a vector")

rng = np.random.default_rng(1)
place = np.arange(256)
sign = np.array([(-1) ** bin(n & (n >> 1)).count("1") for n in place])
twist = np.exp(1j * pi * place / 256)


def at_roots(x):
    return np.fft.ifft(x * twist, axis=-1)[..., :128] * 256


def from_roots(v):
    whole = np.concatenate([v, np.conj(v[..., ::-1])], axis=-1)
    return np.rint((np.fft.fft(whole, axis=-1) / 256 / twist).real).astype(np.int64)


def down(x, places):
    return f"{floor(x * 10**places) / 10**places:.{places}f}"


def passes(bases, coded, bound, n=2000, sign=sign):
    good = 0
    for _ in range(n):
        u = np.concatenate([(rng.integers(0, b, (6, 256)) - b // 2) * (sign if b % 2 == 0 else 1) for b in bases])
        v = at_roots(u)
        power = (abs(v) ** 2).sum(axis=0)
        if coded:
            p = at_roots(rng.integers(0, code, (parities, len(u), 256)))
            parity = (from_roots((p * v).sum(axis=1)) + code // 2) % code - code // 2
            power += (abs(at_roots(parity)) ** 2).sum(axis=0)
        good += power.max() <= bound
    return good / n


rows = [("plain", 4, (31, 33), (26, 6), 0, 3.0), ("plain", 16, (11, 12, 16), (26, 6), 0, 3.0), ("plain", 64, (4, 4, 4, 4, 4, 6), (26, 6), 0, 3.0),
        ("coded", 5, (31, 33), (37.5, 4.7), 3, 2.3), ("coded", 16, (11, 12, 16), (37.5, 4.66), 3, 2.3)]
# The price in gates of MLWE at the widths (25.2, 5.6), which lie above a in the plain rows.
table = (Path(__file__).parents[1] / "margins" / "tables.out").read_text().splitlines()
price = next(float(f[6]) for f in (line.split("|") for line in table) if len(f) == 10 and f[1].strip() == "Flurry's key after hints")
print(f"price of the wider instance: {price}")
worst = -1e9
for form, most, bases, column, dropped, factor in rows:
    coded = form == "coded"
    b = prod(bases)
    step, m = q // b, 6 * len(bases) + parities * coded
    mean = 128 * sum(x * x - 1 if x % 2 else x * x + 2 for x in bases) + 256 * parities * coded * (code * code - 1) // 12
    var = ((total[0] ** 2 - 49 * key[0] ** 2) / most - column[0] ** 2 * mean,
           (total[1] ** 2 - 49 * key[1] ** 2) / most - (column[1] ** 2 + (4**dropped / 12 if dropped else 0)) * mean - step**2 / 12)
    sigma = [int(sqrt(v)) for v in var]
    bound = int(factor * mean)
    a = [min((1 / c**2 + bound / (s * s - 10)) ** -0.5, sqrt(c * c - 4)) for c, s in zip(column, sigma)]
    smooth = theta.dual_sum(sigma[0] / sqrt(2), sigma[1] / sqrt(2))
    worst = max(worst, smooth)
    flat = exp(-pi**2 * sigma[1] ** 2 / step**2)
    tries = (q / (step * b) * (1 + 2 * sum(flat ** (k * k) for k in range(1, 9)))) ** 1536
    size = 48 + 192 * (m * (23 - dropped) + ceil(log2(b + 1)))
    budget = int(49 * full * min(s * s / t**2 for s, t in zip(sigma, total)))
    left = [(1 / k**2 + budget / s**2) ** -0.5 for k, s in zip(key, sigma)]
    print(f"{form}, up to {most} signers: m {m}, step {step}, nonce {sigma[0]}; {sigma[1]}, bound {bound} passed at {passes(bases, coded, bound):.3f}, "
          f"a {down(a[0], 1)}; {down(a[1], 2)}, dual sum 2^{ceil(smooth)}, trials {tries:.4f}, bits of D {ceil(log2(b + 1))}, bytes {size}, B {budget}, "
          f"key left {down(left[0], 2)}; {down(left[1], 2)}, e (Qs + 1) 2^{log2(e * (budget // 49 + 1)):.1f}, 2m Qt (Qu + 1) 2^{log2(2 * m) + 128:.1f} at 2^64 each")
    if not coded:
        print(f"  the term on columns reaches 1 by {price - 128 - log2(2 * m):.0f} bits at these counts, and by {(price + 18 - 44 - log2(2 * m)) / 2:.0f} at 2^44 tokens with requests that grow")
print(f"largest mean of the dual sum 2^{ceil(worst)}")
print(f"control, 64 signers with no signs on even bases: the bound 49152 is passed at {passes((4, 4, 4, 4, 4, 6), False, 49152, 200, 1):.3f}")

# Caps on loops: n calls, each with trials that succeed with chance 1/mean, stop after 1.02 mean n + extra trials.
for mean, extra in ((2, 2**20), (257, 2**24)):
    x = extra / mean
    n = 0.98 * x / 0.0204
    print(f"{mean} trials in the mean: the cap is passed with chance 2^{-(0.02 * n + x)**2 / (2 * (1.02 * n + x)) / log(2):.0f} at most")

# The factor of Theorem 1 at Qt = 2^64, Qu = 2^240, m = 64 and 64 signers.
e1 = 2.0**-598.9
front = 2 * 2.0**64 * (64 * 2.0**-100.4 + 2.0**-238 + 2.0**241 * e1) + (64 * 2.0**240 + 4 * 2.0**64 + 6 * 2.0**240) * e1 + 2 * 2.0**-100.4
print(f"all factors together: 1 + 2^{log2(exp(front) - 1):.1f}")
