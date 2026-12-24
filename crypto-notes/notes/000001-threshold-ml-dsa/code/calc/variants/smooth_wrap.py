"""A smooth lock that keeps the wrap gives the seed away (ideas/test-hidden/graupel-smooth.md, "The lock must remove the wrap", and its Figure 1).

Run: python3 smooth_wrap.py   (about a minute)
The seed has 4,096 coefficients, each 1 or -1 with chance 1/16. The mask of an attempt is the real number r = <a, k> + a0, for a public
vector a and offset a0 with entries uniform on [-1/2, 1/2), and the parties open v = h + r modulo 1, for h = (theta + E)/5.5.
The lock opens where its input is near 0, here under 2^-16. The input is the gap h + r - v, or h + saw(r - v) for the periodic saw of
_smooth_saw.txt, which _smooth_saw.py makes. The coordinator reports v truly, keeps the attempts that release, and solves
<a, k> + constant = v - a0 by least squares, with h as the noise.
Ideal parts: no multipliers are drawn and v carries no further noise. E is exactly exponential, and theta is normal of deviation 0.05, about
the length of c s in deviations of the nonce. The plain gap tests nothing of h, so that play takes an ideal accept test, h in [0.096, 0.815].
Control: under the saw a release does not read the integer part. So <a, k> must keep its variance over releases, and the fit must have no
slope along the seed, each within four errors.
"""
from pathlib import Path

import numpy as np

N, RELEASES, BATCH = 4096, 4300, 2000
COEF = np.loadtxt(Path(__file__).resolve().parent / "_smooth_saw.txt")      # the constant term, then cosine and sine of each frequency
say = lambda good: "ok  " if good else "FAIL"


def saw(t):
    angle = 2 * np.pi * np.outer(t % 1, np.arange(len(COEF)))
    return np.cos(angle) @ COEF[:, 0] + np.sin(angle) @ COEF[:, 1]


def play(seed, wrap):
    rng = np.random.default_rng(seed)
    k = rng.choice([-1, 0, 1], N, p=[1 / 16, 7 / 8, 1 / 16])
    rows, sides, got, tried = [], [], 0, 0
    while got < RELEASES:
        a, a0 = rng.random((BATCH, N)) - 0.5, rng.random(BATCH) - 0.5
        h = (rng.normal(-0.05**2 / 2, 0.05, BATCH) + rng.exponential(1, BATCH)) / 5.5
        r = a @ k + a0
        v = (h + r) % 1
        opens = (abs(h + r - v) < 2**-16) & (h >= 0.096) & (h <= 0.815) if wrap else abs(h + saw(r - v)) < 2**-16
        keep = np.flatnonzero(opens)[: RELEASES - got]
        rows.append(a[keep])
        sides.append(v[keep] - a0[keep])
        got += len(keep)
        tried += BATCH if got < RELEASES else keep[-1] + 1
    m, y, along = np.hstack([np.vstack(rows), np.ones((RELEASES, 1))]), np.concatenate(sides), np.append(k, 0) / (k @ k)
    fit, spread = np.linalg.solve(m.T @ m, np.stack([m.T @ y, along], 1)).T
    error = np.sqrt(((y - m @ fit) ** 2).sum() / (RELEASES - N - 1) * (along @ spread))
    guess = np.rint(fit[:N])
    return tried, int((guess == k)[k != 0].sum()), int(k @ k), int((guess != 0)[k == 0].sum()), fit @ along, error, (m[:, :N] @ k).var() * 12 / (k @ k)


grid = np.arange(2**17) / 2**17 - 1
value, arc = saw(grid), (grid >= -0.7938) & (grid <= -0.1138)
slack = (2 * np.pi * 64) ** 2 * 0.4 / 2**37          # Bernstein's bound on the curvature, over half a step of the grid
print(f"{say(-0.8042 <= value.min() - slack and value.max() + slack <= -0.1065)} the saw of degree {len(COEF) - 1} keeps to [-0.8042, -0.1065]: from {value.min():.5f} to {value.max():.5f}; "
      f"on [-0.7938, -0.1138] it meets its argument within 2^{np.log2(abs(value - grid)[arc].max()):.1f} on the grid")
for wrap, name in ((True, "the plain gap"), (False, "control, the saw")):
    for seed in (1, 2, 3):
        tried, found, weight, false, slope, error, kept = play(seed, wrap)
        blind = abs(slope) < 4 * error and abs(kept - 1) < 4 * (2 / RELEASES) ** 0.5
        print(f"{say(found == weight and false == 0 if wrap else blind)} {name}: {RELEASES:,} releases in {tried:,} attempts give {found} of {weight} nonzero coefficients "
              f"and {false} false ones; slope along the seed {slope:.3f} +- {error:.3f}; <a, k> keeps {kept:.3f} of its variance")
