"""Simulates the fold (z, Z) of honest rows at the size of Section H, with and without signs."""
import numpy as np
from sizes import *

rng, KAPPA, RUNS = np.random.default_rng(1), 311, 8
phi = np.array(remainders(), dtype=np.float64)
hankel = phi[np.add.outer(np.arange(LAM), np.arange(LAM))]  # [a, b, n]
sign = lambda *s: rng.integers(0, 2, s) * 2.0 - 1
bits = lambda *s: rng.integers(0, 2, s).astype(np.float64)


def phases():
    """A bit plus twice the noise: rounding under a ternary key, and Gaussian noise up to SIGMA in all."""
    s = rng.integers(-1, 2, COLS)
    tw = np.exp(1j * np.pi * np.arange(COLS) / COLS)
    r0, r1 = rng.random((ROWS, COLS)) - .5, rng.random((ROWS, COLS)) - .5
    e = r0 - (np.fft.ifft(np.fft.fft(r1 * tw) * np.fft.fft(s * tw)) / tw).real
    print_once(f"log2 deviation of the phase from rounding alone: {np.log2(2 * e.std()):.1f}")
    return bits(ROWS, COLS) + 2 * np.rint(e + rng.normal(0, np.sqrt(SIGMA ** 2 / 4 - e.var()), e.shape))


seen = set()
def print_once(x):
    if x not in seen:
        seen.add(x); print(x)


worst = {}
for _ in range(RUNS):
    mu, u, v = phases(), bits(KAPPA, ROWS), bits(KAPPA, COLS)
    res = {"z, signs": ((u * sign(ROWS)) @ mu * v) @ sign(COLS), "z, no signs": (u @ mu * v).sum(1)}
    for name in ("Z, coefficient signs", "Z, row signs", "Z, no signs"):
        sa = sign(LAM, ROWS) if name[3] == "c" else sign(ROWS) if name[3] == "r" else 1
        sb = sign(LAM, COLS) if name[3] == "c" else sign(COLS) if name[3] == "r" else 1
        forms = []
        for _ in range(3):  # in each form a row has one weight per lane, and a copy has one weight
            g, t = np.repeat(bits(LAM, COPIES), LANES, 1) * sb, 0
            for lane in range(LANES):
                t = t + (bits(LAM, ROWS) * sa) @ mu[:, lane::LANES] @ g[:, lane::LANES].T
            forms.append(np.einsum("ab,abn->n", t, hankel))
        res[name] = np.concatenate(forms)
    for k, x in res.items():
        worst.setdefault(k, []).append(np.abs(x).max())
print(f"{ROWS} rows of {COLS} phases; log2 of the largest entry, least and greatest over {RUNS} runs")
for k, x in worst.items():
    print(f"  {k}: {np.log2(min(x)):.1f} to {np.log2(max(x)):.1f}")
