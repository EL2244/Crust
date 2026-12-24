"""The batched token of ideas/test-split/batched-tokens.md, plain form at 3 of 5: bound on the stacked digits, widths of the
hinted instance and bytes for B messages in one request.

Run: python3 batched_widths.py   (about three minutes)

The bound lam on the squared largest singular value, over all roots, is set so that random digits pass as often as
under the bound of a single token. At B = 1 and 4 it is the bound behind the instance that the file on margins prices.
The widths follow by the formulas of one_round.py at B K attempts, also outside the ranges that it checks for the
integer test (K at most m, and lam under 2^19).
"""
from math import ceil, floor, sqrt

import numpy as np

from one_round import ROWS, lam_plus

ROW = next(r for r in ROWS[13] if r.name == "3 of 5")
SIZES, DRAWS = (1, 2, 4, 8, 16, 32, 38, 39, 40), 500
PRICED = {1: ROW.lam, 4: 328800}
rng = np.random.default_rng(1)
bases, twist = np.array(ROW.bases * 8).reshape(1, -1, 1), np.exp(1j * np.pi * np.arange(256) / 256)


def norms():
    """One request that grows slot by slot: the squared norm of its digits at each size."""
    gram, out = 0, []
    for b in range(1, SIZES[-1] + 1):
        digits = rng.integers(0, bases, (ROW.K, ROW.m, 256)) - bases // 2
        u = np.fft.fft(digits * twist)[:, :, 1:129].transpose(2, 0, 1)  # one root of each conjugate pair
        gram = gram + u.conj().transpose(0, 2, 1) @ u
        if b in SIZES:
            out.append(np.linalg.eigvalsh(gram)[:, -1].max())
    return out


def widths(lam, b):
    """sigma_0 of both parts, rounded down, or None where the step to integer errors has no room."""
    out = []
    for vx, vc, part, unit in zip(ROW.vx, ROW.vc, ROW.part, (10, 100)):
        a2 = 1 / (1 / (vc - float(part) ** 2) + float(lam_plus(lam, b * ROW.K, ROW.bases)) / (vx - 10))
        if a2 < 16:
            return None
        out.append(floor(unit * sqrt((a2 + sqrt(a2 * a2 - 16 * a2)) / 2)) / unit)
    return tuple(out)


found = np.array([norms() for _ in range(DRAWS)])
rate = (found[:, 0] <= ROW.lam).mean()
print(f"a single token passes its bound {ROW.lam} at the rate {rate:.2f}")
print(f"control: two slots pass the bound of one at the rate {(found[:, 1] <= ROW.lam).mean():.2f}")
print("B | lam | pass rate | widths of the hinted instance | kB of the token for each message")
for b, column in zip(SIZES, found.T):
    lam = PRICED.get(b) or 1000 * ceil(np.quantile(column, rate) / 1000)
    print(f"{b} | {lam} | {(column <= lam).mean():.2f} | {widths(lam, b) or 'none left'} | {(128 + 2560 * ROW.K * b + 4608 * ROW.m) / b / 1000:.1f}")
