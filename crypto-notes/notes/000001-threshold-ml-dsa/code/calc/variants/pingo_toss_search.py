"""The search among tosses if step 4 of proofs/pingo.md takes T coefficients in place of f + 1.

Run: python3 pingo_toss_search.py   (under a minute)
The coordinator tries tosses and keeps an attempt on which the cheaters' best total is high. A release at a low honest total, coin included, then leans
on the honest rest. The count is of tossed attempts, until a weighted mean of releases has an error of 0.15 on the second part of this rest.
One attempt is kept for each pool, so at most 2^62 are kept. Control: a level that is a quarter lower falls under 2^90.
"""
from functools import reduce
from math import ceil, log2

import numpy as np

from _adaptive import F, ROWS
from _pingo import margin
from _shared_lack import STEP, add, cheater, honest


def search(name, top):
    """log2 of the tossed attempts with no cap on the kept ones, and with the cap; log2 of the kept attempts that cost one bit more than no cap."""
    (t, _, a), b = map(int, name.split()[1:]), ROWS[name][0]
    f = min(F[t], a - 1)
    (start, mass), (low, bad) = reduce(add, [honest(b)] * (a - f)), reduce(add, [cheater(b, margin(b), 1)] * f)
    n = start + np.arange(len(mass))
    w = mass * np.exp(STEP * n)
    centre, upto = (w * n).sum() / w.sum(), np.cumsum(w)
    lean = np.where(n > centre, np.append(np.cumsum((w * (n - centre))[::-1])[::-1][1:], 0), -np.cumsum(w * (n - centre))) / np.maximum(upto, 1e-300) * STEP / ((a - f) * b * b)
    tail = np.append(np.cumsum(bad[::-1])[::-1], 0)
    need, gain = np.clip(ceil(top / STEP) - n - low, 0, len(bad)), (1 - 2**(-1 / 256)) * 2.0**(-n / 256) * upto * lean**2
    tries = [(log2(ROWS[name][4]**2 * (a - f) / a / 49 / 0.15**2 / (gain * tail[np.maximum(need, k)]).sum()), log2(tail[k])) for k in range(len(bad)) if tail[k] > 1e-200]
    return tries[0][0], min(x for x, y in tries if x + y <= 62), min(x + y for x, y in tries if x <= tries[0][0] + 1)


print("row | level | log2 of the tossed attempts: no cap; at most 2^62 kept | log2 of the kept attempts at one bit more")
found = [search(name, row[1]) for name, row in ROWS.items()]
for (name, row), x in zip(ROWS.items(), found):
    print(f"{name} | {row[1]:.2f} | {x[0]:.1f}; {x[1]:.1f} | {x[2]:.1f}")
print("all rows: " + "; ".join(f"{min(x):.0f} to {max(x):.0f}" for x in list(zip(*found))[:2]))
lower = max(search(name, 0.75 * row[1])[0] for name, row in ROWS.items())
print(f"control, levels a quarter lower: at most {lower:.0f}")
assert lower < 90 < min(x[0] for x in found)
