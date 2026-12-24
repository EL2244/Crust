#!/usr/bin/env python3
# python3 attacks-pingo-second-leaf.py            (some seconds)
# What a second leaf under the same rotation does to Z - 1 of proofs/pingo.md (section 8). A cheater that holds a and -a
# picks the sign after the challenge, so its extremes read the size of the cosine in place of its positive part.
import importlib
import json
import sys
from pathlib import Path

import numpy as np

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
sys.path.insert(0, str(EXPLORE))
lack = importlib.import_module("_shared_lack")
ROWS, F = json.loads((EXPLORE / "_pingo_rows.json").read_text()), {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}
margin = lambda b: lack.STEP + 0.0236 * b + 1e-5


def both(one):
    """The masses with both signs: the half at the lowest value, which a negative cosine gives, moves to the values above."""
    start, m = one
    return start, np.append(2 * m[0] - 1, 2 * m[1:])


def tilt(active, most, b, top, n, second):
    """Z - 1: the largest lack over 0 to 'most' cheaters, of whom up to 'second' hold a second leaf."""
    up, down = lack.honest(b, lack.DITHER), lack.honest(b, -lack.DITHER)
    sides = []
    for single, sign in ((up, 1), ((-(down[0] + len(down[1]) - 1), down[1][::-1]), -1)):
        bad, row = lack.cheater(b, margin(b), sign), []
        for k in range(most + 1):
            total = (0, np.ones(1))
            for part in [single] * (active - k) + [both(bad)] * min(k, second) + [bad] * max(k - second, 0):
                total = lack.add(total, part)
            row.append(total)
        sides.append(row)
    return max(lack.high(u, top) + lack.low(d, top, n) for u, d in zip(*sides))


print("Row | 2^72 (Z - 1) with one leaf | factor if one cheater has a second leaf | factor if all cheaters have one")
one, each = [], []
for name, (b, top, n, *_) in ROWS.items():
    t, a = int(name.split()[1]), int(name.split()[3])
    most = min(F[t], a - 1)
    z = [tilt(a, most, b, top, n, s) for s in (0, 1, most)]
    one.append(z[1] / z[0])
    each.append(z[2] / z[0])
    print(f"{name} | {2.0**72 * z[0]:.3f} | {one[-1]:.2f} | {each[-1]:.1f} with {most} cheaters")
print(f"one cheater: {min(one):.2f} to {max(one):.2f}; all cheaters: {min(each):.1f} to {max(each):.0f}")
printed = [line.split(" | ")[1].split(";")[0] for line in (EXPLORE / "pingo_tilt.out").read_text().splitlines()[2:18]]
again = [f"{(1 + 1e-5) * 2.0**72 * tilt(int(k.split()[3]), min(F[int(k.split()[1])], int(k.split()[3]) - 1), *v[:3], 0):.3f}" for k, v in ROWS.items()]
print("control: the values with one leaf are those of pingo_tilt.py:", "yes" if printed == again else "WRONG")
b, rng = ROWS["ramp 5 7 3"][0], np.random.default_rng(1)
cos = rng.standard_normal(2_000_000)
cos /= np.sqrt(cos**2 + rng.chisquare(256, cos.size))
reach = b * (1 + 2.0**-10) * lack.ENDS[rng.choice(16, cos.size, p=lack.CHANCE)]
drawn = np.floor((margin(b) - b * b / 2 + reach * np.abs(cos)) / lack.STEP)
start, mass = both(lack.cheater(b, margin(b), 1))
gap = max(abs((drawn >= x).mean() - mass[x - start:].sum()) for x in range(start, start + 100))
print(f"control: the masses with both signs against 2,000,000 draws, the largest gap of a tail is under 0.002:", "yes" if gap < 0.002 else "WRONG")
