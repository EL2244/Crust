"""Serac (proofs/serac.md, section 7, items 6 and 9): a kit that masks twice, and a kit of a key at another scale, on values.

Run:  python3 attacks-serac-kits.py   (under a minute)

Table, key test and challenges are those of variants/moulin_cores_toy.py. Part 1 starts from two values of D on one mask, as row C8 of
variants/serac_variants_inputs.py gets them. Beside f cheaters one piece of the mask of u is hidden, at each size of the group.
Part 2 draws nonces, and computes the chance of a pass from the law of the coin and the cell.
"""
import sys
from pathlib import Path

import mpmath  # noqa: F401 (the toy needs these)
import numba  # noqa: F401

import _mldsa65 as M

toy = Path(__file__).resolve().parents[1] / "variants" / "moulin_cores_toy.py"
exec(toy.read_text().split("def run(")[0], globals().update(__file__=str(toy)) or globals())
rng, gain, step = np.random.default_rng(3), 330 * 2**16 // 480, 480 * q / 2**17
s1, gam = key(rng)
def admitted():
    while (star(c := sample_in_ball(ps, rng.bytes(48)), c)[1:128]**2).sum() > GMAX: pass
    return c


def number():
    """c times its conjugate, and T(c) less the second forms of e_u and of all known pieces."""
    c, hidden = admitted(), rng.integers(0, 2**17, 256); return star(c, c), (int(c @ (330 * q * hidden + (hidden >> 16))) + gain * int(star(c, c) @ gam)) % P
def gamma(pairs, twice):
    """D - D' less the known parts is 330 q times an integer, plus the gain times the difference of two squared lengths, plus small roundings."""
    rows, sides, unit = [], [], gain << 17
    for _ in range(pairs):
        (a, x), (b, y) = number(), number(); gap = (x - y + (not twice) * int(rng.integers(P))) % P
        v = min(((gap << 17) % P + k * P for k in range(-6, 6)), key=lambda v: abs((v + unit // 2) % unit - unit // 2)); rows.append(2 * (a - b)[1:128]); sides.append((v + unit // 2) // unit)
    return int((M.centre(M.solve(np.array(rows), np.array(sides))[0]) == gam[1:128]).sum())
got = gamma(127, True), gamma(127, False)
print("1. Gamma_1 to Gamma_127 from 127 kits that mask twice: %d right; control with a new kit each time: %d" % got)


def lean(scale, t, nu):
    """The mean of a response along its shift, over the shift, under the coin of this scale. The level is the same share of the circle at each scale."""
    own, coin, size = 2**17 / (9 * step), 2**17 / (9 * scale * q / 2**17), nu @ nu
    below = lambda x: np.where(x < .5, 1 - np.exp(-coin * np.clip(x, 0, .5)), 1 - exp(-coin / 2) * (1 - np.clip((x - .5) * 2**12, 0, 1)))
    chance = sum(below(edge + 33 / 64) - below(edge) for edge in (LEVEL[480] / own + (i + .5) / 4096 + (t + size / 2) / 9 / own for i in range(64))) / 64
    return 1 + np.cov(t, chance)[0, 1] / chance.mean() / size
nu = times(admitted(), s1) / step; t = np.concatenate([draw(rng, (2000, 1280)) @ nu for _ in range(50)]); leans = lean(320, t, nu), lean(480, t, nu)
print("2. the lean of a response under the scale 480, over its shift: %.2f with a coin for the scale 320, and %.2f with its own" % (leans[0], abs(leans[1])))
holds = got[0] == 127 and got[1] < 3 and abs(leans[0] + .5) < .03 and abs(leans[1]) < .02
print("all checks hold:", holds)
sys.exit(0 if holds else 1)
