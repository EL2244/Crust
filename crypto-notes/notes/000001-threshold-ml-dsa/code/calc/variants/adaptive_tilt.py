"""The tilt and the loss of proofs/pingo-adaptive.md: parties that fall after the toss move a score by s units at most.

Run: python3 adaptive_tilt.py   (about a minute)
"""
from fractions import Fraction
from math import comb, log, log2

import numpy as np

from _adaptive import *
from _pingo import KAPPA, NORM, margin
from _shared_lack import CUT, STEP, WINDOW, beyond, high, low, totals

QS, QP, QA, QO, EPS, EDGE = 2.0**64, 2.0**62, 2.0**72, 2.0**60, 2.0**-42.7, 2.0**-87.99
mass = [Fraction(comb(32, g), 2**32) for g in range(33)]
J = sum(float(b - a) * log(b / a) for a, b in zip(mass, mass[1:]))
moved = lambda x, by: (x[0] + by, x[1])


def cases(a, f, b, s):
    """For each count of cheaters at the toss, the two totals moved by s for each signer that can still fall."""
    return [(moved(u, min(f - c, a - c - 1) * s), moved(d, min(f - c, a - c - 1) * s)) for c, (u, d) in enumerate(totals(a, min(f, a - 1), b, margin(b)))]


lack = lambda sums, top, n: [(1 + 1e-5) * QA * (high(u, top) + low(d, top, n)) for u, d in sums]
OLD_SUM = dict(direction=(NORM + 8)**2 / 4.0**9, rank=1, wrap=1, shell=1, radius=1.01, pad=1, product=0.97, gap_and_root=5.88, parity=13, carry=1,
               norm_squares=4, rank_root=3, rank_squares=3.47, radius_squares=4.41, pad_squares=1.97, gap_second=2.43, gap_rest=2.43)
RADII = sum(max(c - lo, hi - c)**2 / 4.0**m for (lo, hi), c, m in zip(ENDS12, CENTRES, SIZES16))
PROOF, NEW_PROOF = sum(OLD_SUM.values()), sum((OLD_SUM | dict(rank_root=0.25, rank_squares=1.01)).values()) + RADII
HALVED, COUNT = PROOF / 2 + sum(n / 2 / 4.0**m for m, n in OLD.values()), sum(n for _, n in NEW.values())


def loss(c0, z, a, f, eta, uses=QS, level=192):
    """Bits lost at an advantage of 2^-level, with all statistical terms at zero and the best two orders."""
    sampler = QA * a * 2.0**-81.6 + 2.0**-60 + QS * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    inner = lambda x: z + a * QA * CUT + (2 * a + 2) * QA * 2.0**-109 + 0.51 * uses * x * EPS**2 + (1 - 1 / x) * (log(eta) - level * log(2))
    core = sampler + (1 - 2.0**-14) * min(inner(x) for x in np.geomspace(2, 2**28, 3000))
    return min(x * c0 + 2.0**-9 + (1 - 1 / x) * core for x in np.geomspace(2, 2**12, 3000)) / log(2) + level


print(f"1. A proof has {COUNT} entries; the radii add {RADII:.2f} to the sum of D^2 / 4^m, which is {NEW_PROOF:.1f} in place of {PROOF:.1f}")
print("2. Row | s | 2^72 (Z - 1): static (control, s = 0), adaptive, cheaters at the toss in the worst case | least level and chain in the static budget,"
      " attempts added | total beyond 7.3 nats")
PRINTED = [0.245, 0.127, 0.131, 0.162, 0.190, 0.155, 0.225, 0.146, 0.194, 0.196, 0.224, 0.242, 0.218, 0.207, 0.196, 0.261]
found = {}
for (name, (b, top, n, *_)), printed in zip(ROWS.items(), PRINTED):
    t, a = int(name.split()[1]), int(name.split()[3])
    f, s = F[t], slack(b)
    plain, sums = max(lack(cases(a, f, b, 0), top, n)), cases(a, f, b, s)
    z = lack(sums, top, n)
    level = next(x / 100 for x in range(round(100 * top), 800) if max(high(u, x / 100) for u, _ in sums) * QA <= 0.265)
    chain = next(m for m in range(n, 40) if max(low(d, level, m) for _, d in sums) * QA <= 0.01)
    far = max(max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in sums), 2.0**-900)
    found[name] = plain, max(z), max(lack(sums, level, chain))
    print(f"   {name} | {s} | {plain:.3f}, {max(z):.3f}, {int(np.argmax(z))} | {level:.2f}, {chain}, {100 * np.expm1(level - top):.0f}% | 2^{log2(far):.0f} or less")
    v0, v1 = np.ceil(level / STEP), np.ceil((level + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    assert min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP > 7.39 and max(lack(sums, level, chain)) + a * QA * CUT <= 0.28
    assert abs(plain - printed) < 6e-4 and far < 2.0**-352 and chain * log(2) + 7.3 < (8192 + np.ceil(level / STEP)) * STEP

print("3. Row | log2 c0 static, adaptive | bits lost: static (control), adaptive at the printed level, at the least level, with all 2^72 attempts counted for the coin's ripple")
LOSS = [0.51, 0.34, 0.35, 0.40, 0.46, 0.41, 0.53, 0.42, 0.53, 0.56, 0.49, 0.51, 0.48, 0.47, 0.47, 0.59]
every = []
for (name, (b, *_)), printed in zip(ROWS.items(), LOSS):
    kind, t, a = name.split()[0], int(name.split()[1]), int(name.split()[3])
    f, sets, kappa = F[t], (6 if kind == "planes" else 1 if a == t else a), (b * 2**14 / STEP / 7)**2 / 4.0**KAPPA[0]
    old = 0.51 * J * (QS * max(min(a, t - f) * PROOF, a * HALVED) + QP * sets * max((t - f) * kappa, t * (kappa / 2 + 64 / 4.0**14))) / 4.0**43
    new, pieces = 0.51 * J * (QS * a * NEW_PROOF + QP * sets * t * kappa) / 4.0**43, QS * a * COUNT + QP * t * sets * 128
    eta, (plain, z, z2) = 1 + 2.0**-13.9 if kind == "ramp" else 1, found[name]
    row_ = [loss(old, plain, a, f, eta), loss(new, z, a, f, eta, QS + f * QO), loss(new, z2, a, f, eta, QS + f * QO), loss(new, z, a, f, eta, QA)]
    every.append(row_)
    print(f"   {name} | {log2(old):.1f}, {log2(new):.1f} | " + ", ".join(f"{x:.2f}" for x in row_))
    assert abs(row_[0] - printed) < 6e-3 and 2 * pieces * EDGE < 2.0**-9
print("   ranges: " + "; ".join(f"{min(x):.2f} to {max(x):.2f}" for x in zip(*every)))

print("4. Control: the radius and the shell are chosen after the challenge, and one constant covers all that f late falls can add, but for 2^-160")
for name in ("ramp 7 10 4", "ramp 17 25 17"):
    b, top, n = ROWS[name][:3]
    t, a = int(name.split()[1]), int(name.split()[3])
    x = np.arange(0, 40 * b / STEP)  # the least that a fall adds is the way back from a negative score to zero
    one = np.exp(-(x * STEP / b)**2 / 2) * STEP / b / (2 * np.pi)**0.5
    one[0] += 1 - one.sum()
    total = np.ones(1)
    for _ in range(min(F[t], a - 1)):
        total = np.convolve(total, one)
    wide = int(np.argmax(total[::-1].cumsum()[::-1] < 2.0**-160))
    sums = [(moved(u, wide), d) for u, d in totals(a, 0, b, margin(b))]
    level = next(y / 100 for y in range(round(100 * top), 900) if max(high(u, y / 100) for u, _ in sums) * QA <= 0.265)
    print(f"   {name}: {wide * STEP:.2f} nats, level {level:.2f} in place of {top:.2f}, {np.exp(level - top):.1f} times the attempts")
    assert level > top + 1
print(f"5. Additive terms: a late virtual score misses the tolerance 2^{log2(8 * QO) - 159:.0f}; with all attempts 2^{log2(8 * QA) - 159:.0f};"
      f" a foreign leaf under an unread mask is short 2^{257 * log2(16401 * float(max(mass)) / 2.0**52):.0f};"
      f" 65 heavy draws at the printed levels 2^{65 * log2(max(x[1] for x in found.values()) * np.e / 65):.0f}")
calls, pieces = 2.0**-253 + 2 * 2.0**-254 + 3 * 2.0**-256 + 2 * 2.0**-384 + 2.0**-429, 17 * 19 * comb(16, 8) + 17 * 9 * (comb(16, 8) + comb(17, 8) + comb(17, 2))
fixed = 2.0**-219 + (2 * QS * 17 + 8 * QO) * 2.0**-159 + QS * 2.0**-226 + QA * 8 * 2.0**-169.9 + QA * 2.0**-350 + QA * 2.0**-368 + 2.0**-376
print(f"   at 17 signers: per call in Game 4 2^{log2(calls):.2f}; pieces and pads in the field per block 2^{log2(pieces):.2f}, which cost 2^{log2(2 * 19 * pieces) - 255:.2f};"
      f" terms free of calls 2^{log2(fixed):.1f}")
assert calls < 2.0**-251.7 and pieces < 2**23.5 and 2 * 19 * pieces * 2.0**-255 < 2.0**-226
