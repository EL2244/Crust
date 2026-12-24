"""Which premises of the controls and honest runs in lean/Rime/Witness real primitives can meet.

Run: python3 control_stops.py [KEYS]   (default 1,000 keys a row; a few minutes on one core)
Part 1 takes the masked rows with N > T from the Lean tables. The key check is the floating-point one of _keycheck.py.
Part 2 counts expected failures, with SHAKE as a random function and passes of the signer as independent trials.
"""
import re
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, log2
from pathlib import Path

import numpy as np

from _keycheck import draw, spectra, statistic, weights
from _mldsa import SETS

LEAN = Path(__file__).resolve().parents[3] / "lean" / "Rime"
ROW = r"⟨(\d), (\d), \.(?:uniform|gauss (\d+) (\d+)), \d+, \d+, \d+, \d+, (\d+), (\d+), (-\d+), \d+⟩"
keys = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
held = []


def check(label, ok):
    held.append(bool(ok))
    print("ok  " if ok else "FAIL", label)


print("1. shares of the last party: one draw for all pieces, and independent draws")
for name, path in ((65, "Model/Rows.lean"), (87, "Mldsa87/Model/Rows.lean")):
    ps, seen = SETS[name], set()
    for m in re.finditer(ROW, (LEAN / path).read_text()):
        t, n, v1, v2, nom, nu, off = (int(x or 0) for x in m.groups())
        if n == t or (t, n, v1, nom) in seen:
            continue
        seen.add((t, n, v1, nom))
        dist, rng = (v1 / 256, v2 / 256) if v1 else None, np.random.default_rng(1000 * name + 100 * t + 10 * n + bool(v1))
        last = [i == n - 1 for s in combinations(range(n), t) for i in s]
        w, count = weights(t, n)[last], comb(n, t - 1)
        fails = lambda pieces: statistic(ps, spectra(ps, pieces, w) / nom, nu).max() > -off / 2**30
        same = sum(fails(np.repeat(draw(ps, dist, 1, rng), count, axis=0)) for _ in range(100))
        apart = sum(fails(draw(ps, dist, count, rng)) for _ in range(keys))
        # the check needs tau nu Xi_0 <= -off; xi0 is the mean Xi_0 of the longest share when one piece is repeated
        xi0 = np.mean([spectra(ps, np.repeat(draw(ps, dist, 1, rng), count, axis=0), w).mean(axis=1).max() for _ in range(100)]) / nom
        room = -off / 2**30 / (ps.tau * nu * xi0)
        check(f"ML-DSA-{name} {t} of {n} {'Gaussian' if v1 else 'stock'}: one draw fails {same} of 100 and must have at most "
              f"{room:.2f} of the typical energy; independent draws fail {apart} of {keys}", same == 100 and room < 0.7 and apart <= keys / 40)

print("2. log2 of the expected number of failing inputs")


def ball(size, tau):
    """log2 of the chance that SampleInBall does not end within size bytes."""
    p = [Fraction(1)] + [Fraction(0)] * tau
    for _ in range(size - 8):
        a = [Fraction(256 - tau + k + 1, 256) for k in range(tau)] + [Fraction(0)]
        p = [p[k] * (1 - a[k]) + (p[k - 1] * a[k - 1] if k else 0) for k in range(tau + 1)]
    return log2((1 - p[tau]).numerator) - log2((1 - p[tau]).denominator)


# The crate's ML-DSA-87 gives up after 1,000 passes (3.85 on average, FIPS 204, Table 1) or when SampleInBall passes 256 bytes.
cap, cut = 1000 * log2(1 - 1 / 3.85), log2(3.85) + ball(256, 60)
sign, kem = cut + log2(1 + 2 ** (cap - cut)), -174  # ML-KEM-1024: FIPS 203, Table 1, rounded up
print(f"   one call: signer {sign:.1f} (cap on passes {cap:.1f}, cut stream {cut:.1f}), decapsulation {kem}")
# A run at N <= 8 holds under 64 digests to sign, 64 values of coins and 64 seeds of the KEM.
x = 256 + 6 + 6 + 1 + sign
check(f"signer, all keys, 64 digests, 64 values rnd, two contexts: {x:.1f}, under -60", x < -60)
x = 6 + 6 + kem
check(f"decapsulation, 64 seeds and 64 coins: {x}, at most -162", x <= -162)
bits = lambda x: log2(x.numerator) - log2(x.denominator)
tail = lambda n, need, a: bits(sum(comb(n, k) * a**k * (1 - a) ** (n - k) for k in range(need)))
uniform = lambda n: tail(n, 256, Fraction(8380417, 2**23))
x = 256 + log2(56) + uniform(336)
check(f"keys that never sign, ExpandA cut at 336 candidates, all keys: {x:.1f}, under -280", x < -280)
x = 256 + tail(2048, 2048 - 96, Fraction(8380417 - 8194, 8380417))  # t1 is 0 or 1023 at 8,194 values of t
check(f"keys that never sign, refused as blank, t taken as uniform, all keys: {x:.1f}, under -150", x < -150)
x = 256 + 6 + 6 + 1 + log2(3.85) + ball(221, 60)
check(f"control: the same count of signatures at the least bound of FIPS 204 on SampleInBall (221 bytes): {x:.1f}, above 0", x > 0)
x = 256 + log2(56) + uniform(298)
check(f"control: keys that never sign at the least bound on ExpandA (298 candidates): {x:.1f}, above 0", x > 0)
x = 256 + 512 + 256 + sign
check(f"control: signer, all keys, digests and rnd: {x:.1f}, above 0", x > 0)
x = 256 + 256 + kem
check(f"control: decapsulation, all seeds d and coins: {x}, above 0", x > 0)
sys.exit(0 if all(held) else 1)
