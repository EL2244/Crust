#!/usr/bin/env python3
"""What part (b) of the Lean bound for Graupel's key generation under adaptive corruption gains on part (a), with keys from the KEM.

Run: python3 adaptive-graupel-way-back.py
It serves the part of proofs/adaptive-graupel.md on the Lean model, Theorem B. It evaluates the two bounds for one committee and one start of each party, as
lean/Graupel/Adaptive/Keygen/Statement defines them: part (a) is Made.Holds with RoundsKeyed.total, and part (b) is KeyedBack.MadeWith with
RoundsBack.limit. Advantages are set to the values that each line names, so nothing here prices a problem. The share of keys that pass
the key test is the proved 3/4 or the sampled one of graupel/accept_rate.out. The norm bit is 0 at the proved rate 1/39 (Rare.lean there) or at the
2^-13 that the proof takes. The first lines compare the formulas with the sizes that Lean proves for them. Paths are under lean/Graupel.
"""
import re
from math import exp, log2
from pathlib import Path

sampled = re.search(r"p_key, rounded down: ([\d.]+)", (Path(__file__).resolve().parent.parent / "graupel/accept_rate.out").read_text())[1]
MOVES, EPS, CHECK_PRIME = 2.0 ** 64, 2 ** -130.91, 16476570255361.0  # moves, the evaluator's error, and P' of Keygen/Checks/Statement.lean
calls = lambda q, m: 2 * q + 2 ** 32 * m + 2 ** 68                                             # Adaptive/Whole/Statement/Claim.lean
tosses = lambda q, m: 6 * ((q + 390 * m) / 2.0 ** 256) ** 2                                    # Adaptive/Keygen/Statement/Rounds.lean
guesses = lambda q, m: 128 * m / 2.0 ** 256 + 3 * ((q + 256 * m) / 2.0 ** 256) ** 2            # Keygen/Links/Statement/Claim.lean
checks = lambda n: 2 / CHECK_PRIME ** 3 + 2 ** -136.26 + 2 ** -133.88 + 2 ** -138.9 + 3 * n / CHECK_PRIME ** 12  # Keygen/Whole/Statement/Claim.lean
price = lambda x: exp(2 ** -13.4) * (exp(640 * 2 ** -11.87) * (x + 2 ** -133.3)) ** (639 / 640)
rejection = lambda core, rate: 2 ** 0.1151 * (2 ** 0.0001 / rate * core) ** (449 / 450) + 2 ** -136.6            # Statement/Claim.lean, with bound
bound = lambda n, core, rate: n / 2.0 ** 256 + EPS + (1.048 * (n / 2.0 ** 255 + rejection(core, rate))) ** (4095 / 4096)
back = lambda a, y: 2 ** -158 + 2 ** 0.0001 * (a + 2 ** -135 + exp(2 ** -60) * (exp(640 * 2 ** -11.7) * y) ** (639 / 640))  # Adaptive/Keygen/Statement/Back.lean
SOUND, FACTOR = 2 ** -130.7, exp(2 ** -75.77)                                                  # lean/Moulin/Engine/Simulator.lean, for one run


def kem(n, q, a):
    """Made.size for one start, at FIPS 203's rate of failures and 2^-256 for two equal capsules."""
    return n * n * 2 ** -174.8 + n ** 4 * 2.0 ** -256 + (n * n * a + q / 2.0 ** 256) / (1 - q / 2.0 ** 256) + (3 * q + 9 * 2 ** 14) / 2.0 ** 256


def parts(t, n, q, forge, lwe, rate, long, late, guess=True):
    """Parts (a) and (b) without the terms for keys. The engine has 32 n terms of LWE for its trapdoors and 8 for hiding, and part (b) 32 more."""
    count, weight = calls(q + 6 * MOVES, MOVES + 1), 2 ** 1.21 if late else 1
    trapdoors, hiding, g = 32 * n * lwe + n / 2.0 ** 294, 8 * lwe + 2 ** -135, tosses(q, MOVES) + guesses(q, MOVES)
    a = t * (g + trapdoors + SOUND + FACTOR * (hiding + checks(q + 6 * MOVES) + price(bound(count, weight * forge, rate))))
    k = weight * forge + 2 ** -197
    core = back((long + 2 ** -20) * k, k / (t if guess else 1) + 32 * lwe + g + 2 * 2 ** -200)
    b = exp(n * 2 ** -75.79 + 2 ** -70) * t * (2 * g + trapdoors + SOUND + FACTOR * (hiding + g + checks(q + 6 * MOVES) + price(bound(count, core, rate))))
    return a, b


PROVED = {2: (-127.7, -123.7, -124.7, -106.9), 17: (-124.6, -120.7, -123.8, -106.9), 67: (-122.7, -118.7, -122.4, -106.9),
          128: (-121.7, -117.7, -121.6, -106.9)}  # Figures of Adaptive/Keygen/Statement/RoundsBackCosts.lean
SMALL = {2: (-127.8, -123.7), 17: (-124.7, -120.6), 67: (-122.7, -118.6), 128: (-121.8, -117.7)}  # Small of RoundsCosts.lean there, one start
POINTS = ((2.0 ** 84, 0), (2.0 ** 128, 0), (2.0 ** 84, 2.0 ** -128), (2.0 ** 84, 2.0 ** -110))
fits = lambda guess: all(y - 0.2 < log2(parts(t, t, q, x, 0, 0.75, 2 ** -13, True, guess)[1]) <= y for t in PROVED for (q, x), y in zip(POINTS, PROVED[t]))
near = lambda times: all(y - 0.2 < log2(times(t) * parts(t, t, q, x, 0, 0.75, 0, True)[0]) <= y for t in SMALL for (q, x), y in zip(POINTS, SMALL[t]))
print("part (a) lies within 0.2 bit under the 8 sizes of Rounds.Small:", "pass" if near(lambda t: 1) else "WRONG")
print("control, with one term in place of T:", "DID NOT FAIL" if near(lambda t: 1 / t) else "fails, as it must")
print("part (b) lies within 0.2 bit under the 16 sizes of RoundsBack.Figures:", "pass" if fits(True) else "WRONG")
print("control, with no division by T on the key-only chance:", "DID NOT FAIL" if fits(False) else "fails, as it must")
sizes = [log2(kem(128, 2.0 ** 128, a)) for a in (0, 2.0 ** -128)]
print("the terms for the KEM lie within 0.2 bit under the two sizes of Made.Sizes for one start:",
      "pass" if all(y - 0.2 < s <= y for s, y in zip(sizes, (-125.9, -113.9))) else "WRONG")

Q, X = 2.0 ** 84, 2.0 ** -128


def gain(t, n, lwe, *rest):
    a, b = parts(t, n, Q, X, lwe, *rest)
    return log2((a + kem(n, Q, X)) / (b + kem(n, Q, X)))


print("\nBits that part (b) gains on part (a) at 2^84 calls, with key-only chances and advantages against the KEM at 2^-128")
print("keys that pass | norm bit | count | T = N = 2, 5, 17, 67, 128 | most over 2 <= T <= N <= 128 | most if the engine's LWE advantages are 2^-128 too")
committees = [(t, n) for t in range(2, 129) for n in range(t, 129)]
for rate, said in ((0.75, "3/4"), (float(sampled), sampled)):
    for long, bit in ((2 ** -13, "2^-13"), (1 / 39, "1/39")):
        for late in (True, False):
            best, worse = (max((gain(t, n, lwe, rate, long, late), t, n) for t, n in committees) for lwe in (0, X))
            print("%s | %s | %s | %s | %.2f at %d of %d | %.3f at %d of %d" % (
                said, bit, "later counts" if late else "opening", ", ".join("%.2f" % gain(t, t, 0, rate, long, late) for t in (2, 5, 17, 67, 128)), *best, *worse))
