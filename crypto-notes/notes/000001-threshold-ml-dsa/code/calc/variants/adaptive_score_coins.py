"""The coins of Score given the score, for Lemma F' of proofs/pingo-adaptive.md: how often a try under a linear bound is kept.

Run: python3 adaptive_score_coins.py   (seconds)

Units are 2^-80. Take an outer cell of length s, let m be the distance of u1 + u2 from the end of its range, and put y = s - m.
Then count(y) values of u3 give the score. Score drops the corner where u1, u2 and u3 all lie within c = 2^44 of their ends.
A try is drawn under a line above count, beside the corner. Masses under a line are exact sums of powers.
"""
from fractions import Fraction as Fr
from math import ceil, floor
from random import Random

from _shared_fixed import LAM, UP, horner, mp

ONE, C, SHORT, FEW = 2**80, 2**44, 2**46, 2**16
pi = lambda y: ONE * mp.expm1(LAM * y / ONE) / mp.expm1(LAM)
count = {"upper": lambda y: horner(UP, y, 80), "lower": lambda y: ONE - horner(UP, ONE - y, 80) if y else 0}
chord = {"upper": lambda s: (Fr(int(mp.ceil(pi(s))), s), 0), "lower": lambda s: (Fr(int(mp.floor(ONE - pi(ONE - s))), s), 20)}
STEEP, FLAT = (Fr(10014, 10000), 17), (Fr(9986, 10000), -17)


def products(a, b, p, q, r, t):
    """The sum of (p m + q)(r m + t) over the integers m in [a, b]."""
    if b < a:
        return Fr(0)
    one, two = (lambda n: Fr(n * (n + 1), 2)), (lambda n: Fr(n * (n + 1) * (2 * n + 1), 6))
    return p * r * (two(b) - two(a - 1)) + (p * t + q * r) * (one(b) - one(a - 1)) + q * t * (b - a + 1)


def mass(s, line):
    """The mass under the line beside the corner, and the number of values m that have some."""
    slope, room = line
    top = slope * s + room
    last, high = min(s, ceil(top / slope) - 1), min(s, ceil((top - C) / slope) - 1)  # the last m with the line above 0, and above c
    total = (products(C, min(last, 2 * C - 1), 2, 2 - 2 * C, -slope, top) + products(2 * C, last, 1, 1, -slope, top)
             + products(0, min(high, C - 1), 1, 1, -slope, top - C) + products(C, min(high, 2 * C - 1), -1, 2 * C - 1, -slope, top - C))
    return total, max(0, last - C + 1) + max(0, min(high, C - 1) + 1)


def exact(s, end, line):
    """The true mass on the values of m that have mass under the line, by a list."""
    slope, room = line
    high, total = min(C - 1, ceil((slope * s + room - C) / slope) - 1), 0
    for m in list(range(high + 1)) + list(range(C, s + 1)):
        g, inside = count[end](s - m), max(0, min(m + 1, 2 * C - 1 - m))
        total += (m + 1 - inside) * g + inside * max(0, g - C)
    return total


def gaps(s, end, line, rng):
    ys = [0, 1, s // 2, s - 1, s] + [rng.randrange(s + 1) for _ in range(4000)]
    found = [line[0] * y + line[1] - count[end](y) for y in ys]
    return min(found), max(found)


def least(end):
    """The least length at which 2^16 values remain under the chord."""
    low, high = C // 2, 2 * C
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (low, mid) if mass(mid, chord[end](mid))[1] >= FEW else (mid, high)
    return high


rng, good = Random(1), True
print("1. The chord less the program's count, on 4,005 points: end, length | least; largest")
for end in count:
    for e in (44, 45, 46, 50):
        low, high = gaps(2**e, end, chord[end](2**e), rng)
        fits = 0 <= low and high <= 20
        print(f"{end}, 2^{e - 80} | {float(low):.1f}; {float(high):.1f} | {'within 0 to 20' if fits else 'outside 0 to 20 (control)'}")
        good &= fits == (e <= 46)

print("2. Short cells, under the chord: end | least length with 2^16 values, over c | share kept there, by a list | least share up to 2^-34, from 20 units less")
for end in count:
    s0 = least(end)
    kept = exact(s0, end, chord[end](s0)) / mass(s0, chord[end](s0))[0]
    start = ceil(C / chord[end](C)[0])  # the length from which u3 can pass the corner
    lengths = [x + (1 << e) * k // 4 for x in (s0, C, start, 2 * C) for e in range(0, 46) for k in range(4, 8)] + [s0, SHORT - 1]
    low = min(mass(s, (chord[end](s)[0], chord[end](s)[1] - 20))[0] / mass(s, chord[end](s))[0] for s in lengths if s0 <= s < SHORT)
    print(f"{end} | {s0 / C:.6f} | {float(kept):.4f} | {float(low):.4f}")
    good &= kept >= low > 0.99

print("3. Longer cells, under the slope 1.0014: least share from 2^-34 to 2^-10, from the slope 0.9986")
low = min(mass(s, FLAT)[0] / mass(s, STEEP)[0] for s in [(1 << e) * k // 16 for e in range(46, 70) for k in range(16, 32)])
print(f"{float(low):.4f}")
good &= low > 0.99

print("4. Control, the slope 1.0014 in short cells at the upper end: length over c | share kept, at most")
for times in (Fr(11, 10), Fr(1001, 1000), Fr(100001, 100000)):
    s = floor(times * C)
    share = mass(s, chord["upper"](s))[0] / mass(s, STEEP)[0]
    print(f"{float(times)} | {float(share):.3g}")
    good &= share < 0.99
print("checks and controls hold" if good else "a check or a control failed")
