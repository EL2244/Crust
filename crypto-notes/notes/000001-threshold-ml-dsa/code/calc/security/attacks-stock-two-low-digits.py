"""Two rounds with the stock tests: with no mask on the low digit, passing responses give the key.

Run: python3 attacks-stock-two-low-digits.py   (about a minute on four cores)
Text: ideas/test-hidden/stock-two-rounds.md.
The form, on a stock ML-DSA-65 key. A coefficient of y is near if it lies under 512 from the edge of its range, and one
of the low bits w0 if it lies under 393 plus a part of a block of 128. Each near coefficient gets one of 32 secret
slots, which tests x = 206 + the distance of the moved coefficient from the edge, and fails if x < 403. An empty slot
takes the distance 400 and the position 0. The rule: x opens under a uniform mask. The rule dropped: the low digit of
x in base 31 has no mask, so the coordinator reads it in each slot.
Move 1. Most slots are empty, and their digit is 606 plus coefficient 0 of c s1 modulo 31. So 300 passes give the
first polynomial of s1 by elimination modulo 31.
Move 2. After a pass z is public. Take a coefficient of z at a distance t within 48 of 512. It was near exactly if
t + (c s1, with the sign of z) < 512. If its digit (206 + t) mod 31 shows in no slot, it was not near, and if the
digit shows, it was near but for a chance match. Each such case is an inequality on one polynomial of s1. The
coordinator fits s1 to them by likelihood, with a step that gets sharper in each pass, and rounds.
The judge compares s1, and asks the verifier of the package cryptography about a message that nobody approved.
Control: the digits are masked, so 32 uniform digits show. The counts are upper ends, since move 2 ignores the order
of the slots, and failed attempts are not read.
Ideal: shares, tables and rounding. Challenges are uniform, w0 is uniform in its range, and only coefficients of y
within 760 of an edge are drawn, since no other one can be near or end in the band that is read.
"""
import multiprocessing

import numpy as np
from numba import njit
from scipy.special import expit

from _stock65 import *


@njit(cache=False)
def product(c, p, i):
    """Coefficient i of c p."""
    total = 0
    for k in range(256):
        if c[k]:
            total += c[k] * p[i - k] if k <= i else -c[k] * p[i - k + 256]
    return total


@njit(cache=False)
def run(s1, s2, masked, passes, seed):
    """What the coordinator keeps: for move 1 challenges and digits, and for move 2 polynomial, row, bound and whether the digit shows."""
    np.random.seed(seed)
    room = passes // 3
    poly, rows, bound, shows = np.zeros(room, np.int8), np.zeros((room, 256), np.int8), np.zeros(room, np.int16), np.zeros(room, np.bool_)
    first, common = np.zeros((300, 256), np.int8), np.zeros(300, np.int64)
    kept, done, c = 0, 0, np.zeros(256, np.int8)
    at, side, far = np.zeros(64, np.int64), np.zeros(64, np.int64), np.zeros(64, np.int64)
    while done < passes:
        c[:] = 0
        for i in range(256 - 49, 256):
            j = np.random.randint(0, i + 1)
            c[i] = c[j]
            c[j] = 2 * np.random.randint(0, 2) - 1
        digits, ok, count = np.zeros(31, np.int64), True, 0
        place = np.random.geometric(2 * 521 / 523776) - 1
        while place < 1536 and ok:                      # the coefficients of w0 in the outer bands, moved by - c s2
            d = np.random.randint(0, 521)
            if d < 393 + np.random.randint(0, 128):
                x = 206 + d + (2 * np.random.randint(0, 2) - 1) * product(c, s2[place >> 8], place & 255)
                ok = x >= 403
                digits[x % 31] += 1
            place += np.random.geometric(2 * 521 / 523776)
        place = np.random.geometric(2 * 760 / 2**20) - 1
        while place < 1280 and ok:                      # the coefficients of y in the outer bands, moved by c s1
            d, sign = np.random.randint(0, 760), 2 * np.random.randint(0, 2) - 1
            t = d - sign * product(c, s1[place >> 8], place & 255)
            if d < 512:
                ok = 206 + t >= 403
                digits[(206 + t) % 31] += 1
            at[count], side[count], far[count] = place, sign, t
            count += 1
            place += np.random.geometric(2 * 760 / 2**20)
        if not ok:
            continue
        digits[(606 + product(c, s1[0], 0)) % 31] += 32 - digits.sum()
        if masked:
            digits[:] = 0
            for _ in range(32):
                digits[np.random.randint(0, 31)] += 1
        empty = digits.argmax()                         # from here on: c, z and the digits alone
        if done < 300:
            for k in range(256):
                first[done, k] = c[0] if k == 0 else -c[256 - k]
            common[done] = empty
        done += 1
        for n in range(count):
            digit, i = (206 + far[n]) % 31, at[n] & 255
            if abs(far[n] - 512) <= 48 and digit != empty:
                for k in range(256):
                    rows[kept, k] = side[n] * (c[i - k] if k <= i else -c[i - k + 256])
                poly[kept], bound[kept], shows[kept] = at[n] >> 8, 512 - far[n], digits[digit] > 0
                kept += 1
    return first, common, poly[:kept], rows[:kept], bound[:kept], shows[:kept]


def fit(job):
    """The polynomial that makes the view most likely, if a digit shows with chance e + (1 - e) step(bound - <row, s>)."""
    rows, bound, shows = job
    A, s, chance = rows.astype(np.float64), np.zeros(N), 0.075
    for soft in (12, 8, 5, 3, 2, 1.4, 1, 0.7, 0.5, 0.5):
        for _ in range(3):
            step = expit((bound - 0.5 - A @ s) / soft)
            p = chance + (1 - chance) * step
            slope = (1 - chance) * step * (1 - step) / soft
            use = slope > 1e-6
            weight = slope[use] / (p[use] * (1 - p[use]) + 1e-9)
            H = (A[use] * (weight * slope[use])[:, None]).T @ A[use]
            s = np.clip(s - np.linalg.solve(H + 1e-3 * np.eye(N), A[use].T @ (weight * (shows[use] - p[use]))), -4.5, 4.5)
    return s


def part(job):
    return run(*job)


if __name__ == "__main__":
    with multiprocessing.get_context("fork").Pool(4) as pool:
        for kind, seed, masked, marks in (("event", 1, False, (2, 4, 6)), ("event", 2, False, (2, 4, 6)), ("control", 1, True, (6,))):
            rng = np.random.default_rng(seed)
            key = Key(rng)
            parts = pool.map(part, [(key.s1, key.s2, masked, 2**17, 100 * seed + i) for i in range(marks[-1])])
            name, (found, agrees) = f"low digits {'masked' if masked else 'in the clear'}, seed {seed}", solve(parts[0][0], parts[0][1] - 606, 31)
            report(kind, f"move 1, {name}: the first polynomial of s1 from 300 passes", agrees and (centre(found, 31) == key.s1[0]).all())
            for mark in marks:
                poly, rows, bound, shows = (np.concatenate(x) for x in list(zip(*parts[:mark]))[2:])
                s1 = np.rint(pool.map(fit, [(rows[poly == p], bound[poly == p], shows[poly == p]) for p in range(L)])).astype(np.int64)
                wrong = (s1 != key.s1).sum()
                print(f"  {mark * 2**17:9,} passing responses, {len(poly):,} inequalities: {wrong if wrong < 10 else f'{10**(len(str(wrong)) - 1):,} or more'} of 1,280 coefficients wrong")
            report(kind, f"move 2, {name}", bool((s1 == key.s1).all()) and forges(key.pk, s1, rng), ("forged", "not forged"))
