"""The constants of section 3.6 of proofs/pingo-wider-check.md: the dealt check on the base's programs, for B up to 0.056.

Run: python3 dealt_programs_bounds.py   (about three minutes)
"""
from fractions import Fraction
from math import exp, log, sqrt
from multiprocessing import Pool

from numba import njit

import _few
from _dealt_present import *
from _shared_lack import beyond, high, low, totals

STEP, TOP, failed = float(LAM), float(F.ENDS[-1]), []
lg = lambda x: f"2^{log2(x):.2f}"


def check(text, ok):
    print("ok  " if ok else "FAILED", text, flush=True)
    failed.extend([] if ok else [text])


@njit
def sums(top):
    t = np.zeros(top + 1, np.uint8)
    for u in range(int(sqrt(top / 2)) + 1):
        for v in range(u, int(sqrt(top - u * u)) + 1):
            t[u * u + v * v] = 1
    return t


@njit
def tries(t, limit):
    """The most roots from the top that 4 r (limit - 1 - r) + 1 needs, over all r below the limit, and the value of this number at the first r that needs them."""
    most, at = 0, 0
    for r in range(limit):
        n = 4 * r * (limit - 1 - r) + 1
        s = int(sqrt(n))
        while s * s > n:
            s -= 1
        while (s + 1) * (s + 1) <= n:
            s += 1
        j = 0
        while t[n - (s - j) * (s - j)] == 0:
            j += 1
        if j >= most:
            most, at = j + 1, n
    return most, at


def sides(b, b0=B0, bk=BK, tau=49):
    """144 times the sum of the sizes of all terms of each equation, for entries that are integers of size at most 552 b0 over 12, beside their centres."""
    bi, theta, x, k = b * float(UNIT), 2**GAP * float(tolerance(b) / LAM), 552 * b0 + 12 * 2**18, 552 * bk
    sq, r = 3 * x * x + 144, x + 24 * LIMB
    return dict(norm=4 * 257 * x * x + sq + 576 * 8200**2, rank=4 * r * (r + 12 * LIMB) + sq, radius=4 * x * (x + 12 * HIGH[-1]) + sq,
                pad=4 * (255 * (tau * k)**2 + x * x) + sq + 576 * bi * bi + 96 * x, split=144 * (bi + 2) * 8201 * 2**ROT * 1.001 + 12 * x * (2**CUT + 2**LOW + 1) + 144 * 2**CUT,
                high=4 * x * (x + 12 * LIMB) + sq, gap=576 * (2**GAP * 2**15 + 2**40 + theta) + 4 * x * x + sq)


def sample(job): return tuple(map(float, _few.rime("sampler").divergence(*job)))


if __name__ == "__main__":
    print("1. Shells and squares")
    check("the limits do not rise, are 2 or more, and their product is 2^34 times the tail chance",
          all(a >= c >= 2 for x in (FIRST, SECOND) for a, c in zip(x, x[1:])) and all(a * b == 2**34 * t for a, b, t in zip(FIRST, SECOND, TAILS)))
    shifts = lambda last: max(sum(4 * r * (last - r) + 1 >= 0 for r in (Fraction(n, 12) + j for j in range(-2, last + 3))) for n in range(12))
    check("a limit of t lets t shifts pass for t = 2, 3, 4 (control, t = 1: %d)" % shifts(0), all(shifts(t) == t + 1 for t in (1, 2, 3)) and shifts(0) == 2 and all(sqrt(t * t + 1) < t + 1 for t in range(1, 9)))
    table = sums(2**25)
    need = max(tries(table, m) for m in set(FIRST + SECOND))
    check(f"all ranks below all limits, and the high part: numbers under {lg((LIMB - 1)**2 + 1)}, {need[0]} tries; control, one try fewer misses {need[1]}",
          need[0] == TRIES["limb"][1] and sum(y * y for y in three(need[1], "limb")) == need[1] != sum(y * y for y in F.three(need[1], 34, need[0] - 1)))
    bi, half, theta = row(Fraction(56, 1000))
    check(f"the two ends of the gap sum to {lg(8 * theta + 2)}, under 2^30, and the two ranges of the pad to {lg(8 * bi + 2)}, under 2^24", 8 * theta + 2 < 2**30 and 8 * bi + 2 < 2**24)
    steps = lambda bits, J: sum(isqrt(2 * (j + 1) << bits // 2) + 1 for j in range(J))
    print(f"     steps of all nine scans: {steps(20, 32) + 3 * steps(*TRIES['limb']) + steps(34, 34) + 2 * steps(24, 43) + 2 * steps(*TRIES['gap']):,}; with (34, 98) for the five limb and gap scans {steps(20, 32) + 5 * steps(34, 98) + steps(34, 34) + 2 * steps(24, 43):,}")

    print("2. A cheater's entries")
    for b in (0.04, MOST):
        s = sides(b)
        check(f"B {b}: " + ", ".join(f"{k} {lg(v)}" for k, v in s.items()) + f", under p = {lg(P)}", max(s.values()) < 2**79.6 < P)
    check(f"controls: rows on kappa a fifth wider {lg(sides(MOST, bk=1.2 * BK)['pad'])}, the weight 60 {lg(sides(MOST, tau=60)['pad'])}, rows four times wider {lg(sides(MOST, b0=4 * B0)['norm'])}",
          min(sides(MOST, bk=1.2 * BK)["pad"], sides(MOST, tau=60)["pad"], sides(MOST, b0=4 * B0)["norm"]) > P)
    near_o, far_o, stretch = 2**-16.2 + 257 * 2.0**-(ROT + 1), 2**-16.2 + 2**-17.1 + 257 * 2.0**-(ROT + 1), (1 + 2**-10) * (1 + 2**-28)
    unit = STEP / 2**13 * (TOP + 2**-11)  # one unit of psi at the largest radius, in nats
    loose = 0.5 + (46 * B0 + 2**18 + 2**LOW) / 2**CUT
    slope, flat = ((TOP + 2**-11) * far_o + 2**-12 * 1.0001) * stretch, loose * unit + (TOP + 2**-11) * stretch / float(UNIT) + 2**-28 * MOST * TOP * 1.01 + STEP * 2.0**-GAP
    check(f"psi lies within {loose:.4f} of the product, and the margin needs {slope:.6f} B + {flat:.2e} over the tolerance, of 0.0015 B + 9e-06; control, no range on the high part: {(46 * B0 * 2**LOW / 2**CUT) * unit:.3f} nat",
          slope < 0.0015 and flat < 9e-6 and abs(margin(MOST) - float(tolerance(MOST)) - 0.0015 * MOST - 9e-6) < 1e-12)

    print("3. An honest proof")
    bias, ask = sqrt(257) * 2.0**-32, 2.0**-60
    rise = lambda o: (TOP + 2**-13) * (1 + o) * (7.47 + bias) / 2**13 + 2**-13 * (1 + o) * (1 + ask) + TOP * o * (1 + ask) + ask
    even = (TOP + 1e-9) / float(UNIT) + STEP * (2**-10 + float(F.DITHER) + ask + 2.0**-GAP) + unit / 2
    check(f"the gap is under the unit + {rise(near_o):.6f} B + {even:.2e}, against 0.0232 B + 1.2e-05; control, a matrix of 20 bits: {rise(2**-16.2 + 257 * 2.0**-21):.6f} B",
          rise(near_o) < 0.0232 < rise(2**-16.2 + 257 * 2.0**-21) and even < 1.2e-5)
    psi, score = bi * (1 + near_o) * 8200 * 2.0**(ROT - CUT) + 1, (TOP * MOST + MOST**2 / 2) / STEP + 2
    radii = max(4 * x * (h - x) + 1 for low, h in zip([2**15 + 1] + HIGH, HIGH) for x in (low - 1, h // 2) if x >= low - 1)
    squares = dict(a=8200**2, limbs=2 * 2**32, radius=max(2**15, HIGH[-1] - 2**16)**2, pad=bi * bi, psi=psi**2, high=2**32, low=2**36, R1=2**20, R3=2 * 2**34, R4=radii, R56=8 * bi + 2, R7=2**34, R89=8 * theta + 2)
    norm, tail = sqrt(sum(squares.values())), lambda b, size: log2(2) - (b / size)**2 / 4 / log(2)
    check(f"x has {SHORT} entries and norm under {lg(norm)}; a row passes its bound with chance 2^{tail(B0, norm):.0f}, and on kappa (norm {bi / 7:,.0f}) 2^{tail(BK, bi / 7):.1f}; a score is under {score:.0f}",
          norm < 2**19.1 and tail(B0, norm) < -183 and tail(BK, bi / 7) < -183 and score < 2**12 and SHORT == PLACE["squares"].stop)
    check("an entry of a row has E exp(sR) <= exp(s^2); control, exp(0.9 s^2) fails",
          all(sum(exp(s * r) for r in range(-2, 3)) / 5 <= exp(s * s) for s in np.linspace(0, 9, 900)) and sum(exp(0.1 * r) for r in range(-2, 3)) / 5 > exp(0.009))
    for name, b0 in (("entries", B0), ("kappa", BK)):
        rate = ((46 * b0 + 1) / (48 * b0 + 1))**ROWS
        fail = 2**13 * log2(1 - rate)
        per = log2(ROWS / rate * 2**-183 + 2**fail)
        check(f"rows on {name}: a draw passes with chance {rate:.4f}, all 2^13 fail with 2^{fail:.0f}, per proof 2^{per:.1f}; a sum takes {ceil(log2(46 * b0 + 1))} bits; a dropped draw has {ROWS * log2(48 * b0 + 1):.0f} bits", per < -170 and ROWS * log2(48 * b0 + 1) - 13 > 2000)

    print("4. Counts")
    check(f"{ENTRIES} entries, {ENTRIES - EARLY} of them late, {PLACES} places, {(PLACES - 1).bit_length()} levels, {ENTRIES + 3 * 19} sharings", (ENTRIES, (PLACES - 1).bit_length(), ENTRIES + 57) == (405, 9, 462))

    print("5. Lemma F on the dealt rows: T' | bits of a cell | ratio of widths | omega | price of the sampler | Lambda_fix, nat | bits with the power")
    rows = ((17, 11, 117500, 21500), (21, 11, 117500, 21500), (25, 11, 120000, 21750), (33, 11, 120000, 21750), (20, 11, 117500, 21500), (25, 11, 122500, 21500), (25, 11, 120000, 21250))
    var = {r: (r[2]**2 // r[0], r[3]**2 // r[0] - -(-4**(23 - r[1]) // 12)) for r in rows}
    jobs = sorted({(v, 1) for pair in var.values() for v in pair}, reverse=True)
    with Pool(2) as pool:
        found = pool.map(sample, jobs + [jobs[-1] + (2**70,)], 1)
    of = dict(zip((j[0] for j in jobs), found))
    for r, (v1, v2) in var.items():
        price, omega = 1280 * of[v1][0] + 1536 * of[v2][0] + 2**-118.1, max(1200 / sqrt(v2), sqrt(32) * 1183 / sqrt(v1))
        total = (price + 2**-87.8 + 2**-97.9 + 2**-99 + 2**-108.9) / (1 - 2**-12) + 2**-86.8 + 2**-93 + 2**-86.7
        check(f"{r[0]} | {r[1]} | {sqrt(v1 / v2):.3f} | {omega:.3f} | {lg(price)} | {2**72 * r[0] * 2**-81.6:.3f} | {2**72 * r[0] * 2**-81.6 / log(2) + 192 / 2**14:.3f}",
              sqrt(v1 / v2) < 6.21 and omega > 0.1 and total < 2**-81.6 and max(of[v1][1], of[v2][1]) < 13)
    check(f"control: 2^-34 of mass moved gives {lg(found[-1][0])} for a coefficient", found[-1][0] > 2**-60)
    print("6. The dealt rows at this margin, on the integers: T', f | 2^72 (Z - 1) | log2 of a total beyond 7.3 nats | the largest m+, nats")
    for a, f, b, top, n in ((17, 8, 0.0489, 1.93, 15), (21, 10, 0.0425, 1.87, 15), (25, 12, 0.0425, 2.05, 15), (33, 16, 0.0438, 2.45, 17), (20, 12, 0.0485, 2.09, 16), (25, 12, 0.0430, 2.06, 15), (25, 16, 0.0512, 2.48, 17)):
        lack = lambda over, sums=None: (1 + 1e-5) * 2.0**72 * max(high(u, top) + low(d, top, n) for u, d in sums or totals(a, f, b, over))
        sums = totals(a, f, b, margin(b))
        far, most = max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in sums), f * (margin(b) + (1 + 2**-10) * b * TOP)
        check(f"{a}, {f} | {lack(0, sums):.3f} | " + (f"{log2(far):.0f}" if far else "under -900") + f" | {most:.1f}", lack(0, sums) + a * 2.0**-14 <= 0.28 and far < 2.0**-350 and most < 26 and b <= MOST)
    check(f"control: a margin of four steps gives {lack(4 * STEP):.2f} on the last row", lack(4 * STEP) > 0.28)
    raise SystemExit(bool(failed))
