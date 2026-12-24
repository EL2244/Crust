"""Gates that the last reductions of Graupel's proof spend on the simulator's two public functions (proofs/graupel.md, section 3).

Run: python3 simulator_tables.py
The functions are those of lean/Graupel/Statement/RejectionSimulator.lean: V(v) = (1 + zeta(v)) / P^4, with 1,770 damped frequencies and
|zeta| <= 2^-35, and p0(v), the accepted mass at v over V(v). The count is for one plain program with no branch on data, so it is an
upper bound at its unit prices, which are rough: 5 gates a bit for a sum, 6 for each pair of bits in a product, 8 in a division,
110 for a bit read or written, 1,000 for an address, and 2^18 for 1,088 random bits. Round allowances cover arithmetic on indices
(2^15 a step), each damping factor (2^30) and each stored root of unity (2^35). Numbers carry 512 bits after the point. Part 2 shows
that this puts a use within 2^-400 of the exact draw, the precision of the proof's reductions (section 5, Finite precision), and
part 3 tests the steps on which that budget rests.
"""
import random
from collections import Counter
from fractions import Fraction as Fr
from math import factorial, log2

from mpmath import mp, mpc, mpf

from _window import M, MAPS, P, SMOOTHING, SQUARES, counts

OFFSET, WINDOW, BAND, NEAR = 7661000000, range(5, 26), 1770, 35  # E0 and the window: specs/graupel.md, Table 2
ROUNDS, DRAWN, KEPT, SERIES, DEGREE = 12, 449, 420, 440, 85  # rounds and random bits for v; bits of an entry; bits and degree of the series for the tilt
LAWS = [counts(m) for m in MAPS]
add, mul, div, mem = (lambda n: 5 * n), (lambda m, n: 6 * m * n), (lambda n, m: 8 * n * (m + 1)), (lambda n: 110 * n + 1000)
reach = sum(max(law) for law in LAWS)
(n1, _), (n2, _) = SQUARES
size1, size2, units = 2 * n1 * reach + 1, 2 * n2 * reach + 1, sum(n for n, _ in SMOOTHING)
factors = 2 + units + 12 + 2  # squares, units, bits of the mask, the offset and the damping


def tables(f):
    """Gates of the seven stages, for words with 16 bits before the point and f after it."""
    n, wide = f + 16, f + 32
    cmul = 4 * mul(n, n) + 4 * add(wide)
    cis = 8 * mem(n) + 3 * cmul + 2**15  # a root of unity as a product of four stored ones, on the digits in base P
    conv = max(map(len, LAWS)) * (mem(n) + mul(10, n) + add(wide)) + div(wide, 10) + mem(n)  # one value of a convolution with the law of a look-up
    unit = len(SMOOTHING) * sum(map(len, LAWS)) + 13  # roots of unity in the transforms of units, mask and offset
    return {"laws of the two sums under the squares": (2 * n1 * size1 + 2 * n2 * size2) * conv,
            "products of their masses": size1 * size2 * (4 * mem(n) + mul(n, n) + add(wide) + 2**15),
            "convolutions with the smoothing terms": 2 * units * M * conv,
            "sums over the masks": M * ((7 * 3 + len(WINDOW) + 1) * mem(n) + (7 + len(WINDOW)) * add(wide) + 2**15),
            "coefficients of zeta": BAND * ((size1 + size2) * (cis + mem(n) + 2 * mul(n, n) + 2 * add(wide)) + unit * (cis + cmul) + factors * cmul + 2**30) + 4 * P * 2**35,
            "zeta at each point, by Horner's rule": M * (BAND * (cmul + 2 * add(wide) + 2 * mem(n)) + cis + mem(n)),
            "quotients": M * (mul(n, n) + 2 * div(2 * wide, n) + 4 * mem(n))}


def errors(f, rounds):
    """Distance of the drawn v and of the chance to accept from the exact ones."""
    ulp = Fr(1, 2**f)
    noise = (2 * n1 * size1 + 2 * n2 * size2 + size1 * size2 + 2 * units) * ulp
    mass = M * Fr(128 * len(WINDOW), 4096) * noise + ulp
    assert size1 * (2 * n1 + 18) < 2**27  # each factor of a coefficient errs by under 2^27 units
    zeta = 2 * BAND * (2**12 * 16 + 2 * factors * 2**27 + 4) * ulp
    rate, keep = 2 * (mass + zeta) + Fr(1, 2**KEPT), zeta + Fr(1, 2**KEPT)
    tilt = Fr(3, factorial(DEGREE + 1)) + Fr(300, 2**SERIES) + Fr(3, 2**427)  # the exponent is cut to [-1, 1], and errs by 2^-427: 128 normal values on a grid of 2^-400, over L
    return rounds * (Fr(M, 2**DRAWN) + keep) + Fr(1, 2**NEAR) ** rounds, 3 * rate + tilt + Fr(1, 2**KEPT)


print(f"1. Gates. P^4 = 2^{log2(M):.2f} points; the sums under the squares take {size1} and {size2} values")
stages = tables(512)
for name, x in stages.items():
    print(f"  {name}: 2^{log2(x):.1f}")
blocks, w = -(-(ROUNDS * (DRAWN + KEPT) + KEPT) // 1088), SERIES + 50
use = {"draws of v": ROUNDS * (div(DRAWN, 39) + mem(KEPT) + add(KEPT)), "the tilt": mem(KEPT) + 128 * (mem(w) + mul(5, w) + add(w)),
       "the series and the coin": (DEGREE + 3) * (mem(w) + mul(w, w) + add(w)), "random bits": blocks * 2**18}
print(f"  both tables: 2^{log2(sum(stages.values())):.2f} gates once, and 2^{log2(2 * KEPT * M):.1f} bits kept")
print(f"  a use: 2^{log2(sum(use.values())):.2f} gates (" + ", ".join(f"{k} 2^{log2(x):.1f}" for k, x in use.items()) + f"); 2^60 uses: 2^{60 + log2(sum(use.values())):.1f}")

print("2. Errors of one use")
for name, f, rounds in (("as counted", 512, ROUNDS), ("control, 448 bits after the point", 448, ROUNDS), ("control, eleven rounds", 512, ROUNDS - 1)):
    value, coin = errors(f, rounds)
    print(f"  {name}: v within 2^{log2(value):.1f}, the coin within 2^{log2(coin):.1f}; under 2^-400: {value + coin < Fr(1, 2**400)}")
    assert (value + coin < Fr(1, 2**400)) == (name == "as counted")

print("3. The steps")
rnd, weights = random.Random(73), [(M + 2**i) >> (i + 1) for i in range(12)]
mask = lambda bits: sum(x for i, x in enumerate(weights) if bits >> (11 - i) & 1)
group, stand_in = (lambda v: 32 * (v // P**3) // P), (lambda a: pow(a % M, 3, 2**61 - 1))
doubled = lambda a, d=7: stand_in(a) if d == 0 else doubled(a, d - 1) + doubled(a - weights[4 + d], d - 1)
quick = lambda v, cells: sum(doubled(v - mask(128 * ((group(v) - j) % 32)) - OFFSET) for j in cells)
direct = lambda v: sum(stand_in(v - mask(b) - OFFSET) for b in range(4096) if (group(v) - (b >> 7)) % 32 in WINDOW)
edge = -(-P * 4 // 32) * P**3
points = [0, M - 1, edge, edge - 1] + [rnd.randrange(M) for _ in range(6)]
same, more = (sum(direct(v) == quick(v, cells) for v in points) for cells in (WINDOW, range(5, 27)))
print(f"  seven doublings and {len(WINDOW)} terms give the sum over accepted masks at {same} of {len(points)} points; control, one more cell: {more}")
assert same == len(points) and more == 0


def small(f, modulus=7 * P, sizes=(3, 2), smooth=(1, 300, 385727)):
    """The law of the noise with few units and a small modulus, cut to f bits after each step, or exact."""
    cut = (lambda x: x) if f is None else (lambda x: Fr(int(x * 2**f), 2**f))

    def unit(table, weight, m):
        for law in LAWS:
            out = Counter()
            for a, x in table.items():
                for v, c in law.items():
                    out[(a + weight * v) % m if m else a + v] += c * x
            table = {a: cut(x / P) for a, x in out.items()}
        return table

    sums = []
    for n in sizes:
        table = {0: Fr(1)}
        for _ in range(n):
            table = unit(table, 1, 0)
        sums.append(table)
    table = Counter()
    for x, a in sums[0].items():
        for y, b in sums[1].items():
            table[(SQUARES[0][1] * x * x + SQUARES[1][1] * y * y) % modulus] += cut(a * b)
    for weight in smooth:
        table = unit(table, weight, modulus)
    return [table.get(i, 0) for i in range(modulus)]


s1, s2, exact = 6 * reach + 1, 4 * reach + 1, small(None)
bound, gap = Fr(6 * s1 + 4 * s2 + s1 * s2 + 6, 2**64), lambda t: max(abs(x - y) for x, y in zip(exact, t))
held = [gap(t) <= bound for t in (small(64), small(36), small(64, smooth=(300, 385727)))]
print(f"  a small law at 64 bits lies within its bound: {held[0]}; controls, 36 bits and one unit left out: {held[1]}, {held[2]}")
assert sum(exact) == 1 and held == [True, False, False]

mp.prec = 400
root = lambda j: mp.expjpi(mpf(2 * (j % M)) / M)
coefficients = [2 * root(rnd.randrange(M)) for _ in range(BAND)]


def horner(f, v):
    fix, times = (lambda z: (int(mp.floor(z.real * 2**f)), int(mp.floor(z.imag * 2**f)))), (lambda a, b: ((a[0] * b[0] - a[1] * b[1]) >> f, (a[0] * b[1] + a[1] * b[0]) >> f))
    z, t, true = (2**f, 0), (0, 0), mpc(0)
    for i in range(4):
        z = times(z, fix(root(v // P**i % P * P**i)))
    for c in reversed(coefficients):
        t, true = times((t[0] + fix(c)[0], t[1] + fix(c)[1]), z), (true + c) * root(v)
    return abs(mpf(t[0]) / 2**f - true.real)


held = [all(horner(f, v) <= mpf(2 * BAND * (2**12 * 16 + 6)) / 2**96 for v in points[1:5]) for f in (96, 64)]
print(f"  Horner's rule on {BAND} terms at 96 bits lies within its bound: {held[0]}; control, 64 bits: {held[1]}")
assert held == [True, False]
