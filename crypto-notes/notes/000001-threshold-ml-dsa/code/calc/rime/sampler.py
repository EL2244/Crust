"""Renyi divergence of one coefficient of Rime's Sample from the exact discrete Gaussian.

Run: python3 sampler.py   (about four minutes on eight cores; or name variances, as integers or fractions top/den)

The distribution of a coefficient is known exactly: a signed size with masses in units of 2^-104, times 2^J,
plus sums of fair bits. This script forms it in integers and sums the divergence of order 2^14 with 400 bits
of precision, far more than the effect near 2^-92 that it measures. The control moves 2^-34 of mass between
two sizes, and must exceed the bound.
"""
import sys
from multiprocessing import Pool
from math import factorial, comb
from mpmath import mp, mpf, exp, log, log1p, sqrt

mp.prec = 400
ORDER = 2**14
THETA = [26000000, 750000, 75000, 15500, 5200, 1950, 920, 600, 360, 260, 0]
TAN = [1, 2, 16, 272, 7936, 353792, 22368256, 1903757312, 209865342976, 29088885112832]
ONE = 2**256


def mul(a, b):
    return a * b >> 256


def ladder(top, den):
    j = min(j for j in range(13) if top <= 496 * 4**j * den)
    m = [min(k for k in range(4, 15) if top >= THETA[k - 4] * (4**l + 2) * den) for l in range(j)]
    return [m[l] + (l == 0) * (m[l] % 2) for l in range(j)]


def weights(top, den):
    m = ladder(top, den)
    j = len(m)
    A = [sum(m[l] * 4**(r * l) for l in range(j)) for r in range(11)]
    w = ONE * den * 4**(j + 1) // (4 * top - den * A[1])
    c = {r: ONE * TAN[r - 1] * A[r] // (factorial(2 * r) * 4**(r * (j + 1))) for r in range(2, 11)}
    d = [ONE, 0]
    for n in range(2, 11):
        d.append(sum(r * mul(c[r], d[n - r]) for r in range(2, n + 1)) // n)
    a = u = ONE
    for i in range(1, 81):
        u = -mul(u, w) // (2 * i)
        a += u
    e, b, p = ONE, mul(a, a), [0] * 256
    for y in range(256):
        if y**2 * 4**j * den > 144 * top:
            break
        h0, h1, s = ONE, y * w, ONE
        for n in range(1, 20):
            h0, h1 = h1, mul(y * h1 - n * h0, w)
            if n % 2:
                s += (-1)**((n + 1) // 2) * mul(d[(n + 1) // 2], h1)
        p[y] = mul(e, s) * (2 if y else 1)
        e, a = mul(e, a), mul(a, b)
    rest = [x * 2**104 // sum(p) for x in p[1:]]
    return [2**104 - sum(rest)] + rest


def masses_of(top, den, spoil=0):
    """Masses of the values x >= 0 as integers over a common denominator; the distribution is symmetric."""
    m, n = ladder(top, den), weights(top, den)
    n[1], n[2] = n[1] + spoil, n[2] - spoil
    J = len(m)
    bits = [1]  # the distribution of the sum of fair bits, as counts
    for l, k in enumerate(m):
        new = [0] * (len(bits) + k * 2**l)
        for t in range(k + 1):
            ck, off = comb(k, t), t * 2**l
            for i, v in enumerate(bits):
                new[i + off] += ck * v
        bits = new
    half = (len(bits) - 1) // 2
    top_size = max(y for y in range(256) if n[y])
    masses = [0] * (top_size * 2**J + half + 1)
    for y in range(-(half >> J), top_size + 1):
        weight, first = n[abs(y)] * (2 if y == 0 else 1), y * 2**J - half
        skip = max(0, -first)
        masses[first + skip:first + len(bits)] = [a + weight * b for a, b in zip(masses[first + skip:first + len(bits)], bits[skip:])]
    return masses, 2**(105 + sum(m))


def divergence(top, den, spoil=0):
    masses, total = masses_of(top, den, spoil)
    assert masses[0] + 2 * sum(masses[1:]) == total
    V = mpf(top) / den
    # The normaliser of the discrete Gaussian, by Poisson summation.
    Z = sqrt(2 * mp.pi * V) * (1 + 2 * sum(exp(-2 * mp.pi**2 * V * k * k) for k in range(1, 40)))
    fix = lambda x: int(x * mpf(2)**400)
    g, ratio, step, shift = fix(1 / Z), fix(exp(-1 / (2 * V))), fix(exp(-1 / V)), 400 - total.bit_length() + 1
    square, excess, seen = 0, mpf(0), 0
    for x, p in enumerate(masses):
        gap, both = (p << shift) - g, 2 if x else 1
        if abs(gap) << 44 < g:  # ORDER times the relative gap is under 2^-30, so the square term serves
            square += both * (gap * gap // g + 1)
        else:
            delta = mpf(gap) / g
            excess += both * mpf(g) / 2**400 * (exp(ORDER * log1p(delta)) - 1 - ORDER * delta if p else ORDER - 1)
        seen += both * g
        g, ratio = g * ratio >> 400, ratio * step >> 400
    excess += mpf(square) / 2**400 * ORDER * (ORDER - 1) / 2 * (1 + mpf(2)**-28)
    excess += (ORDER - 1) * (1 - mpf(seen) / 2**400)  # values that Sample never gives
    return log1p(excess) / (ORDER - 1), (len(masses) - 1) / sqrt(V)


# The values of V/10^5 in the rows with stock pieces and with rebalanced pieces. A nonce has variances 32 V and V.
STOCK_65 = [2228, 2255, 2282, 2309, 1612, 1669, 1707, 1280, 1339, 1072]
STOCK_87 = [1944, 1994, 2019, 2045, 1396, 1449, 1467, 1113, 1167, 934]
REBALANCED_65 = [2100, 2134, 2161, 2184, 1514, 1567, 1618, 1206, 1273, 1012]
PIECES = ["14689/256", "557/256", "13998/256", "552/256", "13852/256", "13994/256", "571/256", "14270/256", "14109/256",
          "588/256", "16377/256", "599/256", "14052/256", "14306/256", "581/256"]
# The clear form at N > T: variances less 1/4. Then the two parts of a blur.
CLEAR = [f"{4 * k * v * 10**5 - 1}/4" for v in (2255, 2282, 2309, 1669, 1707, 1339, 1994, 2019, 2045, 1449, 1484, 1167) for k in (1, 32)]
BLUR = [str(2**32 - 16), str(2**28)]
BOUND = -92.43


def line(arg, spoil=0):
    top, den = (list(map(int, arg.split("/"))) + [1])[:2]
    d, reach = divergence(top, den, spoil)
    return float(log(d, 2)), float(reach)


if __name__ == "__main__":
    args = sys.argv[1:] or [str(k * v * 10**5) for v in STOCK_65 + STOCK_87 + REBALANCED_65 for k in (1, 32)] + PIECES + CLEAR + BLUR
    with Pool() as pool:
        results = pool.map(line, args, 1)
    for arg, (d, reach) in zip(args, results):
        print(f"variance {arg}: divergence 2^{d:.2f}, range {reach:.1f} deviations")
    worst, control = max(d for d, reach in results), line("13998/256", 2**70)[0]
    print(f"worst 2^{worst:.2f}, bound 2^{BOUND}: {'holds' if worst <= BOUND else 'fails'}")
    print(f"control 2^{control:.2f}: {'seen' if control > BOUND else 'not seen'}")
    sys.exit(worst > BOUND or control <= BOUND)
