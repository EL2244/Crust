"""The price in bytes of a nonce from opened squares: the constants of the bound on the pass chance, the signs given
away, the least bytes over all ratios of nonce to noise, and unaided Moulin against the premises.

Run: python3 squares-bytes.py              prints each figure and asserts it
     python3 squares-bytes.py --controls   changes one input at a time; each change must break an assertion

Integrals are bounded by sums at the worse end of each step, and the least cost by cells, each bounded at its worse
corners. The arithmetic is floating point, and each asserted margin is far above its rounding.
"""
import heapq
import math
import sys

import numpy as np

LN2 = math.log(2)
N = (1280, 1536)             # coordinates of the two parts of the nonce (FIPS 204, ML-DSA-65)
K = sum(N)
IN = dict(
    tau=49, key_var=20 / 3,  # weight of a challenge, variance of a coefficient of the key
    w1=124000.0, w2=24500.0, # the reference widths of a whole response
    slope=6.7, factor=1.018, # the pass chance is at most factor * exp(-slope * min(b, 2/9))
    extra=0.0015,            # passes at other shifts: at most the pass chance plus this
    short=0.0012,            # signs given away for each coordinate
    log_cap=-38.0,           # the cap has mass over 2^(log_cap + 0.2), so a group holds 2^(55 + log_cap) counted passes
)
CUT = {1280: 0.1925, 1536: 0.1755}   # the cut s on the cotangent of the angle, for each part
SLOPE = {1280: 6.72, 1536: 6.76}     # the slope that the cut gives, rounded down
B_MAX = 2 / 9
SX = math.sqrt(472433829120)         # unaided Moulin: deviation of a nonce coordinate
SETS = {   # scales, whole dithers, bound B, most signers, bound on the chance p0(v) of its test, p0 taken for the exact test
    "small": ((5, 20), (11432, 1810), 0.0522628, 40, 0.607, 0.617),
    "large": ((6, 24), (10731, 1544), 0.0627158, 128, 0.546, 0.562),
}


def cap(n, s, steps=200000):
    """Bounds on A = Pr[U >= a] from below and on the rate h = density(a) / A from below, for a = s / sqrt(1 + s^2)."""
    a = s / math.sqrt(1 + s * s)
    e = (n - 3) / 2
    rel = lambda u: math.exp(e * (math.log1p(-u * u) - math.log1p(-a * a)))
    end, low, high = a + 0.25, 0.0, 0.0
    d = (end - a) / steps
    for i in range(steps):
        high += rel(a + i * d) * d
        low += rel(a + (i + 1) * d) * d
    high += rel(end) * (1 - end)
    ln_density = math.lgamma(n / 2) - math.lgamma((n - 1) / 2) - math.log(math.pi) / 2 + e * math.log1p(-a * a)
    return (ln_density + math.log(low)) / LN2, 1 / high


def slope(n):
    s = CUT[n]
    log_a, h = cap(n, s)
    return log_a, h * (1 + (s + 2 * B_MAX / math.sqrt(n)) ** 2) ** -1.5 / math.sqrt(n)


def parts(w1=None, w2=None):
    """B_1^2 and B_2^2: the mean squared shift of a stock key in each part, over the squared width."""
    return [IN["tau"] * n * IN["key_var"] / w ** 2 for n, w in zip(N, (w1 or IN["w1"], w2 or IN["w2"]))]


def nonce(name):
    return [SX / (2 * g) for g in SETS[name][0]]


def whole(name, t):
    """Unaided Moulin's widths with t whole dithers."""
    return [math.sqrt(x ** 2 + t * e ** 2) for x, e in zip(nonce(name), SETS[name][1])]


def long_keys(n):
    """The chance that n coefficients, uniform on [-4, 4], have a squared length of 20 n / 3 or more."""
    one = np.zeros(17)
    for v in range(-4, 5):
        one[v * v] += 1 / 9
    total, power = np.ones(1), one
    for bit in bin(n)[:1:-1]:
        if bit == "1":
            total = np.convolve(total, power)
        power = np.convolve(power, power) if len(power) < 16 * n else power
    return float(total[math.ceil(20 * n / 3):].sum())


def under_line(n, lam, b):
    """The largest ratio, over some lengths of nonce plus noise, of the chance of the cap after the shift to the line."""
    c, base = lam * b, cap(n, CUT[n], 20000)[0]
    worst = 0.0
    for rho in (0.05, 0.25, 0.5, 0.8, 1.0, 1.25, 2.0, 5.0):
        moved = cap(n, CUT[n] + b / math.sqrt(n * rho), 20000)[0]
        worst = max(worst, 2 ** (moved - base) / (math.exp(-c) * (1 + c / 2 * (rho - 1))))
    return worst


def b_low(t, lo, hi, sq=None):
    """A lower bound on b over the cell lo <= ratios <= hi."""
    sq, own = sq or parts(), lambda g: (g + t) / (g + 1)
    best = sum(sq) * own(max(hi))
    for j, k in ((0, 1), (1, 0)):
        best = max(best, sq[j] * own(hi[j]) + sq[k] * lo[j] / (1 + lo[j]) * (1 + t / hi[k]))
    return math.sqrt(best)


def chance(b):
    return min(1.0, IN["factor"] * math.exp(-IN["slope"] * min(b, B_MAX)))


def signs(g):
    return max(0.0, sum(n * math.log2(1 + x) / 2 for n, x in zip(N, g)) - IN["short"] * K)


def cost_low(t, s, a, lo, hi, sq=None):
    """A lower bound in MB on (s p S + a K) / (p + extra) over the cell. It falls in p while s S extra < a K, and the
    signs are cut so that this holds."""
    p, n = chance(b_low(t, lo, hi, sq)), min(signs(lo), a * K / (s * IN["extra"]))
    return (s * p * n + a * K) / (p + IN["extra"]) / 8e6


def least(t, s, a, sq, gap):
    """The least cost over ratios in (0, 2^64]^2: a lower bound, and a point whose value lies within the gap of it."""
    edges = [0.0] + [2.0 ** i for i in range(-12, 13)] + [2.0 ** 64]
    heap = [(cost_low(t, s, a, (x, y), (u, v), sq), (x, y), (u, v))
            for x, u in zip(edges, edges[1:]) for y, v in zip(edges, edges[1:])]
    heapq.heapify(heap)
    best = (math.inf, None)
    while True:
        low, lo, hi = heapq.heappop(heap)
        mid = tuple(math.sqrt(x * y) if x > 0 else y / 2 for x, y in zip(lo, hi))
        best = min(best, (cost_low(t, s, a, mid, mid, sq), mid))
        if best[0] - low <= gap:
            return low, best[1]
        for c0 in ((lo[0], mid[0]), (mid[0], hi[0])):
            for c1 in ((lo[1], mid[1]), (mid[1], hi[1])):
                l, h = (c0[0], c1[0]), (c0[1], c1[1])
                heapq.heappush(heap, (cost_low(t, s, a, l, h, sq), l, h))


def given_away(k, loss):
    """Signs a pass that Theorems 3 and 4 give away on k coordinates at B' = 2^-22, Y = 2^32, J = 2^64, 2^59 passes and
    ratios from 2^-10 to 2^64, divided by K."""
    b, y, j, g = 2.0 ** -22, 2.0 ** 32, 2.0 ** 64, 1 + 2.0 ** 10
    chi = b * b / (4 * k)
    ln_tail = -k + k / 2 * LN2 + chi * y * y
    base = k / 2 * math.log(1 + chi * 2.0 ** 64)
    capv = 2 * k * g + base
    ln_slack = math.log(j) + ln_tail + math.log(1 + 2 * (j * capv + k + 2 * chi * y * y + base))
    total = loss + 2.0 ** -100 * j * capv + 1e-9
    away = (total * (1 + chi) / (chi * 2.0 ** 59 * LN2) + 33 * k * (k * chi * chi / 2 + 1e-12)) / K
    return away, ln_tail / LN2, math.log2(capv), ln_slack / LN2


def rows():
    out = []
    at_most = lambda name, got, want: out.append((name, got, want, got <= want))
    at_least = lambda name, got, want: out.append((name, got, want, got >= want))

    for n in N:
        log_a, lam = slope(n)
        at_least(f"log2 of the mass of the cap, {n} coordinates", log_a, IN["log_cap"] + 0.2)
        at_least(f"slope, {n} coordinates", lam, max(SLOPE[n], IN["slope"]))
        for b in (0.05, B_MAX):
            at_most(f"  check at b = {b:.3f}: chance of the cap after the shift over the line", under_line(n, IN["slope"], b), 1.0)
    c = IN["slope"] * B_MAX
    at_most("largest exponent psi", c, 1.5)
    at_most("exp(-psi) - (1 - psi/2) at psi = 1.5", math.exp(-1.5) - 0.25, 0.0)
    m, d = 2.0 ** (55 + IN["log_cap"]), 1 / 115
    miss = 15 * math.exp(-d * d * m / 2) + math.exp(-d * d * m * (1 - d) / (1 + d) / (2 + d)) + math.exp(-2 * 2.0 ** (-30 + 55 - 16))
    at_most("chance that a group is not found", miss, 0.114)
    at_most("factor (1 + d)/(1 - d) (1 + 2^-15 e^1.5)", (1 + d) / (1 - d) * (1 + 2.0 ** -15 * math.exp(1.5)), IN["factor"])
    at_least("divergence of 7/8 from 1/16", 0.875 * math.log(14) + 0.125 * math.log(0.125 / 0.9375), 2.057)
    at_most("largest 1.9 i 16^-i, plus 2^-100", 1.9 / (math.e * math.log(16)) + 2.0 ** -100, 0.26)
    at_most("passes at other shifts: chance that a group is not found", 16 * math.exp(-2 * 2.0 ** (-24 + 45 - 16)) * 1.001, 0.125)
    at_most("passes at other shifts: 2^-11 + 16 / 2^14", 2.0 ** -11 + 16 / 2 ** 14, IN["extra"])
    for k in (K,) + N:
        away, tail, capv, slack = given_away(k, 2.0)
        at_most(f"signs given away on {k} coordinates, over K", away, 0.0004)
        at_most("  log2 of tail", tail, -900)
        at_most("  log2 of cap", capv, 23)
        at_most("  log2 of slack", slack, -700)
    at_most("capacity of a ratio under 2^-10", math.log2(1 + 2.0 ** -10) / 2, 0.0008)
    at_most("  0.0008 plus 0.0004", 0.0008 + 0.0004, IN["short"] + 1e-12)
    at_least("share of stock keys at or over the mean squared length in both parts", long_keys(N[0]) * long_keys(N[1]), 0.24)
    for name, (_, _, b, most, rate, p0) in SETS.items():
        at_least(f"unaided Moulin, {name} set: B against the mean shift", b, math.sqrt(sum(parts(*nonce(name)))))
        for x, w in zip(nonce(name), (IN["w1"], IN["w2"])):
            at_most(f"  width at ratio 160 and {most} signers", x * math.sqrt(1 + most / 160), w)
        at_most("  p0 exp(9 B)", p0 * math.exp(9 * (b + 1e-7)), 0.989)
        at_most("  rate of its own test against p0", rate + 2.0 ** -12 + 2.0 ** -138, p0)
    return out


PRICES = [   # name, signers, bits a sign, bits a coordinate of an attempt, widths or B_j, asserted lower bound in MB
    ("unaided Moulin's prices", 3, 160, 158, None, 0.076),
    ("unaided Moulin's prices", 17, 162, 158, None, 0.120),
    ("unaided Moulin's prices", 67, 164, 158, None, 0.163),
    ("unaided Moulin's prices", 128, 165, 158, None, 0.185),
    ("unaided Moulin's prices, B_1 = 0.0080 and B_2 = 0.0424", 17, 162, 158, (0.0080, 0.0424), 0.147),
    ("hidden values of 44 bits", 17, 92, 88, None, 0.067),
    ("openings of 47 bits alone, two for each coordinate", 17, 47, 94, None, 0.062),
    ("unaided Moulin's prices, widths 134241 and 24500", 17, 162, 158, (134241, 24500), 0.119),
    ("unaided Moulin's prices, no bound on the first width", 17, 162, 158, (math.inf, 24500), 0.112),
    ("unaided Moulin's prices, widths 124000 and 28000", 17, 162, 158, (124000, 28000), 0.111),
    ("unaided Moulin's prices, widths 134241 and 22587", 128, 165, 158, (134241, 22587), 0.188),
]


def prices(show):
    bad = 0
    for name, t, s, a, w, want in PRICES:
        sq = None if w is None else parts(*w) if w[1] > 1 else [x * x for x in w]
        low, g = least(t, s, a, sq, 2e-4 if w is None else 1e-5)
        ok = want <= low < want + 0.001
        bad += not ok
        if show:
            p = chance(b_low(t, g, g, sq))
            print(f"{'pass' if ok else 'FAIL'} {name}, {t} signers: at least {math.floor(low * 1e4) / 1e4:.4f} MB; near ratios "
                  f"{g[0]:.2g} and {g[1]:.2g}, {signs(g) / K:.2f} signs a coordinate, pass chance at most {p:.2f}")
    return bad


def points(show):
    """Figures that the text prints: name, values, the printed values, and the digits. Bounds in MB are rounded down."""
    down = lambda x: math.floor(x * 1e3) / 1e3
    at = lambda s, a, g: [down(cost_low(17, s, a, (g, g), (g, g)))]
    small = SETS["small"]
    mean = {k: math.sqrt(sum(parts(*nonce(k)))) for k in SETS}
    out = [("MB at 17 signers, unaided Moulin's prices, both ratios 160", at(162, 158, 160), [0.275], 3),
           ("MB at 17 signers, unaided Moulin's prices, both ratios 2^-12", at(162, 158, 2.0 ** -12), [0.122], 3),
           ("shift of a stock key over the reference widths", [math.sqrt(x) for x in parts()], [0.00521, 0.02891], 5),
           ("small set: B over the mean shift", [small[2] / mean["small"]], [1.24], 2),
           ("small set: B, split as the mean shift, over the widths with 40 whole dithers",
            [small[2] / mean["small"] * math.sqrt(x) for x in parts(*whole("small", 40))], [0.0080, 0.0424], 4),
           ("large set: widths with 128 whole dithers", whole("large", 128), [134241, 22587], 0),
           ("large set: least number of whole dithers with a first width over the reference",
            [next(t for t in range(1, 999) if whole("large", t)[0] > IN["w1"])], [106], 0)]
    for k, sigma, shift, bar, rate in (("small", [68734, 17183], 0.0423, 0.718, 0.608), ("large", [57278, 14320], 0.0507, 0.670, 0.547)):
        b, most = SETS[k][2], SETS[k][3]
        out += [(f"{k} set: widths of the nonce", nonce(k), sigma, 0),
                (f"{k} set: widths at ratio 160 and {most} signers, rounded up",
                 [math.ceil(x * math.sqrt(1 + most / 160)) for x in nonce(k)], [76847, 19212], 0),
                (f"{k} set: mean shift", [mean[k]], [shift], 4),
                (f"{k} set: bound on the pass chance at B and ratio 160", [chance(b * math.sqrt(160 / 161))], [bar], 3),
                (f"{k} set: rate of its own test, rounded up", [math.ceil((SETS[k][4] + 2.0 ** -11) * 1e3) / 1e3], [rate], 3)]
    bad = 0
    for name, got, want, d in out:
        ok = all(abs(x - y) <= 0.5001 * 10.0 ** -d for x, y in zip(got, want))
        bad += not ok
        if show:
            print(f"{'pass' if ok else 'FAIL'} {name}: " + " and ".join(f"{x:.{d}f}" for x in got))
    return bad


def failures(show):
    bad = 0
    for name, got, want, ok in rows():
        bad += not ok
        if show:
            print(f"{'pass' if ok else 'FAIL'} {name}: {got:.5g} against {want:.5g}")
    return bad + prices(show) + points(show)


def main():
    bad = failures(True)
    if "--controls" in sys.argv:
        for key, value in (("slope", 6.9), ("factor", 1.012), ("log_cap", -39.0), ("log_cap", -37.5), ("extra", 0.001),
                           ("short", 0.001), ("w2", 22000.0), ("key_var", 6.0)):
            old, IN[key] = IN[key], value
            seen = failures(False) - bad
            IN[key] = old
            print(f"control {key} = {value}: {seen} rows break")
            assert seen > 0
    assert bad == 0, f"{bad} rows differ"


main()
