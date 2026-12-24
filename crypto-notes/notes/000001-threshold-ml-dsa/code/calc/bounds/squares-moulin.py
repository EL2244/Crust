"""Constants for proofs/lower-bounds/squares-moulin.md: unaided Moulin in the class of the bound on squares.

Run: python3 squares-moulin.py              prints each figure and asserts it
     python3 squares-moulin.py --controls   changes one input at a time; each change must break an assertion

The moments of sections 1 and 3 are exact (integers and fractions). The shares of admitted challenges and flips are also sampled.
Section 4 evaluates Theorem 1 of key-shifts.md with a ratio for each block, in floating point.
"""
import math
import random
import sys
from collections import defaultdict
from fractions import Fraction as Fr

P, Q, N, TAU, K = 16476570255361, 8380417, 256, 49, 2816
WT = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
WP = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
NB, VAR = 11264, 472433829120
IN = dict(cap=1250, beta=0.0172, smooth=2.0, test=2.0 ** -41, attempts=2.0 ** 60, passes=2.0 ** 59, length=555.0)
# scales g_1, g_2; the chains of the dither's two parts; the bound B, rounded down; a bound on p_0
SETS = {"small": (5, 20, (20, 715 * 2 ** 44), (19, 925 * 2 ** 41), 0.0522628, 0.607),
        "large": (6, 24, (20, 658 * 2 ** 44), (19, 754 * 2 ** 41), 0.0627158, 0.546),
        "lopsided 32": (4, 20, (20, 715 * 2 ** 44), (19, 925 * 2 ** 41), 0.0428311, 0.666),
        "lopsided 128": (5, 30, (20, 508 * 2 ** 44), (19, 830 * 2 ** 41), 0.0590881, 0.567)}
WINDOW = {"small": (1341888974713, 10705314658420), "large": (1608560234020, 10207528307714),
          "lopsided 32": (1101273326709, 11154463868027), "lopsided 128": (1516013002906, 10380283139127)}
STEPS = {"test": -20, "sampler": -26, "lattice": -40, "shape": -26, "wrap": -27, "oracle": -254}
EXPONENTS, MOVE = (0.0037, 0.5, 1.5, 5), 0.0014
VE = 1 / 3 - 2 / math.pi ** 2


def width(m, last):
    """Nominal width of Chain(m; last) over P, and the least inner width 13.2 sigma'/sigma of its sums."""
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    norms = [math.sqrt(sum(x * x for x in (a + [last])[:i])) for i in range(1, m + 2)]
    return 13.2 * norms[-1] / P, min(13.2 * x / y for x, y in zip(norms, norms[1:]))


def block():
    """Mean square of a coordinate, longest block in deviations, and the largest proxy of variance given the bits."""
    quarter = [Fr(sum((a + k * b) ** 2 for a, b in zip(WT, WP)), 4) for k in range(8)]
    mean = NB * sum(Fr(math.comb(7, k), 128) * x for k, x in enumerate(quarter))
    most = max(Fr(sum(abs(a + k * b) for a, b in zip(WT, WP)), 2) for k in range(8))
    return mean, float(NB * most) / math.sqrt(VAR), float(NB * max(quarter))


def flips():
    """Mean score, and E <f_1, f_2>^2 for c = c_0 + c', f_1 = c' + c'^*, f_2 = c' c'^*, on places 1 to 127, exactly."""
    cubic, linear = defaultdict(int), defaultdict(int)
    for j in range(1, N // 2):
        for i in range(1, N):
            i2, s = (i + j, 1) if i + j < N else (i + j - N, -1)      # the term c_(i+j) c_i of f_2 at j
            if i2 == 0:
                continue
            for k, t in ((j, 1), (N - j, -1)):                        # f_1 at j is c_j - c_(256-j)
                if k == i:
                    linear[(i2, i)] += s * t
                elif k == i2:
                    linear[(i, i2)] += s * t
                else:
                    cubic[tuple(sorted((i, i2, k)))] += s * t
    p2 = Fr((TAU - 1) * (TAU - 2), (N - 1) * (N - 2))
    p3 = p2 * Fr(TAU - 3, N - 3)
    row, sq = defaultdict(int), defaultdict(int)
    for (i, _), n in linear.items():
        row[i] += n
        sq[i] += n * n
    second = p3 * sum(m * m for m in cubic.values()) + sum(p2 * sq[i] + p3 * (row[i] ** 2 - sq[i]) for i in row)
    return Fr(127 * TAU * (TAU - 1), N - 1), second


def score(c):
    s = [0] * (N // 2 + 1)
    for a, (i, x) in enumerate(c):
        for k, y in c[:a]:
            d = abs(i - k)
            s[min(d, N - d)] += x * y * (1 if d <= N - d else -1)
    return sum(v * v for v in s[1:N // 2])


def sampled(n):
    rng, kept, both, mean, cross = random.Random(1), 0, 0, 0, 0
    for _ in range(n):
        c = [(i, rng.choice((-1, 1))) for i in rng.sample(range(N), TAU)]
        s, t = score(c), score([(c[0][0], -c[0][1])] + c[1:])
        kept, both, mean, cross = kept + (s <= IN["cap"]), both + (max(s, t) <= IN["cap"]), mean + s, cross + ((s - t) / 4) ** 2
    return kept / n, both / kept, mean / n, cross / n


def short(a, beta, d, gam, cut=0.05, t=0.99, batch=32):
    """Signs short of the mean capacity for a shown coordinate: Theorem 1 on the key's own shifts, centre 0."""
    al = [x / (1 + x) for x in gam]
    low, dmax, a2 = min(al), max(d), [x * x for x in d]
    star = math.sqrt(256 * sum(a2) + 2 * math.sqrt(30 * 256 * sum(x * x for x in a2)) + 60 * max(a2))
    rho = IN["length"] * dmax + star
    rho2 = rho + cut * star + 2 * 32 / low * math.sqrt(sum(x * x for x in a2))
    v, g0, n = VE * 4 / low ** 2, cut * dmax, 1 / low
    h2 = [4 * x / y ** 2 for x, y in zip(a2, al)]
    ln_c = dmax ** 2 * n * n / 2 + rho2 * n + v * rho2 ** 2 / 2 + g0 ** 2 * (n + v * rho2) ** 2 / (2 * (1 - v * g0 ** 2))
    ripple = sum(4 * math.exp(max(-700, -2 * math.pi ** 2 / ((1 + y + cut ** -2) * x))) for x, y in zip(h2, gam))
    total = math.exp(ln_c + VE * 128 * sum(h2)) * (2048 * a / (t * beta) * sum(math.pi ** 2 / (2 * x) + 0.5 for x in h2)
                                                   + 256 * IN["attempts"] * ripple)
    count = (1 - math.exp(-30)) ** 2 * IN["passes"] / (1 + IN["test"]) - 22 * batch * a / (1 - t) ** 2
    x = total / (count * K) + 3 * math.exp(-30) / K
    full = sum(math.log2(1 + y) for y in gam) / 22
    return full, full - count / IN["passes"] * (full - (x + math.sqrt(x)) / math.log(2))


def widen(a, root):
    """The exponent of the affinity after a move of Hellinger distance root at each of two views."""
    return -math.log(math.cos(math.acos(math.exp(-a)) + 4 * math.asin(root / 2)))


def rows():
    mean, longest, proxy = block()
    yield "1. mean square of a coordinate equals the variance", int(mean == VAR), 1
    yield "1. longest block, in deviations", round(longest, 1), 554.6
    yield "1. the cap on lengths holds it", int(longest <= IN["length"]), 1
    b = SETS["small"][4]
    yield "2. largest pass constant, small set", math.floor(989 * math.exp(-9 * b)) / 1000, 0.617
    yield "2. the shorter bound 9 B / 555, times 10^4", round(9 * b / IN["length"] * 1e4, 2), 8.48
    yield "2. signs at the ratio 160, less 0.002", round(math.log2(161) / 2 - 0.002, 3), 3.663
    es, second = flips()
    root = math.isqrt(second.numerator // second.denominator) + 1
    beta = 1 - (es + 2 * root) / (IN["cap"] + 1)
    yield "3. mean score of a challenge", round(float(es), 2), 1171.39
    yield "3. mean square of the cross term", round(float(second), 1), WANT_SECOND
    yield "3. share of admitted flips, at least", math.floor(10000 * beta) / 10000, 0.0172
    yield "3. the share that section 4 uses is no larger", int(IN["beta"] <= beta), 1
    events = -math.log(2 - 2 ** (1 / 512) * 1.0023 - 2.0 ** -137)
    yield "4. exponent of the affinity from the constants 1.0023, 511/512 and 2^-138", math.ceil(events * 1e4) / 1e4, 0.0037
    yield ("4. exponents from a key-free loss of 0.21 and 0.68 nats, at most",
           tuple(math.ceil(-100 * math.log(2 * math.exp(-x) - 1)) / 100 for x in (0.21, 0.68)), (0.48, 4.33))
    yield "4. the roots of the printed squared distances sum to under 0.0014", int(sum(2 ** (x / 2) for x in STEPS.values()) < MOVE), 1
    yield "4. this move raises the exponent 5 to at most", math.ceil(100 * widen(5, MOVE)) / 100, 5.54
    old = 2.0 ** 128 / 2 * 2.0 ** -384                               # two of 2^64 values of 48 bytes agree
    dominated = IN["attempts"] * K * 2.0 ** -98.9
    yield "4. view (b): the factor is under e^(2^-27), and 1.0023 and 2^-138 hold it", int(
        dominated < 2.0 ** -27 and 1.0022 * math.exp(2.0 ** -27) < 1.0023 and math.exp(2.0 ** -27) * 2.0 ** -139 + 2.0 ** -255 < 2.0 ** -138), 1
    th = 1 - 1 / P
    for name, (g1, g2, chain1, chain2, b, pmax) in SETS.items():
        (e1, in1), (e2, in2) = width(*chain1), width(*chain2)
        yield f"4. {name}: widths of the dither over P", (round(e1), round(e2)), WANT_WIDTH[name]
        yield f"4. {name}: the chains keep the inner width of the lemma on samplers above 1.9258", int(min(in1, in2) > 1.9258), 1
        theta = IN["length"] * 14 * g2 / th / math.sqrt(VAR) + (14 * g2 / th) ** 2 / (2 * VAR)
        p = pmax * math.exp(0.0114 * g2)
        yield f"4. {name}: on unit keys the exponent is under 0.0114 g_2 < 9 B, and the chance under 0.84", int(theta < 0.0114 * g2 < 9 * b and p < 0.84), 1
        # the admitted set holds the window less a cell at each end; E has total mass 1, so 6 sigma_x^2 c_E > 0.999
        least = 0.999 * (math.exp(-(WINDOW[name][0] + 2 ** 37) / (6 * VAR)) - math.exp(-(WINDOW[name][1] - 2 ** 37) / (6 * VAR)))
        yield f"4. {name}: each p_0(v) is above 0.51, and void attempts leave over 0.507", int(least > 0.51 and 0.51 * (1 - (1 - P / 2 ** 44) ** 2) > 0.507), 1
        s2 = IN["smooth"] ** 2
        steps = {"test": IN["attempts"] * IN["test"] ** 2 / 2 * (0.84 + 0.84 ** 2 / 0.16),
                 "sampler": 2 * dominated,
                 "lattice": IN["attempts"] * K * 4.1 * math.exp(-2 * math.pi ** 2 * s2 * e2 ** 2 / (e2 ** 2 + s2)),
                 "shape": IN["attempts"] * sum(n * 4.5 * (1 / (12 * e * e)) ** 4 for n, e in ((1280, e1), (1536, e2))) * 1.001,
                 "wrap": 2 * IN["attempts"] * K * (2.0 ** -100 + 2 * math.exp(-29 ** 2 / 2)),
                 "oracle": 4 * old}
        tail = max(1 - ((Q / 2 - 30 * e) * 2 * g) ** 2 / (2 * proxy) / math.log(2) for e, g in ((e1, g1), (e2, g2)))
        yield f"4. {name}: a coordinate of a block passes its bound with chance under 2^-400", int(tail < -400), 1
        logs = tuple(math.ceil(10 * math.log2(x)) / 10 for x in steps.values())
        yield f"4. {name}: log2 of the squared distances ({', '.join(steps)}), rounded up", logs, WANT_LOG[name]
        yield f"4. {name}: each is under its printed bound", int(all(x < y for x, y in zip(logs, STEPS.values()))), 1
        nonce = [th * math.sqrt(VAR) / (2 * g) for g in (g1, g2)]
        for noise, view in (([x * x / 160 for x in nonce], "(a)"), ([e * e + s2 + 1 / 12 for e in (e1, e2)], "(b)")):
            if (name, view) not in WANT_ROW:
                continue
            gam = [nonce[0] ** 2 / noise[0]] * 5 + [nonce[1] ** 2 / noise[1]] * 6
            d = [(nonce[0] ** 2 + noise[0]) ** -0.5] * 5 + [(nonce[1] ** 2 + noise[1]) ** -0.5] * 6
            got = [short(widen(a, MOVE), IN["beta"], d, gam) for a in EXPONENTS]
            row = (math.floor(got[0][0] * 1e4) / 1e4, *(math.ceil(x[1] * 1e4) / 1e4 for x in got))
            yield f"4. {name}, view {view}: full count; signs short at most, at exponents 0.0037, 0.5, 1.5 and 5", row, WANT_ROW[name, view]
            yield f"4. {name}, view {view}: signs at least, up to the exponent 5", math.floor((row[0] - row[-1]) * 100) / 100, WANT_NET[name, view]


WANT_SECOND = 818.0
WANT_WIDTH = {"small": (11432, 1810), "large": (10731, 1544), "lopsided 32": (11432, 1810), "lopsided 128": (8967, 1661)}
WANT_LOG = {"small": (-20.6, -26.4, -40.4, -28.1, -27.5, -255.0), "large": (-20.6, -26.4, -40.4, -26.3, -27.5, -255.0),
            "lopsided 32": (-20.6, -26.4, -40.4, -28.1, -27.5, -255.0), "lopsided 128": (-20.6, -26.4, -40.4, -27.1, -27.5, -255.0)}
WANT_ROW = {("small", "(a)"): (3.6654, 0.0002, 0.0016, 0.0028, 0.0053), ("small", "(b)"): (2.9607, 0.0002, 0.0016, 0.0028, 0.0053),
            ("large", "(a)"): (3.6654, 0.0002, 0.0014, 0.0023, 0.0045), ("large", "(b)"): (2.8666, 0.0002, 0.0014, 0.0023, 0.0044),
            ("lopsided 32", "(b)"): (3.1038, 0.0002, 0.002, 0.0034, 0.0065), ("lopsided 128", "(b)"): (2.8689, 0.0002, 0.0016, 0.0028, 0.0052)}
WANT_NET = {("small", "(a)"): 3.66, ("small", "(b)"): 2.95, ("large", "(a)"): 3.66, ("large", "(b)"): 2.86,
            ("lopsided 32", "(b)"): 3.09, ("lopsided 128", "(b)"): 2.86}

if __name__ == "__main__":
    if "--controls" in sys.argv:
        for key, value in (("cap", 1235), ("beta", 0.017), ("smooth", 1.0), ("test", 2.0 ** -30), ("passes", 2.0 ** 40), ("length", 500.0)):
            old, IN[key] = IN[key], value
            broken = sum(got != want for _, got, want in rows())
            IN[key] = old
            print(f"control {key} = {value:g}: {broken} figures change")
            assert broken > 0
    else:
        bad = 0
        for name, got, want in rows():
            bad += got != want
            print(f"{'pass' if got == want else 'FAIL'} {name}: {got}")
        kept, share, mean, cross = sampled(10000)
        print(f"sampled, 10,000 challenges: admitted {kept:.2f}, flips admitted {share:.2f}, mean score {mean:.0f}, cross term {cross:.0f}")
        assert bad == 0 and kept > 0.25 and 0.507 * (1 - 0.75 ** 16) > 0.5
