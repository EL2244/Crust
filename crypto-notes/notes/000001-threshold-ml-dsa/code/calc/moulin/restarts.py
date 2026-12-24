#!/usr/bin/env python3
"""Failed key generations and refused words of unaided Moulin (proofs/moulin-unaided-restarts.md).

Run: python3 restarts.py
Part 1 bounds from below the chance that a plain draw of matrix, key and quotient mask is valid, in exact arithmetic.
Part 2 forms the factors of the theorems at the caps. Part 3 counts three small games whole. Each check has a control.
Only the standard library is used.
"""
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, exp, factorial, log2, sqrt

Q = 8380417
P = 240 * Q * 2**13 + 1
bad = []


def check(text, ok):
    print(("pass " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


def signed_sums(weights):
    """The distribution of half the sum of the weights under independent signs, as counts."""
    out = {}
    for signs in product((1, -1), repeat=len(weights)):
        x = sum(a * b for a, b in zip(signs, weights)) // 2
        out[x] = out.get(x, 0) + 1
    return out


UNIFORM = {x: 1 for x in range(-4, 5)}
WIDE, NARROW = signed_sums((1, 2, 4, 8, 15)), signed_sums((1, 1, 2, 2))
SETS = (("standard", UNIFORM, UNIFORM, 16, 181888, 3184000000, 2561),
        ("lopsided 1", WIDE, NARROW, 25, 205062, 2441406250, 9601),
        ("lopsided 2", WIDE, NARROW, 36, 250040, 3600000000, 9601))


def moment(dist, k):
    return F(sum(c * x**k for x, c in dist.items()), sum(dist.values()))


def moments(cum):
    m = [F(1)]
    for i in range(1, len(cum)):
        m.append(sum(comb(i - 1, j - 1) * cum[j] * m[i - j] for j in range(1, i + 1)))
    return m


def cumulants(m):
    k = [F(0)]
    for i in range(1, len(m)):
        k.append(m[i] - sum(comb(i - 1, j - 1) * k[j] * m[i - j] for j in range(1, i)))
    return k


def majorant(nodes):
    """Coefficients of the polynomial in y that meets sqrt(y) twice at each y = x^2, by divided differences."""
    xs = [x for x in nodes for _ in (0, 1)]
    ys, col, top = [x * x for x in xs], list(xs), []
    for order in range(len(xs)):
        top.append(col[0])
        col = [1 / (2 * xs[i]) if ys[i + order + 1] == ys[i] else (col[i + 1] - col[i]) / (ys[i + order + 1] - ys[i])
               for i in range(len(col) - 1)]
    poly = [F(0)]
    for c, y in zip(reversed(top), reversed(ys)):
        poly = [a - y * b for a, b in zip([F(0)] + poly, poly + [F(0)])]
        poly[0] += c
    return poly


def hermite_nodes(m):
    """The positive roots of the Hermite polynomial of degree 2m, to three decimals. Any positive nodes serve."""
    def he(x):
        a, b = 1.0, x
        for k in range(1, 2 * m):
            a, b = b, x * b - k * a
        return b
    grid = [i / 1000 for i in range(1, 12000)]
    return [F(round(1000 * a), 1000) for a, b in zip(grid, grid[1:]) if he(a) * he(b) < 0]


def mean_size(dist, terms, m=12):
    """A bound on E|X| for X a sum of this many terms U s, with U uniform on [-1/2, 1/2]."""
    one = [moment(dist, k) / (2**k * (k + 1)) if k % 2 == 0 else F(0) for k in range(4 * m - 1)]
    total = moments([terms * c for c in cumulants(one)])
    scale = F(round(1000 * sqrt(total[2])), 1000)
    poly = majorant([scale * x for x in hermite_nodes(m)])
    return sum(c * total[2 * i] for i, c in enumerate(poly[:2 * m]))


def power(dist, n, top):
    """The counts of the sum of n squares, up to top, by the recurrence for a power of a polynomial."""
    p = {}
    for x, c in dist.items():
        p[x * x] = p.get(x * x, 0) + c
    rest = [(i, c) for i, c in p.items() if i]
    q = [p[0]**n]
    for k in range(1, top + 1):
        q.append(sum(((n + 1) * i - k) * c * q[k - i] for i, c in rest if i <= k) // (k * p[0]))
    return q


def first_test(d1, d2, w, cap, sizes=(1280, 1536), known={}):
    """The chance that the first bit of the key test is 0."""
    key = (id(d1), sizes[0])
    if len(known.get(key, ())) <= cap:
        run, known[key] = 0, []
        for c in power(d1, sizes[0], cap):
            run += c
            known[key].append(run)
    below = sum(c * known[key][cap - w * v] for v, c in enumerate(power(d2, sizes[1], cap // w)))
    return 1 - F(below, sum(d1.values())**sizes[0] * sum(d2.values())**sizes[1])


def raw_moments(scales, n, top, shift):
    """Moments of the bound on the second sum for normal keys in the cyclic ring of degree n."""
    def squared(real):
        k = [F(0)] + [factorial(i - 1) * (2**(i - 1) if real else 1) * sum(x**i for x in scales) for i in range(1, 2 * top + 1)]
        k[1] = -shift * max(scales)
        return cumulants(moments(k)[::2])
    a, b = squared(False), squared(True)
    return moments([((n // 2 - 1) * x + 2 * y / 2**i) / n**i for i, (x, y) in enumerate(zip(a, b))])


def second_test(d1, d2, w, cap, top=20):
    m = raw_moments([256 * moment(d1, 2)] * 5 + [256 * w * moment(d2, 2)] * 6, 256, top, F(1, 5))
    return min(m[i] / F(cap)**i for i in range(1, top + 1))


def under_normal(dist, top, variance=None):
    v = variance or moment(dist, 2)
    return all(moment(dist, 2 * k) <= F(factorial(2 * k), 2**k * factorial(k)) * v**k for k in range(1, top + 1))


def second_sum(s, sign):
    n = len(s)
    return sum(sum(s[k] * s[(k + j) % n] * (sign if k + j >= n else 1) for k in range(n))**2 for j in range(1, n // 2))


def part1():
    print("Part 1: the chance of a valid key")
    poly = majorant([F(1), F(2), F(4)])
    at = lambda p, x: sum(c * x**(2 * i) for i, c in enumerate(p))
    check("the polynomial lies above the size", all(at(poly, F(i, 10)) >= F(i, 10) for i in range(100)))
    check("control: lowered by 1/1000 it does not", not all(at(poly, F(i, 10)) - F(1, 1000) >= F(i, 10) for i in range(100)))
    small = [sum(x * x for x in s[:3]) + 2 * sum(x * x for x in s[3:]) for s in product(range(-4, 5), repeat=5)]
    check("the recurrence counts a small case", first_test(UNIFORM, UNIFORM, 2, 40, (3, 2)) == F(sum(x > 40 for x in small), 9**5))
    check("control: another weight gives another count", first_test(UNIFORM, UNIFORM, 3, 40, (3, 2)) != F(sum(x > 40 for x in small), 9**5))
    check("even moments up to 80 lie under the normal ones", all(under_normal(d, 40) for d in (UNIFORM, WIDE, NARROW)))
    check("control: not at nine tenths of the variance", not under_normal(UNIFORM, 40, F(6)))
    keys = list(product((-1, 0, 1), repeat=8))
    mean = lambda sign, i: F(sum(second_sum(s, sign)**i for s in keys), len(keys))
    normal = raw_moments([8 * F(2, 3)], 8, 4, F(1, 5))
    check("degree 8: negacyclic under cyclic under normal", all(mean(-1, i) <= mean(1, i) <= normal[i] for i in range(1, 5)))
    check("control: not at half the variance", not all(mean(1, i) <= raw_moments([8 * F(1, 3)], 8, 4, F(1, 5))[i] for i in range(1, 5)))
    out = {}
    for name, d1, d2, w, cap0, cap1, m in SETS:
        size = mean_size(d1, 1280) + F(4, Q) + F(1, 2)
        fits = 1 - 1536 * size / (2**20 - m)
        fits += (1 - fits)**2 / 2 - (1 - fits)**3 / 6       # exp(-x) >= 1 - x + x^2/2 - x^3/6
        one, two = first_test(d1, d2, w, cap0), second_test(d1, d2, w, cap1)
        out[name] = fits - one - two - F(1, 2**19)
        low, high = (F(967, 1000), F(67, 1000)) if name == "standard" else (F(895, 1000), F(56, 1000))
        check(f"{name}: range over {float(low)}, first bit under 0.0051, second bit under {float(high)}",
              fits >= low and one <= F(51, 10000) and two <= high)
        print(f"      {name}: mean quotient {float(size):.2f}, range {float(fits):.4f}, first bit {float(one):.4f}, "
              f"second bit {float(two):.4f}, valid {float(out[name]):.4f}")
    check("valid with chance 0.89 or more, standard key", out["standard"] >= F(89, 100))
    check("valid with chance 0.83 or more, lopsided key", min(out["lopsided 1"], out["lopsided 2"]) >= F(83, 100))
    check("control: a cap of nine tenths loses the bound", second_test(UNIFORM, UNIFORM, 16, 3184000000 * 9 // 10) > F(11, 100))


def part2():
    print("Part 2: factors")
    a = [1, 6]
    while len(a) < 13:
        a.append(7 * a[-1] - a[-2])
    var = 13.2**2 * sum(x * x for x in a)
    for name, cap, rate, p, usual in (("standard", 16 * 1280, -60.4, 0.89, 0.96), ("lopsided", 225 * 1280, -56.5, 0.83, 0.89)):
        check(f"{name}: rate 2^{log2(cap / 2 / var):.2f} is under 2^{rate}", log2(cap / 2 / var) <= rate)
        check(f"control: not for twice the squared length", log2(cap / var) > rate)
        factor = exp((2**22 + 1) * (2**-88.5 + 2**20 * 2**rate)) * 2**(139 / 2**20)
        check(f"{name}: factor {factor:.5f} is under 1.0002", factor < 1.0002)
        print(f"      {name}: 1/p costs {log2(1.0002 / p):.2f} bit, and {log2(1.0002 / usual):.2f} at p = {usual}; "
              f"with no clearing {', '.join(str(next(k for k in range(1, 99) if (1 - usual)**k < 2.0**-e)) for e in (10, 20, 40))} "
              f"tries give a key but for 2^-10, 2^-20, 2^-40")
    check("draws 1280 * 2^-98.9 under 2^-88.5; samplers 1280 * 2^-401 under 2^-390", log2(1280) - 98.9 < -88.5 and log2(1280) - 401 < -390)
    check("no wrap: P is over (2^20 + 9,601) q; 1.0002 / 0.83 is under 1.21", P > (2**20 + 9601) * Q and 1.0002 / 0.83 < 1.21)
    check("Hoeffding: 2 * 2^-40 * 2^255.9 is over 2^216", 1 - 40 + 255.9 > 216)
    check("seeds and trapdoors under 2^-271", (2**22 + 1) * 2.0**(180 - 512) + (2**22 + 2) * 2.0**-294 < 2.0**-271)
    rates = (("P", P), ("q", Q), ("p0", 2**50 - 591), ("p1", 2**34 - 143), ("p2", 2**34 - 207), ("p3", 2**46 - 1103),
             ("2 hL", 9 * 2**153), ("2 hK", 3 * 2**48))
    print("      a word is refused with chance: " + ", ".join(f"{n} 2^{log2(1 - F(m, 2**(m - 1).bit_length())):.1f}" for n, m in rates))


def tries(cap, count, free):
    """Keys 0 to 7, where 0 is weak and 6, 7 are invalid. The best chance to hold the weak key in count tries."""
    if count == 0 or cap == 0:
        return F(0)
    return F(1, 8) + F(5, 8) * tries(cap - (not free), count - 1, free) + F(2, 8) * tries(cap, count - 1, free)


def game(t, caps, trials, rule):
    """The same keys among parties with caps on records. The adversary picks who sends on which trial, corrupts up to
    t - 1 parties at any time, and sees a key once all honest parties have sent. The best chance to see the weak key."""
    n = len(caps)

    def close(honest, kept, waiting, left):
        for k, sent in enumerate(waiting):
            if all(i in sent for i in honest):
                rest = waiting[:k] + waiting[k + 1:]
                stay = tuple(x + (i in sent) for i, x in enumerate(kept))
                valid = close(honest, kept if rule == "early" else stay, rest, left)
                return F(1, 8) + F(5, 8) * valid + F(2, 8) * close(honest, kept, rest, left)
        return best(honest, kept, waiting, left)

    @lru_cache(None)
    def best(honest, kept, waiting, left):
        value = F(0)
        for i in honest:
            if kept[i] + sum(i in sent for sent in waiting) < caps[i]:
                for sent in {s for s in waiting if i not in s}:
                    k = waiting.index(sent)
                    more = waiting[:k] + waiting[k + 1:] + (tuple(sorted(sent + (i,))),)
                    value = max(value, close(honest, kept, tuple(sorted(more)), left))
                if left:
                    value = max(value, close(honest, kept, tuple(sorted(waiting + ((i,),))), left - 1))
            if n - len(honest) < t - 1:
                cut = [tuple(j for j in sent if j != i) for sent in waiting]
                value = max(value, close(tuple(j for j in honest if j != i), kept, tuple(sorted(s for s in cut if s)),
                                         left + sum(not s for s in cut)))
        return value

    return best(tuple(range(n)), (0,) * n, (), trials)


def draws(leak):
    """Two values modulo 5 from five words of three bits. It tells whether the leak is independent of the values."""
    joint = {}
    for words in product(range(8), repeat=5):
        kept = [i for i, x in enumerate(words) if x < 5][:2]
        if len(kept) == 2:
            key = (leak(words[:kept[1] + 1]), (words[kept[0]], words[kept[1]]))
            joint[key] = joint.get(key, 0) + 1
    seen = {k[0] for k in joint}
    return all(len({joint.get((s, v), 0) for v in product(range(5), repeat=2)}) == 1 for s in seen)


def part3():
    print("Part 3: three small games")
    check("the weak key comes with at most cap * (1/8) / (6/8)", all(tries(c, 16, False) <= c * F(1, 6) for c in (1, 2, 3)))
    check("the factor 1/p is met as tries grow", F(1, 6) - tries(1, 16, False) < F(1, 10**9))
    check("control: with free aborts after the seed the bound fails", tries(1, 16, True) > F(4, 5))
    shapes = ((2, (1, 1)), (2, (1, 1, 1)), (3, (1, 1, 1)), (3, (1, 1, 1, 1)), (4, (1, 1, 1, 1)), (3, (2, 2, 2)), (3, (1, 1, 3)))
    check("split sends and corruptions: never above the largest cap * (1/8) / (6/8)",
          all(game(t, caps, 7, "strict") <= max(caps) * F(1, 6) for t, caps in shapes))
    strict, early, uneven = game(3, (1, 1, 1), 7, "strict"), game(3, (1, 1, 1), 7, "early"), game(3, (1, 1, 3), 7, "strict")
    print(f"      3 of 3, seven trials: {float(strict):.3f} at caps of 1, {float(early):.3f} if valid keys are struck too, "
          f"{float(uneven):.3f} at caps 1, 1, 3")
    check("control: a record struck before the check loses the bound", early > F(3, 5))
    check("control: the least cap does not bound the chance", uneven > F(2, 5))
    check("places and values of refused words are independent of the kept values",
          draws(lambda w: tuple(x if x >= 5 else None for x in w)))
    check("control: a test that stops at the top bit is not", not draws(lambda w: tuple(x >> 2 for x in w)))


part1()
part2()
part3()
print("all checks pass" if not bad else "FAILED")
sys.exit(1 if bad else 0)
