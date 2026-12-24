"""Figures and small checks for proofs/lower-bounds/rounds-factor.md.

Run: python3 rounds-factor.py

Part 1 evaluates Corollaries 28 and 32 and Proposition 29, and Corollary 32 also in gates. Part 2 checks the constants of
their proofs and the inequality of Lemma 30. Part 3 plays both forgers at small sizes on ideal tables, beside the bounds of
Theorems 27 and 31. Challenges, factors and classes are uniform draws, a session lands by a rule that reads its own
challenge, and a run of Grover's search is drawn from its exact distribution given the number of marks. No lattice and no
hash function take part.
"""
from math import asin, ceil, comb, exp, expm1, floor, log, log1p, log2, pi, sin, sqrt

import numpy as np

SETS = (("ML-DSA-44", 39, 128), ("ML-DSA-65", 49, 192), ("ML-DSA-87, held to 192", 60, 192))
bits = lambda tau: log2(comb(256, tau)) + tau
down = lambda v: floor(10 * v) / 10
up = lambda v: ceil(10 * v) / 10
ok = lambda text, good: print("ok  " if good else "FAIL", text)
XS = [2.0 ** (-10 + 11 * i / 2000) for i in range(2001)]


def free_cost(b, g, f, q, lists=1):
    """log2 of the cost of Corollary 28 (a) at p = 1, on one list or two, or None outside its range."""
    r = min(f, g - 40)
    if g < 41 or g - r > b - 41:
        return None
    top = max((b + g - r) / 2, g)
    return top + log2(min((2.0 ** (q - top) + lists * 1.001 * sqrt(x) * 2.0 ** ((b + g - r) / 2 - top) + 1.011 * x * 2.0 ** (g - top))
                          / (0.996 * -expm1(-x)) for x in XS))


def beaten(b, f, level, q, lists=1):
    lo, hi = 41.0, level + 1.0
    while hi - lo > 1e-4:
        mid = (lo + hi) / 2
        c = free_cost(b, mid, f, q, lists)
        lo, hi = (mid, hi) if c is not None and c < level else (lo, mid)
    return down(lo)


def tail(n, trials, chance):
    """The chance of n or more successes."""
    term, below = (1 - chance) ** trials, 0.0
    for k in range(n):
        below += term
        term *= (trials - k) / (k + 1) * chance / (1 - chance)
    return max(0.0, 1 - below)


def repeats(n, m, chance):
    """The chance of (n - 1) / 2 or more successes in m trials, where trial j has the chance (j - 1) * chance."""
    below = np.zeros(ceil((n - 1) / 2))
    below[0] = 1.0
    for j in range(m):
        below[1:] = below[1:] * (1 - j * chance) + below[:-1] * j * chance
        below[0] *= 1 - j * chance
    return max(0.0, 1 - below.sum())


def one_list(p, low, high, a, m, delta):
    """The bound of Theorem 27."""
    star = high / (1 - m * high)
    return p * low / star * (-expm1(-a * (1 - a / 2) * (m - 1) ** 2 * star) - 1.5 * m * star - a * m * m * star * delta)


def figures():
    print("1. Bits of G that the forger with a free field of 2^f values beats, at p = 1 and Q = 2^(level/2 - 6)")
    fs = (0, 10, 20, 30, 35, 37, 40, 45, 50)
    print("   f", fs)
    for name, tau, level in SETS:
        print("  ", name, [beaten(bits(tau), f, level, level / 2 - 6) for f in fs])
    print("   ML-DSA-65, two lists, for a forgery outside the requests", [beaten(bits(49), f, 192, 90, 2) for f in fs])
    print("   log2 of the cost by Corollary 28 (b) at G = 2^41 and at G = 1; bits of (K'/p)^2 and of K'/p at G = 1")
    for name, tau, level in SETS:
        one = log2(2.23) + bits(tau) / 2
        print("  ", name, up(log2(1.575) + (bits(tau) + 41) / 2), up(one), down(2 * (level - one)), down(level - one))
    b = bits(49)
    shares = (("one signer of 17", 1 / 17), ("25 validators", 7 / 16), ("100 validators", 32 / 66))
    for form, base in (("any lister, by Corollary 5", 384 - b - 4), ("a factor with G >= 2^10", 384 - b - 2 * log2(1.575) + log2(1 - 2 ** -11)),
                       ("G = 1", 384 - b - 2 * log2(2.23))):
        print(f"   ML-DSA-65, {form}:", down(base), {who: down(base + 2 * log2(share)) for who, share in shares})
    print("   bits of a factor with 25 to 31 signs:", [round(bits(k), 1) for k in range(25, 32)])
    print("   log2 of the cost at f = 0 for 29, 30 and 31 signs, and for 18 monomials:", [up(free_cost(b, g, 0, 90)) for g in (bits(29), bits(30), bits(31), 162)])
    print("   31 signs, log2 of the cost for f = 20, 40, 61:", [up(free_cost(b, bits(31), f, 90)) for f in (20, 40, 61)])
    print("   log2 of the challenges that the list holds at 157.3 bits:", round((log2(1.256) + b + 157.3) / 2, 1))
    for k in (29, 30):
        spread, beta = sqrt(k * 20 / 3), 4 * (49 + k)
        print(f"   {k} signs on a nonce as narrow as the key: deviation {spread:.1f}, at most {4 * k}, {spread * sqrt(2):.1f} at two signers and",
              f"{spread * sqrt(17):.1f} at 17, a shift {sqrt((49 + k) / 49):.2f} times as wide,",
              f"{1 / ((1 - beta / 2 ** 19) ** 1280 * (1 - beta / 261888) ** 1536):.1f} attempts at beta = {beta}")
    enough = lambda g: log2(1.006 * 2.0 ** (192 - g) + 400 * log(2.0 ** 1000)) - b
    ok(f"Proposition 29: the chance over q is 2^{enough(158.7):.2f} at 158.7 bits; the control at 158.6 misses 2^-192", enough(158.7) < -192 < enough(158.6))
    most = (192 * log(2) + 2.0 ** (36 + 192 - b)) / (36 * log(2))
    capped = lambda g: log2(1.001 * 5.6 * 2.0 ** -g + 2.0 ** -207)
    ok(f"for any F: the mean of the largest count is under {most:.3f}, and the chance over q is 2^{capped(194.5):.2f} at 194.5 bits; the control at 194.4 misses 2^-192",
       most < 5.6 and enough(194.5) < -207 and capped(194.5) < -192 < capped(194.4))
    print("   Bits that K^2 K0 d0 G / p^2 must exceed by Corollary 32: classical, depth up to d0 sqrt(G/K), an eighth of it; table cells")
    for name, tau, level in SETS:
        b = bits(tau)
        need = [down(2 * level - b - 2 * log2(c)) for c in (3.16, 6.6, 6.32)]
        print("  ", name, need, "| 2^-20 B allows", down(b - 20), "| depth up to 2^", down(need[1] / 2), "| Q up to 2^", down(need[1] / 2 - log2(6000)),
              "| table 2^", round(log2(1.35) + (b - need[0]) / 2, 1))


def gates():
    """The counts in gates at ML-DSA-65, on the circuits of rounds-quantum-price.py."""
    b, gate, depth, plain = bits(49), 2013074, 1049, 153600  # one permutation of SHAKE there and back, and in classical gates
    best = sqrt(1.256) / -expm1(-1.256)
    one, two = (192 + log2(g * d / 4) for g, d in ((503552, 1879), (1008038, 1890)))  # a step on one or on two blocks of AES-192
    quantum = lambda n1, half, level: round(2 * (level - log2(best * n1 * 10 * gate * depth / half ** 2)) - b, 1)
    reach = lambda n1, half, level: down(log2(n1 * depth / half / 2) + quantum(n1, half, level) / 2)
    classical = lambda price: round(2 * (207 - log2(best * price * plain)) - b, 1)
    print(f"   Key search on AES-192 in gates times the limit M on depth: 2^{one:.1f} on one block, 2^{two:.1f} on two")
    print("    log2 of the false keys that one block leaves in the part of a run, at M = 2^70 and 2^76:", [round(2 * (m - log2(1879) + 1) - 128, 1) for m in (70, 76)])
    print("   Bits of G in gates at ML-DSA-65 with free reads, and log2 of the largest M of the form")
    for text, n1, half, level in (("ten permutations a call, one block", 10, 1, one), ("the same, two blocks", 10, 1, two), ("a class test of two permutations", 2, 1, one),
                                  ("SHAKE at half the gates and half the depth", 10, 2, one), ("the level 2^221", 10, 1, 221), ("all three", 2, 2, 221)):
        print(f"    {text}:", quantum(n1, half, level), reach(n1, half, level))
    print("    classical, two lists:", classical(20), "| with the class test:", classical(2 * sqrt(20)), "| one list:", classical(10),
          "| one list beside tested requests:", classical(8))
    ok("these meet rounds-quantum-price.out: levels 179.8, 155.8 and 124.8 at 2^40, 2^64 and 2^96, and bits 137.8 and 144.3",
       [round(v, 1) for v in (one - 40, one - 64, two - 96)] == [179.8, 155.8, 124.8] and quantum(10, 1, one) == 137.8 and classical(20) == 144.3)


def constants():
    print("2. Constants")
    x = 1.256
    hit = -expm1(-x)
    ok("Corollary 28 at x = 1.256: 1.58, 1.79, 1.41; 1.575 and 2.23",
       1.001 * sqrt(x) / (0.996 * hit) < 1.58 and 1.011 * x / (0.996 * hit) < 1.79 and 1 / (0.996 * hit) < 1.41
       and sqrt(x) + 0.001 / sqrt(2) + 1e-6 < 1.122 and 0.9979 * hit > 0.7137 and 1.122 / 0.7137 < 1.575 and 1.575 * sqrt(2) < 2.23)
    ok("its chance is over 0.9979, and the exponent of delta is over 14,000",
       max(1.002 * sqrt(z) / -expm1(-z) for z in XS) < 64 and 0.999 / 1.001 * (1 - 2 ** -19) * (1 - 1.5 * 2 ** -14) > 0.9979
       and (1.01 / 1.0011 - 1) ** 2 / 3 * 1.0011 * 2 ** 29 > 14000)
    worst = 0.0
    for _, tau, _ in SETS:
        b = 2.0 ** bits(tau)
        for g in (41, 41.9, 60, 100, 150, 190, 250):
            for f in (0, 1, 10, 37, 100, 200):
                r = min(2.0 ** f, floor(2.0 ** (g - 40)))
                if 2.0 ** g / r <= b / 2 ** 41:
                    a = -expm1(r * log1p(-2.0 ** -g))
                    for z in XS[::100]:
                        m, n = ceil(sqrt(z * b / (a - a * a / 2))) + 1, ceil(1.01 * z / a) + 1
                        cost = (m + n * r) / one_list(1, 0.999 / b, 1.001 / b, a, m, exp(-700))
                        worst = max(worst, cost * 0.996 * -expm1(-z) / (1.001 * sqrt(z * b / r * 2.0 ** g) + 1.011 * z * 2.0 ** g))
    ok(f"Theorem 27 at corners of Corollary 28 (a) reaches at most {worst:.4f} of the bound there", worst < 1)
    worst = 0.0
    for _, tau, _ in SETS:
        b = 2.0 ** bits(tau)
        for g in (1, 2, 3, 10, 2 ** 10, 2 ** 41):
            m = ceil(sqrt(x * b * g / (1 - 1 / (2 * g)))) + 1
            cost = (sqrt(b) / 1000 + m + 40 * g + 1) / one_list(1, 0.999 / b, 1.001 / b, 1 / g, m, exp(-40))
            worst = max(worst, cost / (1.575 * sqrt(b * g / (1 - 1 / (2 * g)))))
    ok(f"and at most {worst:.4f} of the bound in (b)", worst < 1)
    chance = 0.999 / 1.001 * 1090 / 1091 * (1 - 2 ** -11 / 3 - 1 / 3000) * (1 - 1 / 4000) * (1 - 0.027 / sqrt(1000))
    ok(f"Corollary 32: the chance {chance:.5f} less 2^-14 / 0.715 and the tail is over 0.995, and 0.995 (1 - e^-x) over 0.7116",
       chance - 2 ** -14 / 0.715 - 3 * exp(-14) > 0.995 and 0.995 * hit > 0.7116)
    quot = [2.002 * sqrt(x / k) / (h * 0.7116) for k, h in ((0.999, 1), (0.916, 0.4995), (0.998, 0.4995))]
    ok(f"its quotients {[round(v, 3) for v in quot]} are under 3.16, 6.6, 6.32", all(v < w for v, w in zip(quot, (3.16, 6.6, 6.32))))
    ok("chi: 0.999, 0.916, 0.998", (1 - 1 / 4000) * (1 - 1 / 3000) > 0.999 and (1 - 1e-7) * (1 - 1 / 12 - 1 / 3000) > 0.916
       and (1 - 1e-7) * (1 - 1 / 768 - 1 / 3000) > 0.998)
    gap = lambda gamma: min(sin(j * t) ** 2 - (j * sin(t)) ** 2 * (1 - gamma * (j * sin(t)) ** 2)
                            for j in (3, 5, 7, 9, 21, 101, 1001) for t in (i * pi / 2 / 40000 for i in range(0, 40001, 4)))
    ok("Lemma 30: sin^2(J t) >= J^2 v^2 (1 - J^2 v^2 / 3) on a grid; the control with 1/4 for 1/3 misses", gap(1 / 3) > -1e-12 and gap(1 / 4) < -1e-3)
    ok("its second case: asin(v) / v < 1.067, 1.067 sqrt 3 < 1.85, sin^2(1.85) > 0.92",
       asin(3 ** -0.5) * sqrt(3) < 1.067 and 1.067 * sqrt(3) < 1.85 and sin(1.85) ** 2 > 0.92)


def play_free(rng, b, g, m, r, n, split=False):
    """One run of the forger of section 1. A session lands if its challenge is even. Returns the win and the calls.
    With split, the first half of the list serves as requests alone and the second half as targets alone."""
    c = rng.integers(b, size=m)
    if split:
        paired = np.flatnonzero(np.isin(c[:m // 2], c[m // 2:]))
    else:
        _, place, count = np.unique(c, return_inverse=True, return_counts=True)
        paired = np.flatnonzero(count[place] > 1)
    calls = m
    for i in paired[:n]:
        zeros = np.flatnonzero(rng.integers(g, size=r) == 0)
        if len(zeros):
            return c[i] % 2 == 0, calls + zeros[0] + 1
        calls += r
    return False, calls


def grover(rng, j, chance, runs):
    """For each run with j evaluations on a domain of its own, whether it gives a marked index."""
    size = 1000 * j * j
    return rng.random(runs) < np.sin(j * np.arcsin(np.sqrt(rng.binomial(size, chance, runs) / size))) ** 2


def play_class(rng, b, g, k, bias, j1, j2, n0, n1, n2):
    """One run of the forger of section 2 on lists of k points, each kept by a coin of the given bias. A session ends on its
    list if the first challenge is even, at a place that reads all challenges."""
    eta = 1 - (1 - bias / g) ** k
    found = min(int(grover(rng, j1, eta, n1).sum()), n0)
    kept = np.zeros((0, k), dtype=bool)
    while len(kept) < found:
        more = (rng.integers(g, size=(ceil(2 * found / eta), k)) == 0) & (rng.random((ceil(2 * found / eta), k)) < bias)
        kept = np.vstack([kept, more[more.any(axis=1)]])
    c, first = rng.integers(b, size=(found, k)), kept[:found].argmax(axis=1)
    cells, request = np.unique(c[np.arange(found), first], return_index=True)
    if not (found and grover(rng, j2, len(cells) / b, n2).any()):
        return False
    i = rng.choice(request)
    return bool(c[i, 0] % 2 == 0 and c[i].sum() // 2 % k == first[i])


def plays():
    print("3. Plays at small sizes, p = 1/2, 8,000 runs a row (standard error 0.006)")
    rng = np.random.default_rng(1)
    runs, slack = 8000, 0.017
    b = 2 ** 20
    for g, r, m, n in ((64, 1, 9200, 131), (64, 4, 4700, 51), (64, 32, 2050, 17), (1, 1, 1630, 2)):
        a = 1 - (1 - 1 / g) ** r
        bound = one_list(0.5, 1 / b, 1 / b, a, m, min((1 - a) ** (n - 1), repeats(n, m, 1 / b)))
        got = [play_free(rng, b, g, m, r, n) for _ in range(runs)]
        rate, most = sum(w for w, _ in got) / runs, max(c for _, c in got)
        ok(f"one list, G = {g}, a field of {r}, {m} messages: won {rate:.3f}, bound {bound:.3f}, calls at most {most} of {m + n * r}",
           rate > bound - slack and most <= m + n * r)
    rate = sum(play_free(rng, b, 64, 2050, 1, 17)[0] for _ in range(runs)) / runs
    ok(f"control: the sizes of the third row with one value in the field: won {rate:.3f}", rate < 0.05)
    rate = sum(play_free(rng, b, 64, 9200, 1, 131, True)[0] for _ in range(runs)) / runs
    ok(f"control: the first row, split into requests and targets: won {rate:.3f}", rate < 0.16)
    b = 2 ** 16
    for g, k, bias, j1, j2, n1, n2 in ((100, 1, 1, 1, 1, 2600, 3100), (100, 1, 1, 3, 3, 300, 350), (100, 1, 1, 5, 9, 110, 38),
                                       (2, 1, 0.02, 3, 3, 300, 350), (8, 3, 0.08, 1, 3, 900, 350)):
        wide = g / bias
        eta = 1 - (1 - 1 / wide) ** k
        low, high = j1 * j1 * eta * (1 - (j1 * j1 / 3 if j1 > 1 else 0) * k / wide - 1 / 3000), j1 * j1 * k / wide
        kl, kh = n1 * low, n1 * high
        al, ah = j2 * j2 * (1 + kl) / b, j2 * j2 * (1 + kh) / b
        n0 = ceil(1.8 * kh)
        xi = (1 - (1 - al) ** n2) * (1 - ah / 3 - 1 / 3000) - n2 * ah * tail(n0, n1, high)
        bound = kl / (1 + kl) * xi * (0.5 - k * k / (2 * wide)) / k - n2 * j2 * j2 * kh * kh * k / (2 * wide * eta * b * b)
        rate = sum(play_class(rng, b, g, k, bias, j1, j2, n0, n1, n2) for _ in range(runs)) / runs
        ok(f"one class, G = {g}, G' = {wide:.0f}, K = {k}, J1 = {j1}, J2 = {j2}: won {rate:.3f}, bound {bound:.3f}", rate > bound - slack / sqrt(k))
    rate = sum(play_class(rng, b, 100, 1, 1, 3, 3, 49, 60, 70) for _ in range(runs)) / runs
    ok(f"control: a fifth of the runs of the second row in each step: won {rate:.3f}", rate < 0.05)


if __name__ == "__main__":
    figures()
    gates()
    constants()
    plays()
