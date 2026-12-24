"""Figures of proofs/lower-bounds/coset-samples.md and ideas/walls/coset-bound.md.

Run: python3 coset-samples.py   prints each figure and checks it against a stored value

A parameter is sqrt(2 pi) times a deviation, as in Zhu's thesis. Sampled figures use uniform ternary factors of
weight 31 and uniform challenges of weight 49, in a continuous model of the Gaussians.
"""
import itertools
import math
import sys

import numpy as np

N, Q, G1, BETA, TAU, M, U = 256, 8380417, 2 ** 19, 196, 49, 11, 31
# Sigma_g and Sigma_1 of the game, on the parts facing s1 and s2 (sigma_r of specs/moulin-signing.md; a choice that row 1 of variants/two_nonces_widths.out tests)
FRESH, SECOND = (10058.0, 1196.0), (12000.0, 826.0)
FIRST = 17278.0             # the first nonce on the part facing s2 (the same output)
HALF_WIN = 1448962 // 2     # half of the game's bound on the part facing s2
KEY = math.sqrt(20 / 3)     # the deviation of a coefficient that is uniform on [-4, 4]
ROOM = (G1 - BETA) / 5      # the cap on the deviation of a response
HINTS = 20000               # about the deviation of a response on the part facing s2 (18,300 to 21,500 in the same output)
S2P = math.sqrt(2 * math.pi)
rng = np.random.default_rng(1)
TWIST = np.exp(1j * np.pi * np.arange(N) / N)
wrong = []


def show(name, got, text):
    print(f"{name}: {got}")
    if got != text:
        wrong.append(name)


def digits(x, k=2, way=round):
    step = 10 ** (math.floor(math.log10(x)) + 1 - k)
    return f"{way(x / step) * step:.0f}"


def at_roots(p):
    return np.fft.fft(np.asarray(p, dtype=float) * TWIST)


def times(a, b):
    f = np.convolve(a, b)
    r = f[:N].copy()
    r[:len(f) - N] -= f[N:]
    return r


def ternary(w):
    v = np.zeros(N, dtype=np.int64)
    v[rng.choice(N, w, replace=False)] = rng.choice([-1, 1], w)
    return v


def norm(v):
    return math.sqrt(float(np.sum(np.asarray(v, dtype=float) ** 2)))


def root_of_norm(values):
    return math.exp(np.mean(np.log(np.abs(values))))


PLACES = np.arange(N)


def order(p):
    """The power of 1 - X that divides p: the least k at which the sum of p_i binom(i, k) is odd."""
    return next(k for k in range(N) if p[(PLACES & k) == k].sum() % 2)


def log2_factorial(x):
    return math.lgamma(x + 1) / math.log(2)


print("Controls")
a, b = ternary(U), rng.integers(-3, 4, N)
show("the values at the roots multiply", str(np.allclose(at_roots(times(a, b)), at_roots(a) * at_roots(b))), "True")
show("mean of |d|^2 over the roots", f"{np.mean(np.abs(at_roots(a)) ** 2):.6f}", "31.000000")

print("Section 3")
answer = [math.hypot(FRESH[i], SECOND[i] * math.sqrt(U)) for i in (0, 1)]
show("deviations of one answer inside the two bounds", f"{(G1 - BETA) / answer[0]:.1f}, {HALF_WIN / answer[1]:.0f}", "7.8, 152")
show("three answers at four deviations, over the bound of a win", f"{4 * answer[0] * math.sqrt(6 * U) / (2 * (G1 - BETA)):.1f}", "3.5")


def factors(w):
    return log2_factorial(N) - log2_factorial(w) - log2_factorial(N - w) + w


def quadruples(n, w):
    """log2 of the number of ordered (d1, d2, d3, d4) of weight w with d1 - d2 + d3 - d4 = 0. A place holds no nonzero
    entry, two (six pairs of positions, two signs each), or four (six patterns)."""
    terms = [log2_factorial(n) - 2 * (log2_factorial(x) + log2_factorial(y) + log2_factorial(w - m - x - y))
             - log2_factorial(m) - log2_factorial(n - 2 * w + m) + 2 * (w - m) + m * math.log2(6)
             for m in range(w + 1) for x in range(w - m + 1) for y in range(w - m - x + 1) if n - 2 * w + m >= 0]
    return max(terms) + math.log2(sum(2 ** (t - max(terms)) for t in terms))


small = [v for v in itertools.product((-1, 0, 1), repeat=6) if sum(map(abs, v)) == 2]
sums = {}
for x, y in itertools.product(small, repeat=2):
    s = tuple(i + j for i, j in zip(x, y))
    sums[s] = sums.get(s, 0) + 1
show("control: sets of four at degree 6 and weight 2, by formula and by listing",
     f"{2 ** quadruples(6, 2):.0f}, {sum(k * k for k in sums.values())}", "30780, 30780")

show("bits of a factor at weights 31 and 60", f"{factors(31):.0f}, {factors(60):.0f}", "164, 257")
show("log2 of a list that holds one such set of four, each set counted in 8 orders",
     f"{(4 * factors(U) - quadruples(N, U) + 3) / 4:.0f}", "61")

print("Section 4")
show("size of (c1 - c2) s at a root, and least deviation of a fresh difference",
     f"{math.sqrt(N * 2 * TAU) * KEY:.0f}, {math.sqrt(2 * N) * FRESH[0]:.1e}", "409, 2.3e+05")


def pair_test():
    d1, d2 = ternary(U), ternary(U)
    both, gap = np.abs(at_roots(d1)) ** 2 + np.abs(at_roots(d2)) ** 2, np.abs(at_roots(d1 - d2)) ** 2
    ratio = [(2 * FRESH[i] ** 2 + SECOND[i] ** 2 * both) / (SECOND[i] ** 2 * gap) for i in (0, 1)]
    return sum(k * np.sum(0.5 * np.log2((1 + r) / (2 * np.sqrt(r)))) for k, r in zip((5, 6), ratio))


exponents = [pair_test() for _ in range(2000)]
show("bits of the Bhattacharyya bound on the error of the pair test, least and median of 2,000",
     f"{digits(min(exponents))}, {digits(np.median(exponents))}", "100, 230")
rng, kept = np.random.default_rng(2), rng
exponents = np.array([pair_test() for _ in range(100000)])
rng = kept
show("the same on 100,000 further pairs: median, the points that 1% and 0.1% lie under, least; range of the least of each 2,000",
     f"{np.median(exponents):.0f}, {np.quantile(exponents, 0.01):.0f}, {np.quantile(exponents, 0.001):.0f}, {exponents.min():.0f}; "
     f"{exponents.reshape(-1, 2000).min(1).min():.0f} to {exponents.reshape(-1, 2000).min(1).max():.0f}", "230, 139, 116, 77; 77 to 124")
show("norm of a stock key, and twice it", f"{math.sqrt(M * N) * KEY:.0f}, {2 * math.sqrt(M * N) * KEY:.0f}", "137, 274")

print("Section 5, the budget")


def budget(eps):
    return 1 / (math.sqrt(M * N) * math.sqrt(math.log(2 + 2 / eps) / math.pi))


B, BEST, WIDE = budget(0.5), budget(1.0), 2 * math.sqrt(M * N)
show("sqrt(mn) and the budget", f"{math.sqrt(M * N):.1f}, {B:.3f}", "53.1, 0.025")
show("stock key: parameter, term, times the budget, times the best budget",
     f"{KEY * S2P:.2f}, {1 / (KEY * S2P):.3f}, {1 / (KEY * S2P * B):.1f}, {1 / (KEY * S2P * BEST):.1f}", "6.47, 0.155, 6.2, 5.4")
show("least deviation of the key", f"{1 / (B * S2P):.0f}", "16")
show("parameter of the rule, and deviation of twice that key", f"{WIDE:.0f}, {2 * WIDE / S2P:.0f}", "106, 85")

print("Section 5, two nonces")
rows, exact = [], True
for _ in range(2000):
    d1, d2, c1, c2 = ternary(U), ternary(U), ternary(TAU), ternary(TAU)
    key, first, second = d1 - d2, times(c1, d2) - times(c2, d1), c2 - c1
    exact &= not np.any(first + times(d1, second) + times(c1, key)) and not np.any(first + times(d2, second) + times(c2, key))
    rows.append((norm(key), norm(second), norm(first), root_of_norm(at_roots(key))))
rows = np.array(rows)
mid = np.median(rows, axis=0)
show("the vector u is orthogonal to both queries over the integers, 2,000 draws", str(exact), "True")
show("control: with c1 in the second equation the sum is not zero", str(bool(np.any(first + times(d2, second) + times(c1, key)))), "True")
show("root of the norm of d1 - d2, over 106, over the budget", f"{mid[3]:.1f}, {mid[3] / WIDE:.3f}, {mid[3] / B:.0f}", "5.9, 0.056, 237")
show("norms of the entries at the key and the nonces", f"{mid[0]:.1f}, {mid[1]:.1f}, {mid[2]:.0f}", "7.9, 9.9, 55")
least = rows[:, 0] / np.sqrt(B ** 2 - (rows[:, 2] / (FIRST * S2P)) ** 2 - (rows[:, 1] / (SECOND[1] * S2P)) ** 2)
show("this u fits, with nonces of deviations 17278 and 826: median parameter of the key, its deviation, all under, deviation of c s",
     f"{digits(np.median(least))}, {np.median(least) / S2P:.0f}, {digits(least.max(), way=math.ceil)}, "
     f"{digits(math.sqrt(TAU) * np.median(least) / S2P)}", "320, 128, 360, 900")
show("times the parameter of a stock key", f"{np.median(least) / (KEY * S2P):.0f}", "50")
# The entry at the key lies in the ideal of each d1 - d2, less the powers of 1 - X that c2 - c1 supplies.
for j, text in enumerate(("236, 650; 0.0, 0.1", "1390, 3800; 0.3, 1.3", "8100, 22000; 2.3, 12.1", "48000, 130000; 20.1, 105.2"), 1):
    rows = []
    for _ in range(2000):
        draws = [[ternary(w) for w in (U, U, TAU, TAU)] for _ in range(j)]
        orders = [(order(d1 - d2), order(c2 - c1)) for d1, d2, c1, c2 in draws]
        spare = sum(x for x, _ in orders) - max(max(x - y, 0) for x, y in orders)
        draws = [[at_roots(p) for p in draw] for draw in draws]
        key = np.prod([d1 - d2 for d1, d2, _, _ in draws], axis=0)
        size = [math.sqrt(sum(np.mean(np.abs(key / (d1 - d2) * f(d1, d2, c1, c2)) ** 2) for d1, d2, c1, c2 in draws))
                for f in (lambda d1, d2, c1, c2: c1 * d2 - c2 * d1, lambda d1, d2, c1, c2: c2 - c1)]
        rows.append((math.sqrt(np.mean(np.abs(key) ** 2)), *size, root_of_norm(key) / 2 ** (spare / N)))
    r = np.median(np.array(rows), axis=0)
    # With the product as the entry: the least sum of A_i^2 / x_i^2 under a sum of x_i^2 equal to v^2 is (sum of A_i)^2 / v^2.
    spent = [(r[1] + r[2] * math.sqrt(U) + r[0] * math.sqrt(TAU)) / (room * S2P * B) for room in (ROOM, HINTS)]
    show(f"j = {j}: least parameter of the key and deviation of c s, rounded down; times the budget under caps of {ROOM:.0f} and {HINTS}",
         f"{digits(r[3] / B, 3 if j < 3 else 2, math.floor)}, {digits(math.sqrt(TAU) * r[3] / (B * S2P), way=math.floor)}; "
         f"{spent[0]:.1f}, {spent[1]:.1f}", text)

print("Section 5, signed monomials")
longest, whole = 0.0, True
for k in range(1, N):
    for sign in (1, -1):
        p = np.zeros(N)
        p[0], p[k] = sign, 1
        quotient = np.real(np.fft.ifft(2 / at_roots(p)) / TWIST)
        whole &= np.allclose(quotient, np.rint(quotient), atol=1e-6)
        longest = max(longest, norm(quotient))
show("2 / (X^k + 1) and 2 / (X^k - 1) are integral, longest norm", f"{whole}, {longest:.0f}", "True, 16")

print("Section 6")
# The rule as the thesis quotes it in section 13.1.2: sigma_sk = q^(k/m) 2^(2 kappa/(n m)) and
# sigma_r = n beta_c B_ss sigma_sk sqrt(32 pi q_s m n), where B_ss >= 1 is the factor of the secret sharing.
width = Q ** (6 / M) * 2 ** (2 * 128 / (M * N))
show("key coefficients and log2 of the nonce width, at kappa = 128, q_s = 1 and B_ss = 1",
     f"{round(width, -2):.0f}, {math.log2(N * TAU * width * math.sqrt(32 * math.pi * M * N)):.0f}", "6400, 35")
print("all figures agree" if not wrong else f"WRONG: {wrong}")
sys.exit(1 if wrong else 0)
