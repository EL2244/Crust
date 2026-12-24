"""The provable dual attack of Pouly and Shen (ePrint 2023/1508) on the note's Module-LWE sets.

Run: python3 provable_dual.py

Costs are log2 of gates, with polynomial factors left out as in the paper. Equation numbers are the paper's. Its
sigma_e is a Gaussian parameter, sqrt(2 pi) times the deviation. The control is against the rows for this attack at
that width in Wang, Wang, Zheng and Zhao (ePrint 2026/1326, Table 1).
"""
from functools import lru_cache
from math import e, exp, inf, log, log2, pi, sqrt

import numpy as np

from _lattice import MODELS, SETS, lwe

RATIOS = np.arange(0.5, 8.01, 0.05)  # values of |b_1| / (q s)
LN2 = log(2)


def add(*bits):
    top = max(bits)
    return top + log2(sum(2.0 ** (x - top) for x in bits))


def sieve_dimension(beta):
    """Block size less the dimensions for free (Ducas, ePrint 2017/999, section 3.4)."""
    return beta - beta * log(4 / 3) / log(beta / (2 * pi * e))


def bkz(m, beta, model):
    """Progressive BKZ on a progressive sieve, in the gate counts that section 4.4 takes from the lattice estimator."""
    return model.a * sieve_dimension(beta) + model.b + 2 * model.LOOP + log2(m - beta)


def log_h(beta):
    """(37), the root Hermite factor."""
    return log(beta / (2 * pi * e) * (pi * beta) ** (1 / beta)) / (2 * (beta - 1))


def chain_exact(beta, ratio, m=4096):
    """(25) under the GSA: log2 of the product of rho_x(Z) over x = |b_i*| / (q s), by Poisson's sum for x > 1."""
    x = np.outer(np.atleast_1d(ratio), np.exp(-2 * log_h(beta) * np.arange(m)))
    y = np.maximum(x, 1 / x)
    tail = sum(np.exp(-pi * k * k * np.minimum(y, 30) ** 2) for k in (1, 2, 3))
    return (np.log(np.maximum(x, 1)) + np.log1p(2 * tail)).sum(axis=1) / LN2


@lru_cache(maxsize=None)
def chains(beta):
    return chain_exact(beta, RATIOS, 1600)


def parts(n, q, sigma, m, guess, beta, rule):
    """(s, log2 N, log2 1/Delta), with N = m / delta^2 for (19), which meets the printed rows. Rule 'free': (25), at
    each s of the grid that (20) allows. A number: (25) at this s."""
    b1 = exp(m * log_h(beta) + (n - guess) * log(q) / m)
    room = q ** (1 - n / m) - 2 * sqrt(e) * sigma
    if room <= 0 or b1 >= q:
        return None
    if rule == "free":
        s = b1 / (q * RATIOS)
        chain = np.where(s >= sqrt(e) / room, chains(beta), inf)
    else:
        s, chain = np.array([rule]), chain_exact(beta, b1 / (q * rule), m)
    return s, log2(m) + 2 * log2(100) + m * s * s * sigma * sigma / LN2, chain  # delta by (18)


def cost(n, q, sigma, m, guess, beta, rule, form):
    """Classical: (24). Quantum (section 5.2, which prints no figures): the cheaper of the sampler inside the oracle,
    at 1/Delta steps a call, and of samples in a QRACM."""
    got = parts(n, q, sigma, m, guess, beta, rule) if 50 < beta < m else None
    if got is None:
        return (inf,)
    s, samples, chain = got
    table = guess * log2(q)
    if form == "classical":
        rest = np.logaddexp2(samples + chain, table)
    else:
        rest = np.minimum(samples / 2 + table / 2 + chain, np.logaddexp2(samples + chain, samples / 2 + table / 2 + np.log2(samples)))
    i = int(np.argmin(rest))
    total = add(bkz(m, beta, MODELS["G" if form == "quantum sieve" else "CC"]), rest[i]) if rest[i] < 5000 else inf
    return total, m, guess, beta, s[i], samples[i], chain[i]


def best_beta(*head, tail):
    lo, hi = 300, min(head[3] - 1, 1700)
    f = lambda b: cost(*head, b, *tail)
    while hi - lo > 2:  # the cost falls steeply, then rises with the cost of BKZ
        a, b = lo + (hi - lo) // 3, hi - (hi - lo) // 3
        lo, hi = (lo, b) if f(a)[0] < f(b)[0] else (a, hi)
    return min(f(b) for b in range(lo, hi + 1))


def search(n, q, sigma, low, top, form):
    """All m in [low, top(guess)], beta and n_guess >= 1, on a grid and then around its best point."""
    at = lambda ms, gs: min((best_beta(n, q, sigma, m, g, tail=("free", form)) for g in gs for m in ms(g)), default=(inf,))
    r = at(lambda g: list(range(low, top(g), 128)) + [top(g)], range(1, int(800 / log2(q))))
    for width in (64, 8):
        if r[0] < inf:
            near = lambda g: sorted({min(top(g), max(low, r[1] + k * width // 4)) for k in range(-4, 5)})
            r = at(near, range(max(1, r[2] - 1), r[2] + 2))
    return r


def basic(n, q, sigma):
    """Theorem 5 and Remark 1, one BKZ run and m fresh samples for each vector, n_guess = 1: (cost, m, beta, log2 N)."""
    def at(m, beta):
        samples = log2(8 * log(q)) + 2 * pi * (sigma * exp(m * log_h(beta) + (n - 1) * log(q) / m) / q) ** 2 / LN2
        return add(samples + bkz(m, beta, MODELS["CC"]), log2(q)), m, beta, samples
    return min(at(m, beta) for beta in range(700, 1200) for m in range(3 * n // 2, 5 * n // 2, 16))


def show(label, r, base):
    if r[0] == inf:
        return print("  %-40s no parameters" % label)
    held = "table %.0f" % (r[2] * log2(base)) if base else "QRACM %.0f" % r[5] if r[5] + r[6] <= r[0] else "sampler in the oracle"
    print("  %-40s %5.1f | m %d, n_guess %d, beta %d, s %.3f | N %.0f, 1/Delta %.0f | sieve %.0f, %s" % (
        label, *r, log2(4 / 3) / 2 * sieve_dimension(r[3]), held))


if __name__ == "__main__":
    print("the rows for Pouly and Shen in 2026/1326, Table 1, at their printed parameters: printed cost; computed cost")
    worst, q = 0, 3329
    for n, eta, printed, m, guess, beta, s in ((512, 3, 238, 1023, 19, 746, 0.09), (768, 2, 347, 1519, 29, 1129, 0.11), (1024, 2, 478, 2025, 39, 1602, 0.11)):
        r = cost(n, q, sqrt(pi * eta), m, guess, beta, s, "classical")
        worst = max(worst, abs(r[0] - printed))
        print("  n %4d | %d | %.1f" % (n, printed, r[0]))
    print("largest gap %.1f bits" % worst)
    assert worst < 0.5
    print("\ncost | parameters | log2 of N and 1/Delta | log2 of the entries held: the sieve's list, the table of scores")
    for n, given, q, eta in dict.fromkeys(map(lwe, SETS)):
        name, sigma = ", ".join(x for x in SETS if lwe(x) == (n, given, q, eta)), sqrt(pi * eta)
        print("%s: n %d, log2 q %.1f, %d samples (%.2f n)" % (name, n, log2(q), given, given / n))
        least = sqrt(e) / (q ** (1 - n / given) - 2 * sqrt(e) * sigma)
        if least > 1:
            print("  on the given samples alone (20) asks for s >= %.1f, so log2 N >= %.0f" % (least, given * least * least * sigma * sigma / LN2))
        joined = lambda g: min(5 * n // 2, given + n - g)  # the short secret as further samples: section 7 names this step and leaves its proof open
        show("classical, on the given samples alone", search(n, q, sigma, n + 16, lambda g: given, "classical"), q)
        show("classical, with the secret as samples", search(n, q, sigma, 3 * n // 2, joined, "classical"), q)
        show("quantum search, classical BKZ", search(n, q, sigma, 3 * n // 2, joined, "quantum"), None)
        show("quantum search, quantum sieve", search(n, q, sigma, 3 * n // 2, joined, "quantum sieve"), None)
        print("  %-40s %5.1f | m %d, beta %d | N %.1f" % ("basic attack, were samples unbounded", *basic(n, q, sigma)))
