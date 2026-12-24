"""The dual attack with a code in place of modulus switching, by Carrier, Meyer-Hilfiger, Shen and Tillich (ePrint 2022/1750),
on the four sets.

Run: python3 dual_coded.py
Two inputs of the paper's Theorem 4.1 are measured at q = 3329 and have no value at moduli of 31 and 48 bits: the
operations of a Fourier transform over Z_q, and the distance that the decoder of the polar code reaches. transform() and
DECODER fill them in. All other choices are those of the paper's tables, and the chance of success is about 0.3, as there.
"""
from functools import lru_cache
from itertools import product
from math import ceil, comb

import numpy as np
from scipy.special import gammaln, jv, log_ndtr, logsumexp, ndtri_exp

from _lattice import MODELS, SETS, add, log_delta, lwe

LN2, C_MUL, C_ADD = np.log(2), 1024, 160
TRANSFORM = np.log2(C_ADD * 240500 + C_MUL * 115928)  # one transform over Z_3329 (Proposition 2.11)
HIT, FALSE = 0.62, -4.5  # least chance of a winning bet (section 5); largest log2 of epsilon (Table C.2)
SAMPLER = 1  # sets T_sample as in Table C.2
DECODER = 1.04, 0.016  # mean distance over that of equation 3.15, and spread over the mean: the best row of Table C.1


def transform(q):
    """Proposition 2.11, carried to other primes by the q log q of a fast transform."""
    return TRANSFORM + np.log2(q * np.log2(q) / (3329 * np.log2(3329)))


def ideal(q, n_fft, k_fft):
    """The decoding distance of equation 3.15, at which the bound 2.9 on the mean square is met."""
    return np.sqrt(n_fft / (2 * np.pi * np.e)) * q ** (1 - k_fft / n_fft)


def hit(rounds, n_enu, n_fft, eta):
    """Equation 3.10: the chance that one of the bets on n_enu zeros wins."""
    n, p0 = n_enu + n_fft, comb(2 * eta, eta) / 4 ** eta
    t, ln_comb = np.arange(n_enu, n + 1), lambda a, b: gammaln(a + 1) - gammaln(b + 1) - gammaln(a - b + 1)
    wins = -np.expm1(rounds * np.log1p(-np.minimum(np.exp(ln_comb(t, n_enu) - ln_comb(n, n_enu)), 1 - 1e-15)))
    return np.sum(wins * np.exp(ln_comb(n, t) + t * np.log(p0) + (n - t) * np.log(1 - p0)))


@lru_cache(maxsize=None)
def least_rounds(n_enu, n_fft, eta):
    """log2 of the least R, to a hundredth of a bit, whose chance of a winning bet is HIT."""
    lo, hi = -1.0, 100.0
    while hi - lo > 0.01:
        lo, hi = (lo, (lo + hi) / 2) if hit(np.ceil(2 ** ((lo + hi) / 2)), n_enu, n_fft, eta) >= HIT else ((lo + hi) / 2, hi)
    return np.log2(np.ceil(2 ** hi)) if hi < 100 else np.inf


def ln_upsilon(n, x):
    """Equation 4.11 on its first arch; the series serves where the Bessel function would underflow."""
    z, term, series = -(x / 2) ** 2, np.ones_like(x), np.ones_like(x)
    for j in range(1, 60):
        term = term * np.maximum(z, -5 * (n + 1)) / (j * (n + j))
        series += term
    with np.errstate(all="ignore"):
        far = gammaln(n + 1) + np.log(jv(n, x)) - n * np.log(x / 2)
    return np.where(-z <= 5 * (n + 1), np.log(np.abs(series)), far)


@lru_cache(maxsize=None)
def arch(n):
    x = np.linspace(1e-3, n + 1.8557 * n ** (1 / 3) + 1.03 * n ** (-1 / 3) - 0.02, 1500)  # up to the first zero of J_n
    return x, ln_upsilon(n, x)


@lru_cache(maxsize=None)
def region(sieve, n_fft):
    """ln of the integral of a^(sieve-1) b^(n_fft-1) over Upsilon(a) Upsilon(b) >= e^u (equations 4.10, 4.23), on a grid of u."""
    (a, fa), (b, fb), u = arch(sieve / 2), arch(n_fft / 2 - 1), np.linspace(-90, -10, 321)
    need = u[:, None] - fb[::3]
    with np.errstate(all="ignore"):
        inner = np.where(need < 0, sieve * np.log(np.interp(-need, -fa, a)) - np.log(sieve), -np.inf)
    return u, logsumexp(inner + (n_fft - 1) * np.log(b[::3]), axis=1) + np.log(b[3] - b[0])


def lattice(q, eta, model, b, m, n_lat):
    """(reduction and sieve, sieve dimension, d_lat of Assumption 4.2, ln of the last factor of equation 4.19)."""
    d = m + n_lat
    run, s = model.run(b, d)
    d_lat = 2.0 ** (n_lat / d * np.log2(q) + np.log2(4 / 3) / 2 + (s - 1) * log_delta(s) + (d - s) * log_delta(b)) * (s + 1) / s
    c, term, series = eta * (np.pi * d_lat / q) ** 2, 1.0, 1.0
    for j in range(1, 40):  # the integral is e^-c 1F1(1; s/2 + 1; c)
        term = term * c / (s / 2 + j)
        series = series + term
    return run, s, d_lat, np.log(series) - c


def threshold(q, eta, last, mu, sigma):
    """ln(T / N), equation 4.19."""
    w = 1 + 2 * eta * (np.pi * sigma / q) ** 2
    return last - eta * (np.pi * mu / q) ** 2 / w - np.log(w) / 2


def wrong(q, b, s, m, n_lat, n_fft, k_fft, d_lat, mu, sigma, level):
    """log2 of P_wrong, equation 4.22, for the threshold T = N e^level."""
    sphere = lambda n: LN2 + n / 2 * np.log(np.pi) - gammaln(n / 2)
    scale = (sphere(s) + s * (m + n_lat - s) * log_delta(b) * LN2 - s * m / (m + n_lat) * np.log(q) + s * np.log(q / (2 * np.pi * d_lat))
             + sphere(n_fft) - k_fft * np.log(q))
    top = np.exp(level + (s / 4 * np.log(4 / 3) + LN2 / 2))  # T in deviations of the normal part
    z, y = np.linspace(-7, top, 700, endpoint=False), np.linspace(-9, 6, 61)
    count = scale + np.interp(level + np.log1p(-z / top), *region(int(s), n_fft))[:, None] + n_fft * np.log(q / (2 * np.pi * (mu + sigma * y)))
    weight = -(z[:, None] ** 2 + y ** 2) / 2 + np.log((z[1] - z[0]) * (y[1] - y[0]) / (2 * np.pi))
    return np.logaddexp(logsumexp(np.minimum(count, 0) + weight), log_ndtr(-top)) / LN2


def steps(q, s, n_fft, k_fft, one):
    """(N T_dec of Lemma 3.3 with a list of one, T_FFT of equation 2.20), for the cost 'one' of a transform over Z_q."""
    length = n_fft.bit_length()
    return s / 2 * np.log2(4 / 3) + np.log2(3 * length) + length + one, np.log2(k_fft) + (k_fft - 1) * np.log2(q) + one


def search(n, samples, q, eta, model, table=300):
    """The least cost by Theorem 4.1 under the constraints of section 5. The normal tail alone bounds P_wrong from below, so
    the candidates that pass on it are tried in rising order of cost, until one passes with all of equation 4.22.
    The table of the transform has at most 2^table cells."""
    runs, one, excess, spread = SAMPLER, transform(q), *DECODER
    found, bound = [], 300.0
    for step, slack in ((32, 0.0), (2, 0.3)):
        pairs = [x.ravel() for x in np.meshgrid(np.arange(700, 840), np.arange(3 * n // 4, min(samples, 9 * n // 8) + 1, step))]
        for out in range(8, 240):
            keep = runs + model.run(pairs[0], pairs[1] + n - out)[0] < bound + slack
            b, m = pairs[0][keep], pairs[1][keep]
            run, s, d_lat, last = lattice(q, eta, model, b, m, n - out)
            top = last + s / 4 * np.log(4 / 3) + LN2 / 2  # ln of T in deviations, before the noise of the code
            highest = top.max()
            for k_fft, n_enu in product(range(1, int(table / np.log2(q)) + 1), range(min(45, out - 7))):
                n_fft = out - n_enu
                rounds, mu = least_rounds(n_enu, n_fft, eta), excess * ideal(q, n_fft, k_fft)
                if n_fft <= k_fft or rounds + max(steps(q, 600, n_fft, k_fft, one)) > bound + slack:
                    continue
                noise = threshold(q, eta, 0.0, mu, spread * mu)
                need = np.log(-ndtri_exp((FALSE - rounds) * LN2 - k_fft * np.log(q))) - noise
                if need > highest:
                    continue
                i = np.flatnonzero(top >= need)
                c = add(runs + run[i], rounds + add(*steps(q, s[i], n_fft, k_fft, one)))
                bound = min(bound, c.min())
                near = c < bound + slack
                found += [(x, b[j], s[j], m[j], n_enu, n_fft, k_fft, rounds, d_lat[j], mu, last[j] + noise) for x, j in zip(c[near], i[near])]
    for c, b, s, m, n_enu, n_fft, k_fft, rounds, d_lat, mu, level in sorted(found):
        false = wrong(q, b, s, m, n - n_enu - n_fft, n_fft, k_fft, d_lat, mu, spread * mu, level) + rounds + k_fft * np.log2(q)
        if false <= FALSE:
            return c, b, s, m, n_enu, n_fft, k_fft, rounds, false


TABLES = [  # Tables C.1, C.2 and 5.1: model, eta; m, b, sieve, n_enu, n_fft, k_fft, n_lat, mu, sigma; d_lat, T, P_wrong, T_sample, N T_dec, T_FFT, chance, cost
    ("C0", 3, (488, 393, 393, 1, 38, 8, 473, 975.17, 42.11), (2882.14, 43.82, -103.25, 115.76, 118.95, 112.13, 0.91, 121.8)),
    ("C0", 2, (667, 588, 588, 6, 69, 12, 693, 1741.80, 48.28), (4401.02, 64.69, -220.73, 172.70, 160.64, 159.52, 0.69, 173.0)),
    ("C0", 2, (920, 815, 815, 9, 100, 17, 915, 2134.08, 45.25), (5190.00, 88.47, -295.30, 238.98, 207.75, 218.53, 0.62, 239.0)),
    ("CC", 3, (475, 384, 387, 5, 52, 9, 455, 1528.73, 47.38), (2706.86, 43.31, -119.57, 139.51, 117.71, 124.00, 0.66, 139.5)),
    ("CC", 2, (636, 581, 574, 6, 93, 14, 669, 2410.56, 46.47), (4015.56, 63.01, -177.79, 194.81, 157.74, 183.15, 0.73, 195.1)),
    ("CC", 2, (802, 811, 792, 10, 131, 19, 883, 2956.65, 50.05), (4683.71, 85.86, -244.03, 259.35, 204.17, 242.09, 0.63, 259.7)),
    ("CN", 3, (457, 384, 388, 4, 48, 9, 460, 1292.55, 39.26), (2830.06, 43.42, -120.51, 143.30, 117.91, 124.00, 0.71, 134.5)),
    ("CN", 2, (682, 583, 577, 8, 86, 13, 674, 2309.88, 57.72), (4083.09, 63.50, -225.52, 189.78, 158.36, 171.34, 0.63, 189.8)),
    ("CN", 2, (782, 816, 797, 6, 132, 19, 886, 2997.51, 46.56), (4678.80, 86.37, -240.59, 254.44, 205.21, 242.09, 0.76, 254.6)),
]


def control():
    print("control: the paper's rows at its printed parameters (computed, printed)")
    print("model n: sieve; d_lat; T; P_wrong; T_sample; N T_dec; T_FFT; chance; cost; mu over the ideal distance, sigma over mu")
    for name, eta, (m, b, sieve, n_enu, n_fft, k_fft, n_lat, mu, sigma), printed in TABLES:
        q, rounds = 3329, ceil(2 * (4 ** eta / comb(2 * eta, eta)) ** n_enu)
        run, s, d_lat, last = lattice(q, eta, MODELS[name], b, m, n_lat)
        level, (decode, fft) = threshold(q, eta, last, mu, sigma), steps(q, s, n_fft, k_fft, TRANSFORM)
        got = (d_lat, level / LN2 + s / 2 * np.log2(4 / 3), wrong(q, b, s, m, n_lat, n_fft, k_fft, d_lat, mu, sigma, level), run + SAMPLER, decode, fft,
               hit(rounds, n_enu, n_fft, eta), add(run + SAMPLER, np.log2(rounds) + add(decode, fft)))
        print("%s %d: %d, %d; " % (name, n_enu + n_fft + n_lat, s, sieve) + "; ".join("%.2f, %.2f" % x for x in zip(got, printed))
              + "; %.3f, %.3f" % (mu / ideal(q, n_fft, k_fft), sigma / mu))
    print("two cells stand apart, 2882.14 and 143.30; the threshold and the cost printed in their rows fit the computed values")


ROWS = [("CC", 300), ("CC", 160), ("CN", 300), ("C0", 300)]

if __name__ == "__main__":
    control()
    done = {}
    print("set    model   cost | block sieve samples n_enu n_fft k_fft  log R log eps | vectors  table")
    for name, (model, table) in product(SETS, ROWS):
        n, samples, q, eta = lwe(name)
        key = (n, min(samples, 9 * n // 8), q, model, table)
        if key not in done:
            done[key] = search(n, samples, q, eta, MODELS[model], table=table)
        r = done[key]
        print("%-6s %-5s %6.2f | %5d %5d %7d %5d %5d %5d %6.1f %7.1f | %7.1f %6.1f%s" % (
            name, model, *r, r[2] / 2 * np.log2(4 / 3), r[6] * np.log2(q), "  (table under the size of the list)" * (table < 300)), flush=True)
