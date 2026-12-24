# Sizes of key and signature under the same wide shift with other signers: ordinary rejection with uniform masks, with Gaussian masks,
# and Gaertner's step (ePrint 2024/2052) in place of ours. The target is e_U <= 2^-128 at 2^30 keys off 2^-128 of the matrices, as in sizes.py.
from functools import cache
from math import ceil, sqrt, log, log2, exp, pi, e, sinh
from scipy.optimize import brentq, minimize_scalar
from scipy.stats import norm
import sizes
from sizes import n, limit, lg_x, hint_bits, norms, rule, lwe_block, delta, T0, FORK, RT
from lattice_size import sis_block_linf
TAU, LWE, SIS, STRONG, LGD, NEED = 60, 863, 909, 868, -168, 2 * (-128 + log2(.0945)) - 158
S0 = sqrt(2 / log(2))

@cache
def least_eta(k, l, q):
    """The least eta, a power of two, at which the key instance reaches ML-DSA-87's block size."""
    return next((x for x in (2, 4, 8, 16, 32, 64) if (lwe_block(l * n, k * n, q, sqrt(x * (x + 1) / 3)) or 9999) >= LWE), None)

def shift(k, l, q, D):
    """The least width of the shift that meets the target for e_U by the entropy term of X alone."""
    return max(2, ceil(2 ** ((k * log2(q / D) - NEED / n) / l)))

@cache
def tail(m):
    """t such that all of m sums of TAU values uniform on [-1, 1] are below t, except with probability 2^LGD (Chernoff's bound)."""
    f = lambda t: minimize_scalar(lambda u: TAU * log(sinh(u) / u) - u * t, bounds=(1e-3, 200), method='bounded').fun + log(2 * m) - LGD * log(2)
    return brentq(f, 1, TAU - 1)

def shapes():
    for k in range(4, 15):
        for l in range(3, 21):
            for b in range(46, 97):
                q = int(2 ** (b / 2))
                for D in (2 ** i for i in range(3, b // 2 - 2)):
                    yield k, l, q, D, shift(k, l, q, D)

def first(cands, ok):
    return next(c for c in sorted(cands) if ok(c))

far = cache(lambda k, l, q: min(delta(SIS) ** (m - 1) * q ** (k * n / m) / sqrt(m) for m in range(k * n, (k + l + 1) * n + 1, 64)))

def uniform():
    """Masks uniform on (-g1, g1], high parts of step 2 g2, no hint: the signer rejects on z and on the low part, and one trial in four passes.
    The forger's vector has max norm z, after the shift is subtracted."""
    out = []
    for k, l, q, D, N in shapes():
        t = tail((k + l) * n)
        for f in (.5, .6, .7, .8, .9):
            g1, g2 = l * n * t * N / 2 / (f * log(4)), k * n * t * D / 2 / ((1 - f) * log(4))
            z = max(g1 + TAU * N / 2, g2 + TAU * (D / 2 + D / 8))
            # a filter: above 2.4 times the mean coefficient of the Euclidean solution at block size SIS, the block size for the max norm is lower
            if 8 * z < q and z < 2.4 * far(k, l, q):
                out.append((round(n / 8 * (k * log2(q / D) + l * log2(2 * g1)) + 32), z, k, l, q, N, D))
    fail = {}
    def ok(c):
        _, z, k, l, q, *_ = c
        if z >= fail.get((k, l, q), q) or not least_eta(k, l, q): return False
        if sis_block_linf(k * n, (k + l + 1) * n, q, z) >= SIS: return True
        fail[k, l, q] = z
    s, z, k, l, q, N, D = first(out, ok)
    return 'bytes %d, k %d l %d lg q %.1f eta %d N %d delta %d lg max norm %.1f' % (s, k, l, log2(q), least_eta(k, l, q), N, D, log2(z))

hints = cache(lambda i: hint_bits(2 ** (-i / 2)))

def gaussian():
    """Gaussian masks of width alpha sqrt(TAU) |x|, with one trial in four passing the rejection step, and hints as in the scheme.
    Challenges pass a spectral test in the proportion of T_0 to |z_0|."""
    t = norm.isf(2. ** LGD)
    al, T, lim = brentq(lambda a: t / a + 1 / (2 * a * a) - log(4), 1, 99), T0 / (16 * S0) * sqrt(TAU), cache(limit)
    out = []
    for k, l, q, D, N in shapes():
        R1 = l * n * N * N / 12 + .63 * sqrt(l * n / 180) * N * N
        E = (sqrt(k * n * D * D / 3 + sqrt(k * n * 4 / 45) * D * D) + sqrt(k * n)) / 2
        sg = al * sqrt(TAU * (R1 + E * E))
        Rx = sqrt(R1 + (E + D / 8 * sqrt(k * n / 10)) ** 2) + D / 8 * sqrt(k * n / 10)
        for i in range(-4, 7):
            g = sg * 2 ** (i / 2)
            be = sqrt((k + l) * n * sg ** 2 + k * n * g * g / 12) + T * Rx
            if be < lim(SIS, k, l, q):
                out.append((round(n / 8 * (k * log2(q / D) + l * log2(sg * sqrt(2 * pi * e)) + k * hints(i)) + 32), be, k, l, q, N, D, sg))
    s, be, k, l, q, N, D, sg = first(out, lambda c: least_eta(*c[2:5]))
    return 'alpha %.1f, bytes %d, k %d l %d lg q %.1f eta %d N %d delta %d lg sigma %.1f norm/q %.3f' % (al, s, k, l, log2(q), least_eta(k, l, q), N, D, log2(sg), be / q)

def sweep(V0, widths):
    """The grid of sizes.py at ML-DSA-87's block sizes, for a given V_0 and a choice of widths for z_0."""
    q, found = sizes.q, []
    for k in range(5, 9):
        for l in range(10, 13):
            new, second = limit(SIS, k, l), limit(STRONG, k, l)
            for D in (2 ** i for i in range(4, 14)):
                N = next((N for N in range(32, 4097, 32) if n * (k * log2(q / D) - l * log2(N)) <= NEED and lg_x(k, l, N, D) <= NEED), None)
                for W in (2 ** i for i in range(2, 14)) if N else ():
                    for s0 in widths:
                        size, p, c = rule(k, l, 2, N, D, W, V0, s0)
                        _, be, b1, _ = norms(k, l, 2, N, D, *p, c, T0 * s0 / S0)
                        if FORK * be < new and 2 * b1 < second: found.append((round(size), k, l, N, D, W, round(s0, 2)))
    return min(found)

if __name__ == '__main__':
    print('uniform masks:', uniform())
    print('Gaussian masks:', gaussian())
    # Gaertner's Lemma 6: a step at alpha = width / |v| repeats M times; a binary challenge of weight 128 has 251.7 bits and takes 128 steps
    M = lambda a: 1 + 2 * a * sqrt(2 * pi) * exp(-(pi * a) ** 2 / 2 + 1 / (2 * a * a)) / (1 - exp(-2 * (pi * a) ** 2))
    a, ws = brentq(lambda a: 128 * log(M(a)) - log(2.7473), 1, 2), [S0 * (1 + i / 20) for i in range(-4, 9)]
    print('(bytes, k, l, N, delta, W, sigma_0), best over sigma_0: our step, alpha %.3f' % .7886 ** -.5, sweep(.7886, ws), "Gaertner's step, alpha %.3f" % a, sweep(a ** -2, ws))
