# Code parameters of the underlying argument (Ligero with polynomial challenges).
from math import lgamma, log, log2


def lC(n, t):  # log2 C(n,t), n huge
    if t <= 0:
        return 0.0
    return (t * log(n) - lgamma(t + 1)) / log(2)  # upper bound n^t/t!


def chk(n, k, e, Lam, lam, ends=False):
    if e * Lam < lC(n, k + 1) + lam + 1:
        return None
    N = k + e - 1
    f = lambda s: lC(n, N + s + 1) - (s + 1) * Lam <= -(lam + 1)
    if not f(8 * k):
        return None
    lo, hi = -1, 8 * k
    while hi - lo > 1:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m
    s0 = hi
    tot = 0
    for j in range(1, s0 // e + 1):
        for sig in ({0, min(e - 1, s0 - j * e), s0 - j * e} if ends else range(s0 - j * e, -1, -1)):
            mu = min(sig, e - 1)
            # smaller mu: geometric, <1%
            x = lC(n, k - 1 + (j + 1) * (mu + 1) + sig) - (j * e + sig) * Lam + 0.01
            if x > -lam - 1:
                return None
            tot += 2 ** (x + lam)
    return s0 if tot <= 0.5 else None


def params(n, k, Lam, lam, ends=False):
    "least e, with its s0, for which the first round errs with probability at most 2^-lam"
    if chk(n, k, k - 1, Lam, lam, ends) is None:
        return None
    lo, hi = 0, k - 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if chk(n, k, m, Lam, lam, ends) is None:
            lo = m
        else:
            hi = m
    return hi, chk(n, k, hi, Lam, lam, ends)


def rough(n, k, Lam, lam):
    "the same from the extreme terms of each sum only, for ranking"
    return params(n, k, Lam, lam, True)


def chain(m):
    "field elements that the prover sends to turn a claim about witness bits into one about packed m-bit elements: p-1 for each prime factor p of m"
    s = 0
    p = 2
    while m > 1:
        while m % p == 0:
            s += p - 1
            m //= p
        p += 1
    return s


def algebraic_grinding(nu, kappa, lam):
    """grinding bits that bring each algebraic round to 2^-lam, and the calls reserved for them.
    The errors times the field size are nu (response), 2 (each zerocheck round), 1 (evaluations and each descent round).
    """
    primes = 0
    m = kappa
    p = 2
    while m > 1:
        while m % p == 0:
            primes += 1
            m //= p
        p += 1
    g = [max(0, lam + log2(x) - kappa) for x in [nu] + [2] * nu + [1] * (1 + primes)]
    return g, 4.6 * 2 ** g[0] + 1.6 * sum(2**x for x in g[1:])
