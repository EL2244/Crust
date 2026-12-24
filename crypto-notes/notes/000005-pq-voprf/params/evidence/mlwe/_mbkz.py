"""The slope of module-BKZ over a cyclotomic field, and the block size that matches plain BKZ.

Source: Ducas, Engelberts, de Perthuis, "Predicting Module-Lattice Reduction", ePrint 2025/1904. Block sizes are
dimensions over Q, so a module block of rank b over a field of degree d has size b d.
"""
from functools import lru_cache
from math import gcd, lgamma, log, pi

from scipy.optimize import brentq
from scipy.special import digamma

EULER = 0.5772156649015329


def primes(top):
    sieve = bytearray([1]) * (top + 1)
    for p in range(2, top + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(range(p * p, top + 1, p)))
            yield p


PRIMES = list(primes(100000))
FACTORS = lru_cache(maxsize=None)(lambda c: [p for p in PRIMES if c % p == 0])


@lru_cache(maxsize=None)
def degree(c):
    return sum(gcd(i, c) == 1 for i in range(1, c + 1))


def lgh(n):
    """Expected ln of the first minimum in dimension n at determinant 1 (Heuristic 2)."""
    return (log(2) - EULER + lgamma(1 + n / 2)) / n - log(pi) / 2


def index_gap(c, rank):
    """Equation 7, summed over the prime ideals above p: g ideals of norm p^f, with f the order of p modulo the part of
    the conductor that is prime to p."""
    total = 0.0
    for p in PRIMES:
        if rank * log(p) > 60:
            break
        m = c
        while m % p == 0:
            m //= p
        f, x = 1, p % m
        while x != 1 % m:
            f, x = f + 1, x * p % m
        if f * rank * log(p) < 600:
            total += degree(m) * log(p) / (float(p) ** (f * rank) - 1)
    return -total / degree(c)


def terms(c, beta):
    """(d, t1, t2, t3, t4) of equation 3 at block size beta, for the field of conductor c (odd or a multiple of 4).
    t3 and t4 are the lower ends of section 4.6; their upper ends are 0."""
    d, roots = degree(c), c if c % 2 == 0 else 2 * c  # section 2.2
    t1 = lgh(beta) + log(roots / 2) / beta  # Heuristic 4
    t2 = sum((p - 2) / (p - 1) * log(p) - log(p - 1) for p in FACTORS(c)) / 2  # Lemma 10
    if d == 1:
        return d, t1, t2, 0.0, 0.0
    t3 = log(d) / 2 + (digamma(beta / d) - log(2)) / 2 - digamma(beta / 2) / 2  # equation 6, with no real embedding
    return d, t1, t2, t3, index_gap(c, beta / d)


def slope(c, beta):
    """The two ends of ln alpha, minus the slope over Q, of module-BKZ (section 4.6): the flatter and the steeper."""
    d, t1, t2, t3, t4 = terms(c, beta)
    return 2 * (t1 + t2 + t3 + t4) / (beta - d), 2 * (t1 + t2) / (beta - d)


def matching(c, beta):
    """The two ends of beta_eq, at which module-BKZ has the slope of plain BKZ at beta (section 5). The module block has
    rank 2 at least (section 3.2) and the search starts at 50, so an end under max(50, 2 d) is given as that value."""
    target, d = 2 * lgh(beta) / (beta - 1), degree(c)
    low, ends = max(50, 2 * d), []
    for end in (0, 1):
        f = lambda b: slope(c, b)[end] - target
        ends.append(low if f(low) <= 0 else brentq(f, low, 8 * (beta + d), xtol=1e-9))
    return tuple(ends)


def plain(c, beta, end=0):
    """The inverse: the block size at which plain BKZ has the slope of module-BKZ at beta."""
    target = slope(c, beta)[end]
    return brentq(lambda b: 2 * lgh(b) / (b - 1) - target, 50, 4 * beta, xtol=1e-9)
