"""The block size at which module-BKZ over a cyclotomic field has the slope of plain BKZ.

[DEP25] Ducas, Engelberts, de Perthuis, "Predicting module-lattice reduction", ePrint 2025/1904: equation 3 with
        Heuristics 2 and 4, Lemma 10 and equation 6. Block sizes are dimensions over the rationals.
The paper gives a range. Its low end counts the skewness and the index gap, and its high end sets both to zero. For the
index gap we take the paper's bound -sum ln(p) / (p^rank - 1) over all primes (section 5.1).
"""
from math import lgamma, log, pi

from scipy.optimize import brentq
from scipy.special import digamma
from sympy import divisors, primefactors, primerange, totient

EULER = 0.5772156649015329
PRIMES = list(primerange(2, 2000))


def lgh(n, roots=2):
    """Expected ln of the first minimum at determinant 1, for a field with this many roots of unity."""
    return (log(roots) - EULER + lgamma(1 + n / 2)) / n - log(pi) / 2


def gap(c):
    """The discriminant gap of the field of conductor c."""
    return sum((p - 2) / (p - 1) * log(p) - log(p - 1) for p in primefactors(c)) / 2


def slope(beta, c, low):
    d = int(totient(c))
    t = lgh(beta, c if c % 2 == 0 else 2 * c) + gap(c)
    if low:
        rank = beta / d
        t += (log(d / 2) + digamma(rank) - digamma(beta / 2)) / 2 - sum(log(p) / (p ** rank - 1) for p in PRIMES if rank * log(p) < 50)
    return 2 * t / (beta - d)


def matching(beta, c):
    """The low and the high end of the matching block size."""
    plain, d = 2 * lgh(beta) / (beta - 1), int(totient(c))
    return tuple(brentq(lambda b: slope(b, c, low) - plain, max(50, 4 * d), 4 * (beta + d)) for low in (True, False))


def best(beta, conductor):
    """(least low end, least high end, conductor of the first) over the cyclotomic subfields that leave rank 8 or more."""
    fields = [c for c in divisors(conductor) if c > 2 and c % 4 != 2 and 8 * totient(c) <= beta]
    ends = [matching(beta, c) + (c,) for c in fields]
    return min(ends)[0], min(e[1] for e in ends), min(ends)[2]
