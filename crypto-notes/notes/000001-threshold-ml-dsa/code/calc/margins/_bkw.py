"""An idealized count of coded BKW on LWE with a small modulus and very many samples, in additions modulo q.

[GJS15] Guo, Johansson, Stankovski, "Coded-BKW: solving LWE using lattice codes", ePrint 2016/310, sections 5 and 6.
[KF15]  Kirchner, Fouque, "An improved BKW algorithm for LWE", ePrint 2015/552, Lemma 1, Theorem 2, sections 3.4 and 5.2.

All lists have 2^m = q^b samples, and t steps follow one another. The first p are plain BKW: each clears b coordinates
and adds no coding noise. After them, the j-th step from the end clears N_j coordinates by a code of q^b words and leaves
the variance v = 2^j q^(2(1 - b/N_j)) / 12 on each ([GJS15] 5.2, 5.3). The final noise has variance
2^t k sigma^2 + v sigma_s^2 n' on n' coded coordinates ([GJS15] Theorem 1), where sums of k given samples make the first
list (a sparse case of the sample expander of [KF15] 5.2). Its bias exp(-2 pi^2 variance / q^2) shows on 1 / bias^2
samples ([KF15] Lemma 1, Theorem 2). A step costs 2^m additions for each coordinate that it leaves ([GJS15] (8), (9)).

In the attacker's favour, b and N_j are real numbers, lists keep their size ([KF15] 3.4), the secret has its mean norm,
the test takes no more samples for many candidates, and the first list, decoding, the normal form and the last step cost
nothing. Codes have the paper's constant 1/12, which it calls pessimistic, and a list holds two samples for each of the
q^b / 2 classes up to sign, the size at which all pairs in a class refill it. The last step is
  code   one more code of 2^m words and a Fourier transform ([GJS15] 5.5), or
  free   a cost set to zero, with no method behind it: m / H coordinates, at H bits of entropy each, drop out with no
         added noise and no work.
"""
from functools import cache
from itertools import accumulate
from math import ceil, e, log, log2, pi

import _model as model

STEP = 0.1  # grid on m


def lengths(m, lq, v, first, last):
    """Coordinates N_j that the coded steps j = last, ..., first clear at the variance v, in their order."""
    rate = lambda j: min(lq, max(1e-9, lq + (j - log2(12 * v)) / 2))  # bits that a coordinate costs, b log2(q) / N_j
    return [m / rate(j) for j in range(last, first - 1, -1)]


@cache
def count(n, lq, error_variance, secret_variance, entropy, log_samples, last):
    """(log2 of additions, m, t, p, k) for the least m on the grid that clears all n coordinates."""
    for i in range(int(30 / STEP), int(700 / STEP)):
        m = i * STEP
        k = max(1, ceil(m / log_samples))
        allowed = 4 ** lq * m * log(2) / (4 * pi ** 2)  # the variance at which 1 / bias^2 = 2^m
        to_clear = n - m / entropy if last == "free" else n
        t = 1
        while k * 2 ** t * error_variance < allowed:
            for p in range(t):
                coded = to_clear - p * m / lq
                v = (allowed - k * 2 ** t * error_variance) / (secret_variance * coded)
                steps = [m / lq] * p + lengths(m, lq, v, 1 if last == "free" else 0, t - p)
                if sum(steps) >= to_clear:
                    return m + log2(sum(n - done for done in accumulate(steps[:t]))), m, t, p, k
            t += 1
    return None


def entropy(d):
    p = model.pmf(d)
    return -sum(x * log2(x) for x in p.values() if x > 0) if p else log2(2 * pi * e * model.variance(d)) / 2


def price(inst, last):
    """On the instance as given, or in normal form if the error is the narrower part."""
    n, samples, lq, [(secret, _)], [(error, _)] = model.as_lwe(inst)
    small = min(secret, error, key=model.variance)
    return count(n, lq, model.variance(error), model.variance(small), entropy(small), log2(samples), last)
