"""Algebraic attacks on LWE with bounded noise and very many samples.

[AG11]   Arora, Ge, "New algorithms for learning in presence of errors": an error with d possible values gives one
         equation of degree d for each sample.
[ACFP14] Albrecht, Cid, Faugere, Perret, "Algebraic algorithms for LWE": Groebner bases on a semi-regular system cost
         at most O(m D binom(n + D, D)^omega) for m equations in n unknowns (equation 3), where D is the first degree
         with a non-positive coefficient in prod (1 - z^d_i) / (1 - z)^n. We count binom(n + D, D)^omega alone, as the
         lattice estimator does, and take omega = 2, the most favourable value for the attacker.
"""
from math import comb, inf, lgamma, log

OMEGA = 2
MAX_DEGREE = 400


def log2_binom(a, b):
    return (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


def degree_of_regularity(n, equations):
    """equations: [(degree, count)]. Exact integer arithmetic; None if the degree exceeds MAX_DEGREE."""
    series = [comb(n - 1 + i, i) for i in range(MAX_DEGREE + 1)]
    for d, m in equations:
        factor, c, k = [], 1, 0
        while k * d <= MAX_DEGREE and c:
            factor.append(c if k % 2 == 0 else -c)
            k += 1
            c = c * (m - k + 1) // k
        series = [sum(f * series[i - j * d] for j, f in enumerate(factor) if j * d <= i) for i in range(MAX_DEGREE + 1)]
    return next((i for i, c in enumerate(series) if c <= 0), None)


def arora_ge(n, m, error_support, secret_support=None):
    """log2 cost for m samples on n unknowns; the secret's own range adds n equations."""
    equations = [(error_support, m)] + ([(secret_support, n)] if secret_support else [])
    equations = [e for e in equations if e[0] <= MAX_DEGREE and e[1] > 0]
    d = degree_of_regularity(n, equations) if equations else None
    return {"bits": OMEGA * log2_binom(n + d, d) if d else inf, "degree": d}


def best_arora_ge(n, m, tail, secret_support=None):
    """tail lists (d, chance that an error lies outside its d most likely values). For each d the attack uses as many
    samples as keep all errors inside with chance 1/2."""
    best = {"bits": inf, "degree": None}
    for support, outside in tail:
        used = m if outside == 0 else min(m, int(log(2) / outside))
        if used > n:
            r = arora_ge(n, used, support, secret_support)
            if r["bits"] < best["bits"]:
                best = dict(r, support=support)
    return best


if __name__ == "__main__":
    # Known values: n + 1 quadrics in 20 variables have degree of regularity 11 or 12 by convention (first non-positive
    # coefficient: 11); linearization succeeds at degree d once m exceeds the number of monomials.
    assert degree_of_regularity(20, [(2, 21)]) == 11
    assert degree_of_regularity(40, [(5, comb(44, 5) + 1)]) == 5
    assert degree_of_regularity(30, [(2, 30)]) == 31
    print("ok")
