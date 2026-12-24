"""The constant c of Theorem 21, an asymptotic lower bound on signature length.

For each setting on a grid, evaluate the parameters of the proof (Section 7 of
the main page, as changed by Section A3), check the side conditions, and find
the least c that covers the proof's bounds. As in Remark 24, ell_R and ell_G
are free. A name that starts with ln_ is a natural logarithm, and one that
starts with inv_ is the natural logarithm of a reciprocal.
"""

from itertools import product
from math import ceil, exp, log as ln


def ln_sum(*logs):
    top = max(logs)
    return top + ln(sum(exp(x - top) for x in logs))


def least_c(part, q, v, ell_R, ln_gen, eta, inv_delta, k, J, gamma):
    """ln_gen is ln(1 + q_G + ell_G)."""
    kappa, g, pi0 = 2 * k, eta / (2 * J), 1 / (2 * J)
    ln_P = ln(q * k * J * ell_R / eta * (gamma + ln_gen + inv_delta))
    inv_xi = inv_delta + ln(40 / pi0)
    zeta = pi0 * g / (800 * kappa)
    h = v + kappa * ln(v * kappa + 1) + 1 + v * ln(v)

    # Raise B until q kappa t1 / zeta <= e^B.
    B = 10.0
    while True:
        B1 = gamma + 6 * kappa * B
        S1 = ceil(8 * kappa * v * (2 + B1 + 6 * kappa * B) / zeta)
        S = (kappa + 1) * S1
        M = ceil(10 * (S * kappa + v * kappa**2) * (ln(S) + 3 * B) / (g * pi0))
        ln_Gamma = ln(v * (S + 1) / zeta) + ln(3 + (S * h + 1) / zeta**2)
        ln_Delta = ln_sum(max(ln(1 + 64 * q * J / eta), ln(2 * ell_R) + ln_Gamma), 0)
        inv_theta0 = ln(4 * q / zeta) + ln_Gamma
        inv_z = ln(2 * q * M / g) + ln_Gamma
        inv_z1 = ln(2 * S * M * kappa**3) + inv_theta0
        Xi = ln_sum(inv_z, 0) + ln_sum(inv_z1, 0) + ln(3 * M * kappa**4) + 1
        inv_eps = 2 * kappa * Xi + 8 * kappa + 12 - ln(g)
        ln_K = ln_sum(ln(2 * inv_xi) + inv_eps, 0) if part == 1 else 0
        ln_batch = ln(16 * M / g) + ln_Gamma + ln(inv_xi - ln(zeta))
        ln_t0 = ln_sum(max(ln_gen, ln_K, ln_batch), 0)
        ln_t1 = ln_t0 + J * ln_Delta
        need = ln(q * kappa / zeta) + ln_t1
        if need <= B:
            break
        B = need * 1.0001

    ln_psi = (kappa + 1) * ln(8) + kappa * ln(v * kappa)
    inv_theta1 = ln(8 / zeta) + gamma * ln(2) + ln_psi + 2 * kappa * ln(kappa)
    inv_theta = max(inv_theta0, inv_theta1)

    # Side conditions, at the first and last scales.
    assert inv_theta1 <= B1 and v + kappa <= zeta * S1
    for ln_t in (ln_t0 + ln_Delta, ln_t1):
        ln_n = ln_t - ln_Gamma
        ln_places = ln_sum(ln(kappa) + ln_sum(ln(4) + ln_n, 0), 0)
        inv_eps3 = ln(8) + kappa * ln_places + inv_theta
        ln_rbar = max(ln(4) + kappa * ln(v * kappa), ln_n)
        assert ln_rbar + inv_eps3 <= B1 + 6 * kappa * B  # Lemma 11
        assert ln_n >= ln(2 * ln(1 / zeta))  # Lemma 15
        assert ln(g / M) + ln_n >= ln(8 + 8 * inv_xi)  # Lemma 18
        ln_pairs = ln(S) + 2 * ln_sum(ln(2 * kappa) + ln_n, 0)
        assert ln_sum(ln_pairs, 0) <= ln(S) + 3 * B  # Lemma 18

    # Oracle queries of one execution at the last scale, which costs most.
    ln_G = kappa * ln(v * kappa + 1)
    b = ln(32 * v * v / zeta) + 2 * ln(S1) + ln_G
    inv_eps2 = 2 * b + inv_theta + ln(8 * kappa + 8)
    ln_L = ln(2 * kappa * v / zeta) + kappa * ln(8 * v * kappa) + ln_G + inv_eps2
    inv_eps4 = ln_L + kappa * ln(v + 1) - ln(zeta)
    ln_named = ln_sum(ln(v + kappa), ln(S * v) + kappa * ln(2) + inv_eps4)
    ln_cap = ln(3 * q * q) + ln_t1 + 2 * inv_xi + (ln_K if part == 1 else 2 * inv_eps)
    ln_queries = ln_sum(
        ln_t1 + ln(v),
        ln_t1 + kappa * ln(v + 1) + ln_named,
        ln(S * v) + ln_t1 - ln_Gamma + inv_eps4,
        ln_cap,
        ln_K + ln(q),
    )

    ln_signatures = ln(2) + ln_t1
    ln_allowed = ln_gen + gamma * ln(2) + 2 * inv_delta
    if part == 1:
        ln_executions = 2 * ln(ceil(4 / pi0 * (ln(8) + inv_delta)))
        # N must cover 8 times the tries times the signatures.
        ln_N = ln(8) + ln_K + ln_signatures + 2 * ln_executions
        excess = max(ln_N - ln_gen, ln_queries + ln_executions - ln_allowed)
        return excess / ((J + k) * ln_P)
    inv_success = inv_eps + ln(2) - ln((0.75 * pi0 - zeta) / 2 - pi0 / 20)
    if part == "costs":  # part (ii): its signatures, and its queries over its success
        return ln_t1, ln_sum(ln_signatures, ln_queries) + inv_success + inv_delta
    return max((ln_signatures - ln_gen) / (J + 1), inv_success / k, (ln_queries - ln_allowed) / (J + 1 + k)) / ln_P


GRID = list(
    product(
        sorted({(q, max(2, int(q**e))) for q in (2, 16, 10**3, 10**6, 10**12) for e in (0, 0.5, 1)}),
        (1, 10**3, 10**12),  # ell_R
        (0, 5, 500),  # ln(1 + q_G + ell_G)
        (1, 0.25, 0.001),  # eta
        (ln(2), 10, 10**6),  # ln(1/delta)
        # k, J, gamma
        ((2, 1, 1), (2, 50, 100), (40, 1, 1000), (40, 50, 1), (2, 1, 10**6), (40, 50, 10**8)),
    )
)

print(len(GRID), "settings for each part")
for part, name in ((1, "(i)"), (2, "(ii)")):
    cs = [least_c(part, *qv, r, gen, eta, d, *kJg) for qv, r, gen, eta, d, kJg in GRID]
    print(f"part {name}: c from {min(cs):.0f} to {max(cs):.0f}")

# Where part (ii) says nothing. Take eta = delta = 1/4, as Corollary 22(i) does,
# ell_R = 1, q_G = ell_G = 0 and one scale, where the forger asks for at least
# t1 signatures. Raise gamma until gamma >= 2 log t1 + 1, which (*) requires.
costs = []
for (q, v), k in product(((2, 2), (16, 2), (16, 16), (1000, 31)), (2, 3, 8)):
    gamma = 1.0
    while True:
        ln_t1, ln_ratio = least_c("costs", q, v, 1, 0, 0.25, ln(4), k, 1, gamma)
        need = 2 * ln_t1 / ln(2) + 1
        if need <= gamma:
            break
        gamma = need * 1.0001
    costs.append((ln_t1, ln_ratio))
print(
    f"part (ii): least log2 signatures {min(c[0] for c in costs) / ln(2):.1f},",
    f"least log2(queries/success) {min(c[1] for c in costs) / ln(2):.0f}",
)
