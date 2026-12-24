"""Evaluates Proposition 9 (the forger that guesses old cells) and Corollary 9'.

Completeness is perfect (eta = 1) and counts are base-2 logarithms. The rate of
the guessing rule is nu = (k / (e v))^k, which every scheme allows, or nu = 1
under public membership.
"""

from math import ceil, e, log, log2


def log_sum(*logs):
    top = max(logs)
    return top + log2(sum(2 ** (x - top) for x in logs))


def cost(q, v, k, q_gen, delta, public, tries_only=False):
    """log2 of signatures plus oracle queries, at the least Lambda that k allows."""
    span = max(1, v * log(1 + q / v) / (k - 1)) / log(2)  # log2(e^Lambda)
    inv_nu = 0 if public else k * log2(e * v / k)
    R = ceil(4 * (k + 1) * log(2 / delta))
    xi = delta / (12 * R)
    A = log2(10**4 * (k + 1) ** 3 * q * v) + inv_nu
    inv_eps = log2(5000 * (k + 1) ** 3) + (k + 1) * A
    t0 = log_sum(max(log2(q_gen), log2(5000 * (k + 1) ** 4 * v * log(1 / xi)) + inv_nu), 0)
    N = log2(2 * R) + log_sum(t0 + span, 0)
    K = log_sum(log2(4 * log(1 / xi)) + inv_eps, 0)
    if tries_only:
        return log2(R * q) + K
    closure = N + log2(36 * (k + 1) ** 2 / xi**2) + 2 * log2(q)
    return log_sum(N, N + log2(v), closure, log2(R * q) + K)


def best(q, v, public):
    """The least cost over k, for q_G = q and delta = 1/4."""
    top = min(v // 2, ceil(4 * v**0.5))
    return min((cost(q, v, k, q, 0.25, public), k) for k in range(2, top + 1))


print("v = 10^4, q = q_G growing: exponents of q in the limit")
v = 10**4
k = ceil(v**0.5) + 1
signatures = 1 + v / (k - 1)
print(
    f"  Proposition 9, k = {k}: queries {max(signatures + 2, k + 2):.0f},"
    f" signatures {signatures:.0f}, messages {signatures + k + 1:.0f}"
)
span = 564  # e^Lambda = q^564, 1/eps = q^(4k)
k = ceil(4 * (v / span + 1))
print(f"  Theorem 1(i), k = {k}: queries {span + 8 * k + 2}," f" signatures {span + 4 * k}, messages {span + 8 * k}")
print(f"  one signature, q^2 binom(q, v): {v + 2}")
i = max(i for i in range(1, 200) if i * (i + 1) <= v)
print(f"  subset tree, i = {i} levels, arity q^(1/2): withstands (i - 1) / 2 = {(i - 1) / 2:.0f}")

print("v = 10^4, q_G = q, delta = 1/4: exponent of q in signatures plus queries")
for exp10 in (5, 30, 100):
    q = 10**exp10
    row = [best(q, v, public) for public in (False, True)]
    print(
        f"  q = 10^{exp10}: guessing {row[0][0] / log2(q):.1f} (k = {row[0][1]}),"
        f" public membership {row[1][0] / log2(q):.1f} (k = {row[1][1]})"
    )

print("The constant c in q^(c v^(2/3))")
print(f"  limit: (8/81)^(1/3) = {(8 / 81) ** (1 / 3):.4f}")
for v in (10**4, 10**6):
    sizes = [2 * int(v**x) for x in (1, 1.5, 2, 2.5, 3, 3.5, 4, 6, 10)]
    worst = max(best(q, v, False)[0] / (v ** (2 / 3) * log2(q)) for q in sizes)
    print(f"  v = {v}, q = 2 v^x for nine x from 1 to 10: at most {worst:.2f}")

print("log2 of the queries R K q that the tries make (nu = 1, k = v = 2, delta = 1/2)")
for q in (2**4, 2**10, 2**16):
    print(f"  q = {q}: {cost(q, 2, 2, 1, 0.5, True, tries_only=True):.1f}")
