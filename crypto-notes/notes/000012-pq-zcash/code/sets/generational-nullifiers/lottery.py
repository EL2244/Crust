"""How an attacker fills a class: fees, fresh leaves, grinding, and the tail bound of Theorem 4(5)."""

from math import ceil, comb, exp, log, log2

PHI = [16.0**-j for j in range(4)] + [0]
PSI = [PHI[j] - PHI[j + 1] for j in range(4)]


def least_s(lam, log_q, log_err):
    """Least s with Q e^-lam (e lam / s)^s at most 2^-log_err."""
    s = ceil(lam)
    while -lam + s * (1 + log(lam / s)) + (log_q + log_err) * log(2) > 0:
        s += 1
    return s


def at_least(n, w, p):
    """Probability of at least w winners among n leaves."""
    return sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(w, min(n, w + 60) + 1))


print("1/psi for classes 1, 2, 3:", [round(1 / PSI[k], 1) for k in (1, 2, 3)])
for tps in (100, 50000):
    nu = 75 * tps
    cap = [ceil(2 * PSI[k] * nu) for k in (1, 2, 3)]
    print(f"{tps} per second: caps {cap}, as a share of a block", [f"{100 * c / nu:.2f}%" for c in cap])
    print("  fresh leaves to fill a cap without grinding", [round(c / PSI[k]) for c, k in zip(cap, (1, 2, 3))])
    print(
        "  all 2 nu leaves of a block: mean winners, and the bound s at Q = 2^60 and error 2^-40",
        [(round(2 * nu * PSI[k], 1), least_s(2 * nu * PSI[k], 60, 40)) for k in (1, 2, 3)],
    )

print("1 + 1/psi, the factor on the simulation error after Theorem 6:", [round(1 + 1 / PSI[k]) for k in (1, 2, 3)])
H, G = [4096 * 16**j for j in range(3)], 2048
for tps in (100, 50000):
    nu = 75 * tps
    one = {k: ceil(2 * PSI[k] * nu) * (2 * H[k] + G) for k in (1, 2)}  # item 1
    age = {k: 2 * H[k] + 2 * H[k - 1] + G for k in (1, 2)}  # Lambda_k
    pct = lambda f: [f"{100 * f(k):.0f}%" for k in (1, 2)]
    lam, s = 2 * nu * PHI[3], ceil(2 * PSI[3] * nu)
    print(
        f"Theorem 4 at {tps} per second, classes 1 and 2: Lambda against 2H + G", pct(lambda k: age[k] / (2 * H[k] + G))
    )
    print(
        "  share of item 1: item 5 at the least s",
        pct(lambda k: (ceil(2 * nu * PSI[k]) - 1) * age[k] / one[k]),
        "item 4 with D = 2 nu Lambda",
        pct(lambda k: PSI[k] * 2 * nu * age[k] / one[k]),
        "with D = nu Lambda",
        pct(lambda k: PSI[k] * nu * age[k] / one[k]),
    )
    print(f"  class 3: least s {ceil(lam)}, cap {s}, error at s = cap {exp(-lam + s * (1 + log(lam / s))):.4f} Q")

print("Grinding for 4 winners in class 3. A try reorders the block, and evaluates one draw for each leaf.")
for n in (4, 16, 64, 256, 1024, 4096):
    p = at_least(n, 4, PSI[3])
    print(f"  {n} leaves: 2^{-log2(p):.1f} tries, 2^{log2(n / p):.1f} draws")
