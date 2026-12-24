"""The numbers in the paper's section on the assumptions and its appendix of generic bounds.

Each row gives log2 of a quantity, at qs = 2^64 and K = lam, for the worst parameter set at
lam = 128, 192 and 256. The script fails if a value is not below the one that the paper quotes.
"""

from functools import partial

from mpmath import binomial, exp, factorial, ff, log, mpf, sqrt

from parameters import ETA, SETS, TWO, lg
from qrom import a3_proven

N = TWO**128
QS = TWO**64
LEVELS = (128, 192, 256)
EM_SETS = [p for p in SETS if p.em]


def row(name, f, below, sets=SETS):
    """Print the largest log2 f(p) at each level, and check it against the paper's exponents."""
    values = [max(lg(f(p)) for p in sets if p.lam == lam) for lam in LEVELS]
    print(f"{name:52}" + "".join(f"{x:9.2f}" for x in values))
    assert all(x < b for x, b in zip(values, below)), name


def span(name, f):
    """Print the least and the largest log2 f(p) at each level."""
    values = [[lg(f(p)) for p in SETS if p.lam == lam] for lam in LEVELS]
    print(f"{name:40}" + "".join(f"{min(v):8.1f}{max(v):6.1f}" for v in values))


def theta(p, B):
    return p.lam * QS * B / N


def excess(p, B, keys):
    """The coefficient of p / 2^lam in the classical bound on A2 or A2*, less 2."""
    t = theta(p, B)
    return min(1, QS * B * t) - 1 + QS * B * t**2 + t + 2 * keys * QS / N


def ln_gamma_star(p):
    """The exponent of the factor between distinct and independent blocks in the tree."""
    leaf = (p.b_leaf + p.b_stream) ** 2 if p.em else p.b_leaf**2 + p.b_stream**2
    inner = (p.b_node + p.b_hi) ** 2 + (p.t_open + p.tau - 2) * p.b_node**2
    return QS * (inner + p.tau * leaf) / N


def multiplicity(p):
    return {128: 3, 192: 5, 256: 6}[p.lam]


def R(p, queries):
    return 3 * QS * p.B * sqrt(p.lam * queries / TWO ** (p.lam + 128))


def inj_a(p, q):
    return (sqrt(4.4 * p.L / TWO**p.lam) + 3.8 * p.b_node * q**1.5 / TWO**p.lam) ** 2


def inj_b(p, q, c):
    return 1.001 * (sqrt(1.1 * p.L + p.b_node * c) + 2 * q * sqrt(p.b_node)) ** 2 / TWO**p.lam


def classical():
    row("delta_K", lambda p: TWO ** (2 * p.lam + 128) / factorial(p.lam + 1), (-339, -680, -1052))
    small = [lg(mpf("0.0001"))] * 3
    row("A2: coefficient of p, less 2", lambda p: excess(p, p.B, p.tau), small)
    row("A2: qs B theta", lambda p: QS * p.B * theta(p, p.B), [30] * 3)
    row("A2*: coefficient of p, less 2", lambda p: excess(p, p.B_star, p.nu), small)
    row("A2*: qs B* theta*^2", lambda p: QS * p.B_star * theta(p, p.B_star) ** 2, [-15] * 3)
    row(
        "A2*: B* theta* + 2 W theta* + 2 nu qs W / N",
        lambda p: (p.B_star + 2 * p.W) * theta(p, p.B_star) + 2 * p.nu * QS * p.W / N,
        [0] * 3,
    )
    row("A2*: ln gamma*", ln_gamma_star, [-49] * 3)
    row("A2*: qs B*", lambda p: QS * p.B_star, [75] * 3)
    row("A2*: bias qs B* / (4 eta N)", lambda p: QS * p.B_star / (4 * ETA * N), [-45] * 3)


def quantum():
    def third(p):
        m = multiplicity(p)
        return 2 * QS * p.B * theta(p, p.B) ** m / factorial(m + 1)

    def linear(p):
        return (4 * multiplicity(p) + mpf("2.02") * theta(p, p.B)) * QS * p.W / TWO**p.lam

    def crossing(p):  # R(q) = 32 m q^2 / 2^lam
        return (R(p, 1) * TWO**p.lam / (32 * multiplicity(p))) ** (mpf(2) / 3)

    row("quantum A2: third term", third, (-81, -175, -218))
    row("quantum A2: 1025 R^2 2^lam / p", lambda p: 1025 * R(p, TWO**p.lam) ** 2, (35, 38, 40))
    row("quantum A2: terms linear in c = qs W", linear, (-41, -103, -166))
    row("quantum A2: R at p = 2^(lam/2)", lambda p: R(p, TWO ** (p.lam // 2)), (-19, -34, -49))
    span("quantum A2: R is larger below p", crossing)

    def tree(p, m, q, c):
        """gamma, epsilon_0, R^2 and delta_K of the quantum bound on A2*, at K = lam."""
        b, t = p.B_star, theta(p, p.B_star)
        eps = (32 * (m + 1) * q**2 + 4 * (m + 1) * c + 2 * t * (c + QS * b)) / TWO**p.lam
        eps += 2 * QS * b * t**m / factorial(m + 1)
        delta = TWO ** (2 * p.lam + 128) / factorial(p.lam + 1)
        return 1 / (1 - QS * b**2 / N), eps, 8 * (QS * b) ** 2 * p.lam * q / TWO ** (p.lam + 128), delta

    def tree_value(p, q, c):  # The multiplicative bound at eta = 1/1025, times 2^lam.
        gamma, eps, rr, delta = tree(p, p.lam // 32, q, c)
        assert gamma * (1 + mpf(1) / 1025) <= 1 + ETA
        return ((1 + ETA) * eps + gamma * 1026 * rr + delta) * TWO**p.lam

    def tree_slack(p):  # The additive bound less (128 p^2 + 16 c) / 2^lam; it increases with p and c.
        q, c = TWO ** {128: 51, 192: 82, 256: 113}[p.lam], TWO**90
        gamma, eps, rr, delta = tree(p, 3, q, c)
        r = sqrt(rr)
        return gamma * ((1 + r) * (1 + eps) + r + rr) - 1 + delta - (128 * q**2 + 16 * c) / TWO**p.lam

    for p in SETS:  # The coefficients of 1, c, p^2 and p. Those of 8 c and p^2 are printed over the quoted value.
        f, lead = partial(tree_value, p), mpf("1.001") * (p.lam + 32)
        square = (f(2, 0) - 2 * f(1, 0) + f(0, 0)) / 2
        assert f(0, 0) <= TWO**31 and f(0, 1) - f(0, 0) <= lead / 8
        assert square <= lead and f(1, 0) - f(0, 0) - square <= TWO**43
        values = f(0, 0), 8 * (f(0, 1) - f(0, 0)) / lead, square / lead, f(1, 0) - f(0, 0) - square
        print(f"quantum A2*, {p.name:8} log2 of these coefficients:" + "".join(f"{lg(x):9.4f}" for x in values))
    row(
        "quantum A2*: term linear in c = qs W",
        lambda p: (tree_value(p, 0, QS * p.W) - tree_value(p, 0, 0)) / TWO**p.lam,
        (-41, -103, -165),
    )
    row("quantum A2*: additive slack", tree_slack, (-23, -38, -38))

    row("quantum A3, (a) at p = qs W", lambda p: inj_a(p, QS * p.W), (-4.7, -124, -236), EM_SETS)
    row("quantum A3, (b) at c = qs W", lambda p: inj_b(p, 0, QS * p.W), (-44, -106, -169), EM_SETS)
    for p in EM_SETS:
        c = QS * p.W
        assert a3_proven(p, 0, c) == min(inj_a(p, c), inj_b(p, 0, c))
        assert inj_a(p, TWO ** (mpf(2 * p.lam) / 3 - 3)) < 1
        M = ff(N, p.b_node)
        assert M >= TWO ** (2 * p.lam) * (1 - TWO**-124)
        tail = [N * binomial(TWO**p.lam, r) / M ** (r - 1) for r in (3, 4)]
        assert tail[0] < 0.167 and 2 * tail[1] < TWO**-130
        print(f"quantum A3, {p.name:8} log2 of c and of the tails:" + "".join(f"{lg(x):9.2f}" for x in [c] + tail))


def constants():
    """The constants in the proofs on A3 and on A1 from PRP security."""
    xi = TWO**-10
    assert all(((1 - xi) * N - b) ** -b <= 1.004 * N**-b for b in (2, 3, 4))
    rho = max(mpf(3) / 4, mpf(3) / 4 * N**2 / ff(N, 2))
    assert rho <= 0.7501 and sqrt(0.75) >= 0.866 and 0.866 - 1.011 * 0.7501 >= 0.107
    assert sqrt(1 + ETA) * (sqrt(1 + 5 / N) + 0.01) <= 1.011 and 25 * sqrt(1 + ETA) <= 25.1
    assert 1.011 / 0.107 <= 10 and 2 * 25.1 / 0.107 <= 2**9
    kappa, T = 1 / 50, 2300
    assert (1 + ETA) * ((1 + 5 / N) * 0.7701**2 + kappa * 0.7701) <= 0.6091
    assert (0.75 - 0.6091) / 2 >= 0.07 and 0.07 / 230000 >= 2**-23
    assert 0.75 * (1 - kappa) ** 3 >= 0.7058 and 0.096 * kappa / (6 * T) >= 2**-23
    assert 0.75 * (1 - 3 * exp(-2)) / 2 >= 0.22 and 8 * 0.6091 <= 4.9 <= 0.11 * kappa * T
    assert 0.027 * kappa >= 2**-23
    print(f"The constants in the proofs hold, with xi = 2^{lg(xi):.0f}, rho = 2^{lg(rho):.4f}, kappa = {kappa}, T = {T}.")
    print(f"50 beta / N: 2^{lg(50 / N):.1f}, 2^{lg(100 / N):.1f}", end="; ")
    print(f"sqrt(4/3 * 7/N): 2^{lg(sqrt(28 / (3 * N))):.1f}", end="; ")
    print(f"1 - e^(-1/2): {float(1 - exp(-0.5)):.3f}; 1 - e^(-1/4): {float(1 - exp(-0.25)):.3f}")


def heuristics():
    span("signatures at qs B = 2^64", lambda p: QS / p.B)
    span("loss nu qs of the tree hybrid", lambda p: p.nu * QS)
    span("loss tau qs of one level", lambda p: p.tau * QS)
    span("slack eta / n, one level", lambda p: ETA / (p.tau * QS))
    span("slack eta / n, tree", lambda p: ETA / (p.nu * QS))
    span("n^2 / (4 eta 2^lam), tree", lambda p: (p.nu * QS) ** 2 / (4 * ETA * TWO**p.lam))
    assert all(p.tau / (4 * ETA) < p.W for p in SETS)
    span("A3 with advice: S = T", lambda p: sqrt(N / p.tau))
    span("A3 with advice: T at S = 1", lambda p: N / p.tau)
    span("trade-off: bases u", lambda p: N / (QS * p.t_open))
    span("trade-off: S = T", lambda p: (TWO**p.lam * N / (QS * p.t_open)) ** (mpf(2) / 3))


def guessing():
    """The constants in the proof of the statistical bound for A5."""
    assert TWO ** (128 + max(LEVELS)) / factorial(129) < TWO**-338 * (1 - TWO**-90)
    for p in SETS:
        # The leaves of repetition 1 in each half of the tree, by the specification's Figure 5.2.
        short, n_long, halves = min(p.d), sum(d > min(p.d) for d in p.d), [0, 0]
        for j in range(2 ** p.d[1]):
            step = p.tau * j if j < 2**short else p.tau * 2**short + n_long * (j - 2**short)
            node = p.L - 1 + step + 1
            while node > 2:
                node = (node - 1) // 2
            halves[node - 1] += 1
        assert min(halves) >= 60 and p.ell >= 5 * p.lam and p.D <= 16 and p.d[1] <= 12
        print(f"{p.name:8} leaves of repetition 1 in each half of the tree: {halves}")

    def roots(inverse, depth, leaves, M, lam):
        return inverse * (leaves * M / (inverse - depth / 2 - TWO**-80) + (146 + 2 * lam) * log(2))

    values = roots(32, 16, 2**12, 128, 256), roots(16, 16, 2**12, 1, 256), roots(8, 12, 128, 1, 128)
    for value, quoted, power in zip(values, (714000, 15500, 2750), (20, 14, 12)):
        assert value < quoted < 2**power
        print(f"Roots with one correction vector: 2^{lg(value):.3f} = {float(value):.0f} < {quoted} < 2^{power}")


def main():
    print(f"{'log2, worst set at lam =':52}" + "".join(f"{lam:9}" for lam in LEVELS))
    classical()
    quantum()
    heuristics()
    constants()
    guessing()


if __name__ == "__main__":
    main()
