# Round-by-round errors of the prototype's parameters, by Theorem A of notes/short-proofs/round-knowledge-soundness.md,
# with the bound B from part 1 of the theorem in notes/short-proofs/johnson-correlated-agreement.md.
# Each line gives -log2 of the error before grinding, the bits of grinding in the source, and their sum.
from math import comb, isqrt, log2, ceil, sqrt

p = 2**31 - 2**24 + 1
q = p**5


def bad(n, D, A, l):
    """The least bound on bad challenges over a scan of certificates (m, B, H), for l + 1 words."""
    best = None
    m = 1
    while m < 4000:
        c = m * A
        for B in {(c - 1) // D, max(1, (c - 1) // D - isqrt((c - 1) // D) // 4)}:
            s0 = (B + 1) * c - D * B * (B + 1) // 2
            s1 = c * B * (B + 1) // 2 - D * B * (B + 1) * (2 * B + 1) // 6
            e0, e1 = n * m * (m + 1) // 2, n * (m - 1) * m * (m + 1) // 6
            if s0 > e0:
                H = max(l * B, l * (m - 1), l * (s1 - e1) // (s0 - e0))
                assert (H + 1) * s0 - l * s1 > (H + 1) * e0 - l * e1
                E = (2 * B - 1) * H + -(-(n - D) * (l * B + H * (1 + 4 * D * B)) // (A - D)) + l * (n - D - 1) * B
                best = E if best is None else min(best, E)
        m += 1 + m // 50
    return best


def lists(a, rho):
    return int((a - rho) / (a * a - rho))


def show(name, rounds):
    print(name)
    for what, error, grind in rounds:
        print(f"  {what:34s} {-log2(error):6.1f} + {grind:2d} = {grind - log2(error):6.1f}")
    assert all(grind - log2(error) >= 128 for _, error, grind in rounds)


def U(logn, opened, width, terms, constraints, degree, a=0.2655):
    N, rho, t = 2**logn, 1 / 16, 56
    n, L = 16 * N, lists(a, rho)
    B = lambda nu, l: bad(nu, nu // 16, ceil(a * nu), l)
    show(
        f"U, 2^{logn} rows, {opened} opened values, agreement {a}, lists of {L}",
        [
            ("lambda, beta", L * (width + 2) * terms * N / q, 2),
            ("alpha", L * (constraints - 1) / q, 0),
            ("z", L * degree * N / q, 0),
            ("gamma", B(n, opened - 1) / q, 15),
            ("first fold", B(n // 16, 16) / q, 6),
            ("second fold", B(n // 256, 16) / q, 6),
            ("queries", (a + 1 / p) ** t, 21),
        ],
    )


def whir(m, claims):
    K, rates, t, a, fold, grind = 7, [3, 5, 7], [80, 47, 33], [0.378, 0.191, 0.095], 4, 16
    rounds, i, left = [], 0, m - K
    while True:
        n, L = 2 ** (left + rates[i]), lists(a[i], 2.0 ** -rates[i])
        if i == 0:
            rounds.append(("gamma", L * (claims + 2) / q, 0))
        else:
            rounds.append((f"first sample of oracle {i}", 2 ** (left + 4) * comb(L, 2) / q, 0))
            rounds.append(
                (f"queries to oracle {i - 1}", (a[i - 1] + 1 / p) ** t[i - 1] + L * (t[i - 1] + 2) / q, grind)
            )
        rounds.append((f"a fold of oracle {i}", (bad(n, 2**left, ceil(a[i] * n), 1) + 2 * L) / q, fold))
        if left <= 8:
            return rounds + [(f"queries to oracle {i}", (a[i] + 1 / p) ** t[i], grind)]
        i, left = i + 1, left - 4


def M(logn, m, claims, width, constraints, degree):
    L = lists(0.378, 1 / 8)
    show(
        f"M, 2^{logn} rows, 2^{m} cells, lists of {L}",
        [
            ("lookup challenges", L * 13 * 2**logn * width / q, 0),
            ("a round of GKR", 3 * L / q, 0),
            ("alpha, alpha', eta", L * (constraints + 4) / q, 0),
            ("a round of the zerocheck", L * (degree + 1) / q, 0),
        ]
        + whir(m, claims),
    )
    show(f"  the key's oracle", whir(logn + 5, 19))


U(14, 11 + 2 * 286 + 2 * 40 + 10, 6, 13, 265, 3)
U(14, 13 + 2 * 297 + 2 * 30 + 20, 12, 38, 278, 5)
U(15, 13 + 2 * 297 + 2 * 30 + 20, 12, 38, 278, 5)
M(13, 22, 280, 6, 255, 3)
M(13, 22, 358, 11, 255, 4)
M(14, 23, 358, 11, 255, 4)
