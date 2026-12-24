"""The list bound (Theorem 1, Lemma 3) and the round errors (Theorem 7), in exact arithmetic."""

from fractions import Fraction as Fr
from itertools import accumulate
from math import isqrt, log2

Q = 2**128  # the challenge field F
FOLD = 4  # m, evaluations per position
M = 2**20  # the bound on unexplained survivors in Lemma 4


def lg(x):
    x = Fr(x)
    return log2(x.numerator) - log2(x.denominator)


def by_degree(caps, l):
    """Entry d counts the exponent vectors b <= caps with |b| = d, for d <= l."""
    p = [1] + [0] * l
    for c in caps:
        pre = list(accumulate([0] + p))
        p = [pre[i + 1] - pre[max(0, i - c)] for i in range(l + 1)]
    return p


def by_known_degree(caps, l, j):
    """Entry d counts the b in B with |b|_j = d."""
    inside = [c for i, c in enumerate(caps) if 0 <= i + j < FOLD]
    outside = [c for i, c in enumerate(caps) if not 0 <= i + j < FOLD]
    known, rest = by_degree(inside, l), list(accumulate(by_degree(outside, l)))
    return [known[d] * rest[l - d] for d in range(l + 1)]


def list_threshold(N, k, caps, l):
    """Choose multiplicities greedily, check Theorem 1, and return (A, mu, mon, con)."""
    s, eta, delta = len(caps), 32 - (N - 1).bit_length(), (k - 1) * l
    windows = sorted(sorted(range(1 - s, FOLD), key=lambda j: (abs(2 * j - FOLD + s), j))[:eta])
    mon = sum(n * (delta - (k - 1) * d + 1) for d, n in enumerate(by_degree(caps, l)))
    known = {j: by_known_degree(caps, l, j) for j in windows}
    # Raising mu_j from d to d + 1 costs one condition for each b with |b|_j <= d.
    steps = sorted((c, j) for j in windows for c in accumulate(known[j]))
    budget, mu = (mon - 1) // N, {j: 0 for j in windows}
    for c, j in steps:
        if c > budget:
            break
        budget -= c
        mu[j] += 1
    con = sum(n * (mu[j] - d) for j in windows for d, n in enumerate(known[j][: mu[j]]))
    assert mon > N * con and delta < 2**32 - 1 and l < 2**32
    assert FOLD <= eta and windows[-1] - windows[0] < eta
    return delta // sum(mu.values()) + 1, mu, mon, con


def johnson(n, a, nu):
    assert a <= n and a * a > n * nu
    return Fr(n * (a - nu), a * a - n * nu)


def list_size(N, k, A, s, l):
    """The last bound of Lemma 3 for 32 rows, at a good n_1; None if no n_1 fits."""
    nu = (k - 1) // FOLD
    lo, hi = max(isqrt(N * nu) + 1, A), min((A * A - 1) // nu, N)
    if hi - lo < 200:
        return None
    n1 = min((lo + (hi - lo) * i // 200 for i in range(1, 200)), key=lambda n: johnson(N, n, nu) * johnson(n, A, nu))
    return n1, johnson(N, n1, nu) * (1 + 32 * l * 2 ** (32 * (s - 1)) * johnson(n1, A, nu))


def pin_error(N, L, e, D, p, sigma):
    """epsilon_pin of Lemma 4."""
    return p**sigma * ((Q * L) ** (D + 2) / ((M - D) ** (D + 1) * (M - Fr(D * N, e))) + L * L / 2)


def slack(N):
    return -(-3 * N // 2**19)


def pin_rounds(N, k, L, sigmas):
    """The errors of the pins in phases 1, 2 and 3, for sigmas = (sigma_0, sigma_1, sigma_2)."""
    e, kp = slack(N), 1 << (k - 1).bit_length()
    return (
        pin_error(N, L, e, 3, Fr(2 * kp, Q), sigmas[1]),
        pin_error(N, L, e, 1, Fr(kp, Q), sigmas[2]),
        L * L / 2 * Fr(3 * kp, Q) ** sigmas[0],
    )


def rejection_bits(t, h0):
    """The grinding that Lemma 12 supplies, at the largest c; returns (c, bits)."""
    c = (2**32 // 3**h0).bit_length() - 1
    return c, t * log2(2**32 / (2**c * 3**h0))


def open_tree(t, h0):
    """Hash calls to open one tree: two per leaf, h0 per path, and the join of the strata."""
    return t * (2 + h0) + t // 2


def report(name, t, h0, k, caps, l, sigmas, zeros):
    N, e, nu = t * 3**h0, slack(t * 3**h0), (k - 1) // FOLD
    A, mu, mon, con = list_threshold(N, k, caps, l)
    n1, L = list_size(N, k, A, len(caps), l)
    assert A - e > nu and M > Fr(3 * N, e)
    bits, (c, rej) = log2(N / (A + 2 * e)), rejection_bits(t, h0)
    print(
        f"{name}: N = {t}*3^{h0} = {N}, k = {k}, kappa = {(k - 1).bit_length()}, s = {len(caps)},"
        f" l = {l}, caps = {caps}"
    )
    print(f"  multiplicities {mu}, sum {sum(mu.values())}; Delta = {(k - 1) * l}")
    print(f"  mon = {mon} > N*con = {N * con}")
    print(f"  A0 = {A}, e = {e}, nu = {nu}, n1 = {n1}, log2 L = {lg(L):.2f}")
    print(
        f"  inverse rate {log2(N * FOLD / k):.2f} bits; per query {bits:.3f} bits,"
        f" {log2(N * FOLD / k) / 2:.2f} at the Johnson radius"
    )
    pins = ", ".join(f"{-lg(x):.1f}" for x in pin_rounds(N, k, L, sigmas))
    print(f"  pins (sigma_0, sigma_1, sigma_2) = {sigmas}: rounds of phases 1, 2, 3 at {pins} bits")
    print(f"  challenges y: {-lg((M + Fr(3 * N, e) + 6) / Q):.2f} and {-lg((M + Fr(N, e) + 2) / Q):.2f} bits")
    print(
        f"  query round: {t * bits:.2f} + {rej + zeros:.2f} of grinding"
        f" ({rej:.2f} by rejection at c = {c}, {zeros} zero bits) = {t * bits + rej + zeros:.2f} bits"
    )
    print(
        f"  claims from phases 1 to 3: {sigmas[2] + 1 + FOLD * t};"
        f" sampling decider: {int(128 / log2(N / A)) + 1} positions;"
        f" calls to open one tree: {open_tree(t, h0)}"
    )
