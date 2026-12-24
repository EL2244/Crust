"""The paper's table of concrete security in the quantum random oracle model, and its variants.

The adversary makes q quantum queries to each oracle and to the cipher, and asks for qs
signatures. A1, A2 and A5 have their values for an ideal cipher.
An entry is log2 of the largest q for which the bound is below 1/2, rounded down.
The probability that signing fails is left out.
"""

from functools import cache

from mpmath import binomial, exp, factorial, ff, mpf, sqrt

import paper
from parameters import ETA, SETS, TWO, blocks, lg, threshold

# Randomised signing of distinct messages, or of one message qs times; deterministic signing.
MODES = ("distinct", "repeated", "deterministic")


def a1_ideal(p, q, c, qs, M, deterministic, per_test):
    """A1 for an ideal cipher. The reduction tests M keys for each gate label, at per_test calls."""
    tests = 2 * M * q + (2 * q if deterministic else 0)
    quantum = q + per_test * tests
    classical = c + p.beta * (2 * M * p.n_mult + 1) * (qs + 1)
    return (64 * quantum**2 + 8 * classical) / (3 * TWO**p.lam) * (2 if p.em else 1)


def a2_ideal(p, q, c, qs):
    """A2 for an ideal cipher."""
    lam, N = p.lam, TWO**p.lam
    m = {128: 3, 192: 5, 256: 6}[lam]
    theta = lam * qs * p.B / TWO**128
    eps0 = (
        (32 * m * q**2 + 4 * m * c) / N
        + mpf("2.02") * theta * (c + qs * p.B) / N
        + 2 * qs * p.B * theta**m / factorial(m + 1)
        + qs * p.B**2 / N / TWO**128
    )
    R_squared = 9 * (qs * p.B) ** 2 * lam * q / N / TWO**128
    delta_K = TWO ** (2 * lam + 128) / factorial(lam + 1)
    return (1 + ETA) * eps0 + (1 + 1 / ETA) * R_squared + delta_K


def a3_heuristic(p, q, c):
    """The value of A3 that the table uses, for q quantum and c classical cipher calls."""
    N = TWO**p.lam
    return 8 * (q**2 * (q + c) + c**2) / N**2 + p.L / N


def a3_proven(p, q, c):
    """The smaller of the paper's two quantum bounds on A3 for an ideal cipher."""
    N, b = TWO**p.lam, p.b_node
    all_quantum = (sqrt(4.4 * p.L / N) + 3.8 * b * (q + c) ** 1.5 / N) ** 2
    mixed = 1.001 * (sqrt(1.1 * p.L + b * c) + 2 * q * sqrt(b)) ** 2 / N
    return min(all_quantum, mixed)


def a5_ideal(p):
    """A5 for an ideal cipher."""
    return TWO ** ((14 if p.em else 20) - p.lam)


def a4_prime(p, qs):
    """The statistical bound on A4' for an ideal cipher."""
    return (mpf("1.001") * p.K * p.L * qs + 1) / TWO**p.lam


def a4(p, q, c, qs, targets):
    """The quantum bound on A4 for an ideal cipher, with n_t = targets."""
    N, b = TWO**p.lam, p.b_node
    search = N / ff(TWO**128, b) * min(1, (sqrt(c + 1) + 2 * q) ** 2 / N)
    return 1 / N + p.K * qs * targets * (search + p.D / ff(TWO**128 - p.D * b, b))


@cache
def sharing(p, qs):
    """M, the most signatures that may share an IV, and delta_M, the chance that more do."""
    M = 2 if qs > TWO**40 else 1
    return M, (binomial(qs, M + 1) if qs > M else 0) * (p.K / TWO**128) ** M + TWO**-p.lam


@cache
def distinct_blocks(p, qs):
    """The factor gamma for passing from distinct to independent blocks."""
    squares = (
        (p.b_node + p.b_hi) ** 2
        + p.tau * (p.D - 1) * p.b_node**2
        + p.tau * (blocks(4 * p.lam) + p.b_stream) ** 2
    )
    return exp(qs * squares / TWO**128)


def bound(p, q, qs, mode, **options):
    """The better of the bound for this mode and, where it also applies, the deterministic one."""
    value = theorem(p, q, qs, mode, **options)
    if mode in MODES[:2]:
        value = min(value, theorem(p, q, qs, "deterministic", **options))
    return value


def theorem(
    p, q, qs, mode, prp=False, strong=False, extended=False, test_cost=1, a3=a3_heuristic,
    at_once=False, guess=None, database=False, oracles=False,
):  # fmt: skip
    """The bound of the paper's main quantum theorem, or for mode "secret" that for a secret rho.

    prp        derives A2 and A5 from single-key PRP security.
    strong     gives the bound for strong unforgeability.
    extended   uses the remark that removes kappa_S, with three more blocks in each key test.
    test_cost  charges each key test as this many evaluations of the one-way function.
    at_once    resamples for all signatures at once, which divides r2 and part of r5 by sqrt(qs).
    guess      is a value for A5 in place of the table's.
    database   charges the PRP adversary for A5 with q^2 calls for its compressed oracle.
    oracles    charges the time of 2q-wise independent functions to A1 and A2 as cipher calls.
    """
    lam, tau, N = p.lam, p.tau, TWO**p.lam
    N1, N2 = TWO ** (8 * lam + 64), TWO ** (3 * lam + 64)  # the first two challenge spaces
    M, delta_M = sharing(p, qs)
    c = (qs + 1) * p.W  # classical cipher calls of the simulated signer and the verifier
    gamma = distinct_blocks(p, qs)
    Gamma = gamma * (1 + ETA) ** p.n_h

    # A1, whose reduction also tests keys.
    per_test = test_cost * (p.beta + (3 if extended else 0))
    a1 = a1_ideal(p, q, c, qs, M, mode == "deterministic", per_test)
    calls = q
    if oracles:
        calls = q * (M * q + (tau + p.n_mult) * qs)
        a1 = max(a1, a1_ideal(p, calls, c, qs, M, False, 0))

    # A2 and A5.
    if prp:
        a2 = tau * qs * (16 * calls**2 + 2 * c + 2 * qs * p.B) / N
        a5 = gamma * ((p.D + 2) * (16 * q ** (4 if database else 2) + 2 * c) / N + TWO**-p.ell)
    else:
        a2 = a2_ideal(p, calls, c, qs)
        a5 = a5_ideal(p)
    a5 = min(1, a5) if guess is None else guess

    # Soundness for a public key that has no secret key.
    Q1 = q + (tau + 1) * (qs + 1)
    Q = Q1 + 3 * (q + 1)
    eps1 = mpf(17) / 96 * TWO ** (-lam - 3 * p.grind)
    eps_zk = (1 + TWO**-38) / N
    T = N**2 * (qs if mode == "repeated" else 1) if strong else 0
    rounds = (
        sqrt(10 * (eps1 + (2 * Q + T) / N1)) + sqrt(10 * (eps_zk + (2 * Q + T) / N2)) + sqrt(70 / N)
    )
    eps_L = (Q1 * sqrt(20 * Q / N**2) + (q + 1) * rounds) ** 2
    eps_L += a3(p, q, c) if p.em else 2 * tau / N * (sqrt(q + qs + 1) + sqrt(q * (q + 1))) ** 2
    if strong:
        eps_L += qs * (eps1 + eps_zk + T * (1 / N1 + 1 / N2))
    else:
        eps_L += 16 * (q + 1) ** 2 * qs * (1 / N1 + 1 / N2)

    # Reprogramming.
    steps = sqrt(qs) if at_once else qs
    r2 = 2 * steps * (sqrt((q + qs) * a5 / TWO**128) + sqrt((q + qs) / N1))
    r2 += 2 * steps * sqrt((q + TWO**32 * qs) / N2)
    r5 = 2 * steps * sqrt((q + 2 * p.n_mult * qs) * p.K / TWO ** (128 + lam)) + sqrt(1 / N)

    def Omega(eps, second_preimage=0):
        if extended:
            key_only = a1 + (eps + p.rho * a1) / (1 - p.rho) + 1 / N
        else:
            key_only = mpf("2.01") * (lam + 2) * ((1 + ETA) * eps + a1) / (1 - (1 + ETA) * p.rho)
        inner = (sqrt(key_only + second_preimage) + r5) ** 2
        return (sqrt(Gamma * (inner + p.n_h * a2)) + r2) ** 2

    eps_mu = 10 * (q + qs + 1) ** 3 / N**2
    forging = Omega(eps_L, a4_prime(p, qs) if strong else 0) + delta_M
    if mode == "secret":
        return eps_mu + forging + 8 * q**2 / N
    if mode == "deterministic":
        zeta = sqrt(q + 1)
    else:
        zeta = 2 * q * sqrt((qs if mode == "repeated" else 1) / N)
    return eps_mu + (sqrt(forging) + zeta * sqrt(Omega(0))) ** 2


def specification(p, q, qs, charged=True):
    """The specification's Corollary 10.54 with the same values, charging the signer or not."""
    N, tau, n_mult = TWO**p.lam, p.tau, p.n_mult
    c = (qs + 1) * p.W if charged else 0
    prp = (16 * q**2 + 2 * c) / N
    prf = (16 * q**2 + (2 * qs if charged else 0)) / N
    prg = (64 * q**2 + 8 * c) / (3 * N) * (2 if p.em else 1) + (TWO**-128 if p.beta == 2 else 0)
    Q = 7 * q + (tau + 4) * qs + 3 * tau + 26
    soundness = 10 * (tau + 1) * Q**3 / N**2 + 10 * Q**2 * (tau if p.em else tau + 7) / N
    key_only = (soundness + prg + (a3_heuristic(p, q, c) if p.em else 0)) / (1 - p.rho)
    wide = N * TWO**128
    return (
        2 * key_only
        + 2 * qs * prf
        + 6 * qs * sqrt((p.D + 1) * prp + 3 * sqrt(q) / N + q / N**2)
        + 2 * qs * (1 + tau * (p.n_h - 1)) * prp
        + 2 * qs * (2 * q + 3) ** 2 / N**2
        + 16 * n_mult * (1 / N + 1.5 * sqrt((q + n_mult * qs) / wide))
        + 2 * qs / N
        + 3 * qs * sqrt(p.lam * n_mult * q / wide)
        + 4 * p.lam * n_mult * qs**2 / wide
    )


@cache
def level(f, p, log_qs, *args, **options):
    return threshold(lambda q: f(p, q, TWO**log_qs, *args, **options), 0.5)


def columns(p, log_qs, **options):
    """The five columns of the table that belong to the paper's theorem."""
    row = [level(bound, p, log_qs, mode, **options) for mode in MODES]
    return row + [level(bound, p, log_qs, mode, prp=True, **options) for mode in MODES[1:]]


def show(row):
    return "".join(" none" if x is None else f"{int(x):5}" for x in row)


def printed_table():
    """The paper's table, by set and log2 qs. It lists the s sets of FAEST."""
    table, lam = {}, None
    for first, qs, *cells in paper.rows("qrom.tex", "q:tab"):
        lam = first or lam
        table[f"{lam}s", {"1": 0, "2^{32}": 32, "2^{64}": 64}[qs]] = cells
    return table


def sponge_calls(p):
    """An upper estimate of the mean number of Keccak-f calls for a signature at lam = 128.

    A hash of k blocks counts as 2k - 1 calls. The leaf commitments have 168 bytes a block, each
    gate label has one block, each counter has two, with p_adm from the table of derived
    parameters, and all other hashes have 256.
    """
    p_adm = {"128s": -12.39, "128f": -8.64, "EM-128s": -11.84, "EM-128f": -9.33}[p.name]
    leaves = mpf(p.L) * (2 if p.em else 3) * 16 / 168 + p.tau
    return 2 * leaves + 2 * p.n_mult + 3 * TWO**-p_adm + 2 * 256


def resampling_at_once(shown):
    """What the paper says of A5 and of the smaller terms for reprogramming."""
    print("\nlog2 qs at which the bound ends for A5 = 1, randomised and deterministic, with one")
    print("resampling for each signature and with all at once.")
    for p in SETS:
        ends = [
            threshold(lambda qs: bound(p, 1, qs, mode, at_once=at_once, guess=1), 0.5)
            for at_once in (False, True)
            for mode in ("distinct", "deterministic")
        ]
        print(f"{p.name:8}" + "".join(f"{x:7.1f}" for x in ends))
        assert [int(x) for x in ends] == [41, 40, 62, 61]
        if p.lam == 128:
            assert show(columns(p, 32, at_once=True, guess=1)[:3]) == show(columns(p, 32)[:3])
            for s in range(61):
                assert bound(p, TWO**53, TWO**s, "distinct", at_once=True, guess=1) < 0.5
            assert level(bound, p, 64, "distinct", at_once=True, guess=TWO**-8) >= 53
    print("The table with all resamplings at once; after the bar, the single-key columns with")
    print("q^2 calls charged for A5, and distinct messages with the internal oracles charged.")
    drops = []
    for p in shown:
        for s in (0, 32, 64):
            plain, sharper = columns(p, s), columns(p, s, at_once=True)
            charged = columns(p, s, database=True)[3:]
            slow = level(bound, p, s, "distinct", oracles=True)
            print(f"{p.name:8}{s:3}{show(sharper)} |{show(charged)}{show([slow])}")
            gains = [int(y) - int(x) for x, y in zip(plain, sharper) if x is not None]
            assert [x is None for x in plain] == [y is None for y in sharper]
            if p.lam == 256 and s > 0:
                assert int(sharper[3]) == {32: 105, 64: 89}[s]
                del gains[3]
            assert max(gains) <= 1
            if p.lam == 128:
                assert show(charged) == show(plain[3:])
            else:
                drops += [int(x) - int(y) for x, y in zip(plain[3:], charged)]
            if (p.lam, s) == (256, 64):
                assert (int(plain[3]), int(charged[0])) == (81, 45)
            if s == 0:
                assert 0.5 < slow / plain[0] < 0.53
            if (p.lam, s) == (128, 64):
                assert show(columns(p, s, oracles=True)) == show([None] * 5)
    assert max(drops) == 41
    steps = [lg((p.tau + p.n_mult) * TWO**64) for p in SETS if p.lam == 128]
    print(f"Steps per query of the internal oracles at lam = 128, qs = 2^64: 2^{max(steps):.1f}")
    assert all(round(x) == 72 for x in steps)


def sponge_levels(shown):
    """The quantum rows of the introduction's table for a sponge over an ideal permutation."""
    print("The fall of the levels at qs = 2^64, for the three modes and a secret rho.")
    for p in shown:
        capacity, signer = (256, TWO**79) if p.lam == 128 else (512, TWO**82)
        longest = 2 ** max(p.d) * 3 * p.lam / 8 / (200 - capacity // 8)  # blocks in a hash

        def total(q, mode):
            price = 22 * (q + signer) ** 1.5 / TWO ** (capacity // 2)
            return (sqrt(bound(p, 2 * q, TWO**64, mode)) + price) ** 2

        falls = []
        for mode in MODES + ("secret",):
            after = threshold(lambda q: total(q, mode), 0.5)
            falls.append(level(bound, p, 64, mode) - after)
            assert 2 * after + lg(longest) > p.lam / 2  # the time of the simulation
        print(f"{p.name:8}" + "".join(f"{x:8.2f}" for x in falls))
        assert all(0.99 < x < 1.2 for x in falls)


def main():
    print("Columns: set; log2 qs; the specification; distinct, repeated and deterministic with A2")
    print("and A5; repeated and deterministic with single-key PRP. After the bar: distinct without")
    print("kappa_S; the three modes at 2^10 per key test; the specification uncharged.")
    table, secret = {}, {}
    for p in SETS:
        for s in (0, 32, 64):
            ours = columns(p, s)
            variants = [level(bound, p, s, "distinct", extended=True)]
            variants += [level(bound, p, s, mode, test_cost=1024) for mode in MODES]
            variants += [level(specification, p, s, charged=False)]
            row = show([level(specification, p, s)] + ours)
            print(f"{p.name:8}{s:3}{row} |{show(variants)}")
            table[p.name, s] = row.split()
            for mode, existential in zip(MODES, ours):
                assert round(level(bound, p, s, mode, strong=True), 2) == round(existential, 2)
            secret[p.name, s] = str(int(level(bound, p, s, "secret")))
            assert secret[p.name, s] == str(int(ours[0]))
            if p.em:
                assert show(columns(p, s, a3=a3_proven)) == show(ours)
    print("With A2 and A5, strong unforgeability has the same thresholds to two decimals.")
    print("A secret constant rho has the entries of randomised signing of distinct messages.")
    print("The proven bound on A3 changes no entry of the paper's theorem.")

    print("\nK; then log2 of: gamma - 1 at qs = 2^64; delta_M at 2^32 and 2^64; the qs at which")
    print("qs W reaches 2^(lam/2).")
    for p in SETS:
        values = [distinct_blocks(p, TWO**64) - 1] + [sharing(p, TWO**s)[1] for s in (32, 64)]
        assert values[0] < TWO**-49 and max(values[1:]) < TWO**-52
        values += [TWO ** (p.lam // 2) / p.W]
        print(f"{p.name:8}{p.K:4}" + "".join(f"{lg(x):8.1f}" for x in values))

    print("\nlog2 at qs = 2^64 of: A4'; A4 unbounded for n_t = 2L and 2LD; A4 at 2^(lam/2 - 12)")
    qs = TWO**64
    for p in SETS:
        values = [a4_prime(p, qs)]
        values += [a4(p, TWO**200, 0, qs, targets) for targets in (2 * p.L, 2 * p.L * p.D)]
        values += [a4(p, TWO ** (p.lam // 2 - 12), (qs + 3) * p.W, qs, 2 * p.L)]
        print(f"{p.name:8}" + "".join(f"{lg(x):8.1f}" for x in values))
    print("\nSHAKE128 over an ideal permutation: log2 of the expected calls for a signature on a")
    print("short message, and of 22 N^(3/2) / 2^128 at N = 2^79 and N = 2^82.")
    for p in SETS:
        if p.lam == 128:
            print(f"{p.name:8}{lg(sponge_calls(p)):8.1f}")
            assert sponge_calls(p) < 2**15
    sponge = [22 * TWO ** (mpf(3) * s / 2 - 128) for s in (79, 82)]
    print(" " * 8 + "".join(f"{lg(x):8.1f}" for x in sponge))
    assert round(lg(sponge[0])) == -5 and round(lg(sponge[0] ** 2)) == -10 and sponge[1] < 1
    shown = ("128s", "192s", "256s")
    sponge_levels([p for p in SETS if p.name in shown])
    resampling_at_once([p for p in SETS if p.name in shown])
    paper.compare("q:tab", {k: v for k, v in table.items() if k[0] in shown}, printed_table())
    # The introduction lists the three modes and a secret rho, in this order, at qs = 2^64.
    summary = {mode: [table[name, 64][1 + i] for name in shown] for i, mode in enumerate(MODES)}
    summary["secret"] = [secret[name, 64] for name in shown]
    printed = [row for name, row in paper.summary().items() if not name.startswith("FAEST")]
    paper.compare("tab:summary (quantum rows)", summary, dict(zip(summary, printed, strict=True)))


if __name__ == "__main__":
    main()
