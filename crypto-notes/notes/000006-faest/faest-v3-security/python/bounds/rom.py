"""The paper's table of concrete security in the random oracle model.

The adversary makes t queries to each oracle and to the cipher, and asks for qs signatures.
Each assumption is given its value for an ideal cipher. Terms with denominator 2^ell or
2^(3 lam + 64) or larger, the probability that signing fails, and factors within 2^-38 of 1
are left out.
"""

from mpmath import binomial, exp, factorial, log, mpf, quad

import paper
from parameters import ETA, SETS, TWO, blocks, lg, threshold

VOID = mpf(2)  # any value above 1


def bound(p, t, qs, key, hiding):
    """The bound on the forging probability.

    key is "A0" (one-wayness) or "A1" (pseudorandom public key).
    hiding is "A2*" (the whole tree), "A2" (multi-user) or "PRP" (single key).
    """
    N = TWO**p.lam
    q0, q1, q20, q = t + qs + 1, t + (p.tau + 1) * (qs + 1), t + qs + 1, t + 1
    calls = t + qs * p.W  # cipher calls, with those of the simulated signer

    soundness = 8 * q / N + q * TWO ** (-p.lam - 3 * p.grind - 2) + (q1**2 / 2 + q1 * q) / N**2
    if p.em:
        ambiguity = 1.01 * (p.b_node * calls**2 / 2 / N**2 + p.L / N)
    else:
        ambiguity = p.tau * min(q0, TWO**128) / 2 / N
    bad = p.lam * p.n_mult * qs**2 / N / TWO**129 + 1 / N + q20**2 / 2 / N**2

    if hiding == "A2*":
        hybrid = (mpf("2.0001") * t + qs * ((1 if p.em else 2) * p.L + 1)) / N
    elif hiding == "A2":
        hybrid = p.n_h * (mpf("2.0001") * calls + 2**30) / N
    else:
        hybrid = p.n_h * p.tau * qs * calls / N
    Gamma = (1 + ETA) ** (1 if hiding == "A2*" else p.n_h)

    # The reductions also evaluate the one-way function on candidate keys.
    q5 = t + p.n_mult * (qs + 1)
    tests = calls + t + (7 * q5 + 1 if key == "A0" else 6 * q5)
    if tests >= N:
        return VOID

    if key == "A1":
        prg = 5 * tests / (3 * (N - tests)) if p.em else 4 * tests / (3 * N)
        key_only = ((1 + ETA) * (soundness + ambiguity) + prg) / (1 - (1 + ETA) * p.rho)
    else:
        keys = 3 * N / 4
        if p.em:
            hit = 5 * tests / (3 * (N - tests))
            if 2 * tests < keys:
                hit = min(hit, tests / (keys - 2 * tests))
            one_way = hit + tests / (N - tests)
        else:
            one_way = tests * (1 / keys + 1 / TWO ** (128 * p.beta))
        key_only = one_way + soundness + ambiguity + q * TWO ** (-p.lam - 4 * p.grind)
    return Gamma * (key_only + hybrid + bad)


def strong_bound(p, t, qs, key, hiding):
    """An upper bound for strong forgery, with the value of A4 for an ideal cipher."""
    N, h = TWO**p.lam, p.b_node
    q0, q1 = t + qs + 2, t + (p.tau + 1) * (qs + 2)
    calls = t + (qs + 1) * p.W + 2 * p.L * h * qs + h
    extra = 1 / N + small_terms(p, qs)[4] * calls / N  # A4
    extra += q1**2 / 2 / N**2 + 5 * (qs + 1) / N  # collisions, and the larger query counts
    if not p.em:
        extra += p.tau * min(q0, p.lam * qs) / 2 / N + 1 / N**2
    return bound(p, t, qs, key, hiding) + (1 + ETA) ** p.n_h * extra


def level(p, log_qs, key, hiding):
    """log2 of the largest t >= qs for which the bound is below 1."""
    value = threshold(lambda t: bound(p, t, TWO**log_qs, key, hiding), 1, start=log_qs)
    return "void" if value is None else f"{value:.1f}"


def level_for_any_qs(p, key, hiding):
    """The level, which with a multi-user assumption is the same for qs = 1, 2^32 and 2^64."""
    (value,) = {level(p, log_qs, key, hiding) for log_qs in (0, 32, 64)}
    return value


def constraints(p):
    """The number C of constraints, from the specification's Table 3.3."""
    rounds, words = p.lam // 32 + 6, p.lam // 32 if p.em else 4
    key_boxes = 0 if p.em else 56 - p.lam // 8 + 28 * (p.lam // 256)
    return p.ell + 2 * key_boxes + p.beta * 2 * words * rounds + 1


def check_lengths(p):
    """The conditions on lengths in the theorems."""
    assert all((2 if p.em else 3) * 2**d != 2 * p.tau for d in p.d)
    assert p.ell + 6 <= 2**12 and constraints(p) <= 2**13 and p.L + p.tau < 2**31 and p.grind >= 6


def log_gamma(p, qs):
    """The logarithm of the factor gamma in the simulation lemma."""
    squares = (
        (p.b_node + p.b_hi) ** 2
        + p.tau * (p.D - 1) * p.b_node**2
        + p.tau * (blocks(4 * p.lam) + p.b_stream) ** 2
    )
    return qs * squares / TWO**128


def small_terms(p, qs):
    """ln gamma, round 1 over 2^(-lam - 3 grind), fat, mult, and the coefficient in A4's bound."""
    N, h = TWO**p.lam, p.b_node
    round_1 = (1 + TWO**-4) / N**4 * binomial(TWO ** (p.lam - p.grind), 3)
    return [
        log_gamma(p, qs),
        round_1 * TWO ** (p.lam + 3 * p.grind),
        N**2 * TWO**128 / factorial(p.lam + 1),
        binomial(qs, 7) * (p.lam / TWO**128) ** 6,
        4 * p.L * qs * (h * p.lam + 4) / TWO**128 + 8 * p.L * qs / N,
    ]


def key_search():
    """The expected number of cipher calls that find a key, in units of 2^lam.

    Each entry integrates the chance that the first s 2^lam calls find nothing.
    """
    keys = mpf(3) / 4
    return {
        # The signer's key is uniform in K, and every other key is valid with chance 2^-lam.
        "lam = 128, 256 and EM": quad(lambda s: (1 - s / keys) * exp(-s), [0, keys]),
        "FAEST-192": quad(lambda s: 1 - s / keys, [0, keys]),
        # Each call rules out a second key. With u = 1 - s, u (3/4 + ln u) 2^lam keys are left.
        "EM with memory": quad(lambda u: u * (1 + log(u) / keys), [exp(-keys), 1]),
        "two hidden keys": quad(lambda s: (1 - s) ** 2, [0, 1]),
    }


def main():
    print("set      A0,A2*  A0,A2 A1,A2*  A0 and PRP at qs = 1, 2^32, 2^64")
    table = {}
    for p in SETS:
        row = [level_for_any_qs(p, *a) for a in (("A0", "A2*"), ("A0", "A2"), ("A1", "A2*"))]
        row += [level(p, log_qs, "A0", "PRP") for log_qs in (0, 32, 64)]
        table[p.name] = row
        print(f"{p.name:8}" + "".join(f"{x:>7}" for x in row))

    print("\nset       A1,A2   log2 of the bound at t = qs = 2^64: A0,A2* and A0,A2")
    for p in SETS:
        floors = [lg(bound(p, TWO**64, TWO**64, "A0", hiding)) for hiding in ("A2*", "A2")]
        print(f"{p.name:8}{level_for_any_qs(p, 'A1', 'A2'):>7}{floors[0]:9.1f}{floors[1]:8.1f}")

    print("\nlog2 at qs = 2^64 of: ln gamma; the term of round 1 over q21 2^(-lam - 3 grind);")
    print("the bounds on fat and mult; the coefficient of P / 2^lam in the bound on A4")
    for p in SETS:
        values = [lg(x) for x in small_terms(p, TWO**64)]
        print(f"{p.name:8}" + "".join(f"{x:9.1f}" for x in values))
        assert all(x < limit for x, limit in zip(values, (-49, -2, -2 * p.lam, -272, -36)))
        check_lengths(p)
    print("The conditions on lengths hold for all sets, with C =", *map(constraints, SETS))

    for p in SETS:
        for key, hiding in (("A0", "A2*"), ("A0", "A2"), ("A1", "A2*"), ("A0", "PRP")):
            for s in (0, 32, 64):
                weak, strong = (
                    threshold(lambda t: f(p, t, TWO**s, key, hiding), 1, start=s)
                    for f in (bound, strong_bound)
                )
                assert strong is weak is None or weak - strong < 0.01
    print("Strong unforgeability has the same levels to within 0.01.")

    print("\nlam - log2(n_h tau); log2 of n_h tau / nu; message binding in bits, classical and")
    print("quantum; log2 of the term for a sponge at the level from A0 and A2*.")
    binding = {128: (68, 70), 192: (100, 103), 256: (132, 134)}
    derived = paper.by_set("checks.tex", "tab:params")
    for p in SETS:
        capacity = 256 if p.lam == 128 else 512
        values = [
            p.lam - lg(p.n_h * p.tau),
            lg(mpf(p.n_h * p.tau) / p.nu),
            (p.lam - float(derived[p.name][-1])) / 2,
            (p.lam - lg(10)) / 3,
            2 * float(table[p.name][0]) - capacity - 1,
        ]
        print(f"{p.name:8}" + "".join(f"{x:8.1f}" for x in values))
        assert abs(values[0] - float(table[p.name][3])) < 0.5 and 0.4 < values[1] < 0.7
        assert binding[p.lam][0] <= round(values[2]) <= binding[p.lam][1]
        assert round(values[3] - p.lam / 3) == -1 and round(values[4]) <= -11
    assert len({row[-3] for row in derived.values()}) == 12  # the lengths of signatures differ
    print(f"The term for a sponge at 2^79 calls and capacity 256: 2^{2 * 79 - 257}")

    print("\nlog2 of the expected cost of key search, less lam")
    for name, cost in key_search().items():
        print(f"{name:22}{lg(cost):6.2f}")
    paper.compare("tab:ours", table, paper.by_set("rom.tex", "tab:ours"))
    summary = {
        name: [table[f"{prefix}{lam}s"][0] for lam in (128, 192, 256)]
        for name, prefix in (("FAEST", ""), ("FAEST-EM", "EM-"))
    }
    printed = {name: row for name, row in paper.summary().items() if name.startswith("FAEST")}
    paper.compare("tab:summary (classical rows)", summary, printed)


if __name__ == "__main__":
    main()
