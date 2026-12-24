"""The sums of Section 7 and the figures around them. Needs mpmath.

Every term comes from an ideal model and is taken at the same number c of classical calls.
A sum is a pair (a, l) that stands for a c^2 p + l c, with p = 2^-256.
"""

from mpmath import mp, mpf, log, sqrt, binomial, ln, floor

mp.dps = 40


def e(k):
    return mpf(2) ** (-k)


def add(*sums):
    return sum(s[0] for s in sums), sum(s[1] for s in sums)


def times(m, s):
    return m * s[0], m * s[1]


def bits(s, target=1):
    """log2 of the c at which the sum reaches the target."""
    a, l = s[0] * e(256), s[1]
    return log((-l + sqrt(l * l + 4 * a * target)) / (2 * a), 2)


def round_errors():
    """Lemma 1, with the parameters of tower-inner-protocols and pruned-epoch-nonspend."""
    print("Round errors in bits (Lemma 1)")
    # Wallet proofs: n points, dimension k, w rows, multipliers of degree r, agreement A, g bits of grinding,
    # 25 queries. The three rounds draw the multipliers' seeds, the evaluation challenge and the query points.
    for name, (n, k, w, r, A, g) in dict(
        V=(51200, 1296, 644, 176, 1878, 13), S=(51200, 1392, 596, 186, 1985, 15)
    ).items():
        assert A >= k + 3 * r
        seeds = (mpf(w) / 2**64) ** (r + 1) * binomial(n, k + 2 * r + 1) / binomial(A - r - 1, k + r)
        challenge = (k // 16 + r - 1) * e(141)
        points = ((mpf(max(A, k + 127 + r) - 1) / n) ** 25 + 25 * e(128)) * e(g)
        print(
            "  %s: seeds %.2f, challenge %.2f, points %.2f"
            % (name, -log(seeds, 2), -log(challenge, 2), -log(points, 2))
        )
    # History proof, for each of its three codes: n points, dimension k, t queries, g bits of grinding, agreement a.
    # The list size is the Johnson bound on the number of codewords that fit. The round of points pays for the next
    # code's list and its m merged claims (Theorem 1 of folded-tower-openings).
    for n, k, t, g, a, next_list, m in (
        (1441792, 26624, 44, 20, 215521, 93, 45),
        (524288, 2048, 32, 16, 35508, 152, 33),
        (196608, 128, 24, 18, 5666, 1, 25),
    ):
        points = ((mpf(a - 1) / n) ** t + next_list * m * e(192)) * e(g)
        print("  history: list %d, points %.2f" % (n * (a - k + 1) // (a * a - n * (k - 1)), -log(points, 2)))
    print("  history: 33 assignments joined %.2f" % -log(33 * e(192 - 31), 2))


# The loss lambda_i of each level: c (rho_i + nu_i + p) + c^2 p / 2. The block proof has nu = 0.
BLOCK = (0.5, e(132) + e(256))
BATCH = (0.5, e(132) + e(248) + e(256))
WALLET = (0.5, e(132) + e(264) + e(256))
HISTORY = (0.5, e(140) + e(204) + e(256))
# A collision or a zero preimage of one 256-bit hash.
HASH = (0.5, e(256))


# Forgery per call on random functions, for 2^30 accounts and devices and 2^64 signatures per key
# (stateless-hash-signer, Theorem B and Lemma 7(b)): eps_2 + eps_1 + eps_0, the last for seeds of the given length.
def forgery(seed_bits):
    return e(127) + e(137.8) + e(192) + 2**30 * e(seed_bits)


# Forgery for one key at generic values: 11.409 from Theorem A ("bracket" in
# signing/stateless-hash-signer/figures.out), and one PRF term each for Psi_3, Psi_4 and cSHAKE256.
ONE_KEY = (11.409 + 3) * e(128)
Z = 14 * 2**40  # 2^39 honest hashes on each side, fourteen kinds of key

ROW1 = add(BLOCK, BATCH, WALLET, HISTORY, HASH, HASH)
ROW2 = add(ROW1, HASH)
ROW3 = add(BLOCK, BATCH, WALLET, HASH)
ROW8 = times(2, ROW3)
ROWS = [
    ("inflation", ROW1),
    ("repeat, respend, twins", ROW2),
    ("preemption, false display", ROW3),
    ("theft", add(ROW3, (0, forgery(256)))),
    ("false value", add(ROW2, (0, forgery(256)))),
    ("false value, generic values, one key", add(ROW2, (0.5, ONE_KEY))),
    ("the same, any of 2^30 keys", add(ROW2, (0.5, ONE_KEY * 2**30))),
    ("privacy, proof terms only", ROW8),
    ("privacy with the PRF terms", add(ROW8, (0, 6 * Z * e(128)))),
]


def table():
    print("The table of Section 7: bits where the sum reaches 1, and 2^-20")
    for i, (name, s) in enumerate(ROWS, 1):
        print("  row %d, %s: %.2f, %.2f" % (i, name, bits(s), bits(s, e(20))))
    print("  row 5 without the SHA-256 term: %.2f" % bits(add(ROW1, (0, forgery(256)))))
    print("  one generic collision: %.2f" % bits((0.5, 0)))


def strength_of_heuristics():
    """Row 1 against one birthday search, which succeeds with probability 1 - exp(-c^2 p / 2)."""

    def gap(target):
        return log(sqrt(-2 * ln(1 - target)), 2) + 128 - bits(ROW1, target)

    print("Gap from row 1 to a birthday search: %.2f at 1/2, %.2f at 2^-20" % (gap(mpf(1) / 2), gap(e(20))))


def several_sets(m):
    """Proposition 2: with m sets of circuit files, the three lower levels count m times in row 1."""
    s = add(BLOCK, times(m, add(BATCH, WALLET, HISTORY)), HASH, HASH)
    print(
        "%d sets of circuit files cost %.2f bits where row 1 reaches 1, and %.2f at 2^-20"
        % (m, bits(ROW1) - bits(s), bits(ROW1, e(20)) - bits(s, e(20)))
    )


def signer():
    print(
        "Forgery per call: 2^-%.3f with 256-bit seeds, 2^-%s with 128-bit seeds (rounded down)"
        % (-log(forgery(256), 2), floor(-log(forgery(128), 2) * 100) / 100)
    )


def privacy():
    """Section 6."""
    # Theorem 14 of masked-proof-hiding, for u attempts, c calls and n columns.
    p, d, u, n, c = e(256), e(384), mpf(2) ** 40, 51200, mpf(2) ** 128
    zeta = (c + u) * u * p + sqrt(2 * u * n * d) + 5 * (c + 2 * u) * u * d + u * e(264)
    print("Distance to the simulator, u = 2^40, c = 2^128: 2^%.2f" % log(zeta, 2))
    # With a random oracle in place of the PRFs, Corollary 3 of hash-signature-ledger has the bound 2QZp.
    print("Random-oracle bound 2QZp, Z = 2^40, reaches 1 at log2 Q = %.0f" % -log(2 * 2**40 * p, 2))


if __name__ == "__main__":
    round_errors()
    table()
    strength_of_heuristics()
    several_sets(5)
    signer()
    privacy()
