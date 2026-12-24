"""The classical budgets of notes/systems/seal-oracle-steps.md, and the gates of Lemma Q."""

from math import ceil, factorial, log2, sqrt

SECONDS = 50 * 365.25 * 86400
BLOCKS = SECONDS / 75
G = 2**15  # gates in one step, the default of tower-quantum-theorem.md at 256-bit digests

# Transactions per second, and the cap on seals per block that such a load needs
# (standard-parts-design.md, A.4: 10 seals at 100 per second, and in proportion above).
LOADS = [(1, 2), (100, 10), (50000, 5000)]

HONEST = 2**28  # steps of honest work allowed for each cell
T_SEAL = 2**42  # steps allowed for verifying one seal and extracting from it
T_WALLET = 2**31  # extraction from a value proof (sealed-cell-design.md, B.11)
T_TOWER = 2**34  # extraction from one step of the tower (the same)


def cells(rate):
    return rate * SECONDS


def seals(cap):
    """The seals of every block, and one cover for each aligned range of 2^e blocks."""
    return (cap + 2) * BLOCKS


def steps_per_second():
    """BLAKE3 compressions on a core that does two 16-lane operations a cycle at 4 GHz."""
    operations = 7 * 8 * 14 + 8  # 56 mixing steps of 6 additions, 4 xors and 4 rotations
    return 4e9 * 2 * 16 / operations


def bits_per_call():
    """Chaining value, message, final state and the wires of plane 0 (Lemma B7 of sampling-folding-encoding-lemmas.md)."""
    return 256 + 512 + 512 + 56 * (6 * 7 + 8)


def row_length():
    """Symbols of 32 bits in each of the 128 rows, at 2,560 + 2,560 slots."""
    calls = sum(128 * ceil(c / 128) for c in (1250, 2082))  # E.8, in whole tiles
    words = 2 * 2**16  # at most 2^16 per program
    return 2560 * (calls * 2**12 + words * 64) // (128 * 32)


def product(n):
    """Field multiplications for a product of polynomials: three transforms of size 2n."""
    return 3 * n * log2(2 * n)


def extraction():
    """Steps for one seal, by part. A multiplication of b-bit elements is 2 b^2 gates."""
    k = 2 ** ceil(log2(row_length()))
    n, levels, N = 16 * k, 8, 2 * k  # rate 1/16 or more, and R d <= k/2 in Lemma B3
    return {
        "walks: 9 blocks a column, 2 a node": levels * n * 11,
        "one decoding of the combined rows": 30 * product(N) * log2(N) * 2 * 128**2 / G,
        "interpolating 128 rows": 128 * 2 * product(k) * log2(k) * 2 * 32**2 / G,
        "later levels, at half that decoding": 30 * product(N) * log2(N) * 2 * 128**2 / G / 2,
    }


def lemma_q(mu, nu, a=768, n=256):
    """Gates per quantum and per classical query, for T <= 2^mu and T + C_g <= 2^nu."""
    r = mu + 2 * nu + 28
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * nu + 27))
    k = r - mu
    W = k + a + n + 1
    assert 6 * 2**nu * sqrt(1 / factorial(B) + 2.5 * 2.0 ** (mu - r)) < 2**-10
    bucket = (
        2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * W + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    )  # s_Q of Lemma 6 there
    depth = ceil(1.45 * nu)  # the log is a balanced search tree
    search = depth * (10 * a + (a + n + 2 * nu) + nu)
    return bucket + 2 * search + n, bucket + 2 * search + 3 * n


def classical(load, seal, ranks):
    """All classical steps for supply integrity: honest work and every extraction."""
    rate, cap = load
    return cells(rate) * (HONEST + T_WALLET + ranks * T_TOWER) + (seals(cap) * T_SEAL if seal else 0)


if __name__ == "__main__":
    rate = steps_per_second()
    print(
        f"A core makes at most 2^{log2(rate):.1f} compressions a second,",
        f"so 2^28 steps are {HONEST / rate:.1f} core-seconds",
    )

    print(f"\nCommitted bits per BLAKE3 call: {bits_per_call()}, at most 2^12")
    print(f"Row length of the largest format: 2^{log2(row_length()):.1f}")
    parts = extraction()
    for name, steps in parts.items():
        print(f"  {name:38} 2^{log2(steps):.1f}")
    total = sum(parts.values())
    assert total <= T_SEAL
    print(f"  {'one seal, in all':38} 2^{log2(total):.1f}")

    print("\nlog2 of: cells, honest steps, seals, t, all classical steps (seal; tower)")
    for load in LOADS:
        n, s = cells(load[0]), seals(load[1])
        row = [n, n * HONEST, s, s * total, classical(load, True, 0), classical(load, False, 18)]
        print(f"  {load[0]:6} per second: " + "  ".join(f"{log2(x):.1f}" for x in row))

    print("\nLemma Q at T = 2^64: gates per quantum and per classical query, and steps")
    for nu in (64, 68, 74):
        c1, c2 = lemma_q(64, max(nu, 64) + (nu == 64))
        print(f"  C_g = 2^{nu}: c1 = 2^{log2(c1):.1f}, c2 = 2^{log2(c2):.1f},", f"or 2^{log2(c2 / G):.1f} steps")
