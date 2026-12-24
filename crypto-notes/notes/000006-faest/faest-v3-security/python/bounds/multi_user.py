"""The numbers in the paper's discussion of multi-user security and multi-target search."""

from mpmath import binomial, ceil, e, factorial, mpf

from parameters import ETA, SETS, TWO, lg, threshold
from rom import bound


def signatures(p, a):
    """The number of signatures that the attack of the oracle separation asks for."""
    g = (p.b_leaf - 1).bit_length()
    return -(-(2 ** (a + g)) // p.tau)


def queries(p, a):
    """The oracle queries of that attack."""
    return 2 ** (p.lam - a) + p.tau * signatures(p, a) + 2 * p.W


def separation(p):
    """The largest a that the oracle separation allows, and its number of signatures."""
    for a in reversed(range(20, p.lam)):
        qs = signatures(p, a)
        if qs <= 2**64 and (p.tau + p.W) * qs + 2 * p.W <= 2 ** (p.lam - a):
            return a, qs


def forced_loss(p, a, T):
    """The loss forced on a bound whose PRP distinguishers make T oracle queries."""
    return 0.6 * TWO**p.lam / (T + min(T, 2 ** (p.lam - a)) / TWO)


def no_counter():
    """The chance that none of 2^32 counters is admissible, with p_adm >= 2^-17.1."""
    return (1 - TWO**-17.1) ** 2**32


def attack_error(p, a, qs):
    """The term eps' in the attack's success probability."""
    N = TWO**p.lam
    theta = p.lam * qs * p.B_star / TWO**128
    tree = (1 + TWO**-48) * qs * p.B_star * theta / N + N**2 * TWO**128 / factorial(p.lam + 1)
    fails = no_counter() + (qs + 1) / N**2
    return tree + (qs + 1) * fails + 2 * p.tau * qs / N / TWO**a


def repetitions(p, K):
    """The least d for which, at qs = 2^64, a block reaches d + 1 users with chance <= 2^-lam."""
    d = 1
    while binomial(TWO**64, d + 1) * p.B * (K * p.B / TWO**128) ** d > TWO**-p.lam:
        d += 1
    return d


def stale_calls(lam, Lambda):
    """The least u for which more than u stale calls have chance <= 2^-lam."""
    u = 0
    while (e * Lambda / (u + 1)) ** (u + 1) > TWO**-lam:
        u += 1
    return u


def random_iv_levels(p):
    """The levels from A0 and A2 with random IVs, at qs = 2^64 and with no repeated message:
    by the first claim of the comparison, and by its general form."""
    qs, N = TWO**64, TWO**p.lam

    def first(t):
        return bound(p, t, qs, "A0", "A2") + (1 + ETA) ** p.n_h * p.n_h * (t + 1) / TWO**128

    def general(t):
        u = max(ceil(2 * e * (t + 1) / TWO**128), p.lam) - 1
        single_key = u * p.tau * (t + qs * p.W + qs * p.B) / N + 1 / N
        return bound(p, t, qs, "A0", "A2") + (1 + ETA) ** (p.n_h + 1) * p.n_h * single_key

    return threshold(first, 1, start=64), threshold(general, 1, start=64)


def main():
    print("The oracle separation, in log2: signatures; the loss that it forces; its distance from")
    print("the loss nu * qs of the hybrid argument; for lam = 128, the loss forced at qs = 2^64.")
    for p in SETS:
        a, qs = separation(p)
        loss = forced_loss(p, a, 2 * 2 ** (p.lam - a))
        values = [qs, loss, p.nu * qs / loss]
        if p.lam == 128:
            values.append(forced_loss(p, 64, 2**64 * (1 + p.tau + p.W) + 2 * p.W))
        print(f"{p.name:8} a = {a}" + "".join(f"{lg(x):7.1f}" for x in values))

    largest = max(lg(attack_error(p, 1, TWO**64)) for p in SETS)
    print(f"The term eps' is at most 2^{largest:.1f}.")
    assert largest < -50

    print("\nFor lam = 128, in log2: the attacker's oracle queries at that a; then, at a = 64, its")
    print("queries, its signatures and the signer's cipher calls.")
    for p in SETS:
        if p.lam == 128:
            qs = signatures(p, 64)
            values = [queries(p, separation(p)[0]), queries(p, 64), qs, qs * p.W]
            print(f"{p.name:8}" + "".join(f"{lg(x):7.1f}" for x in values))

    print("\nThe d that suffices for A2, and for A2 with random IVs.")
    for p in SETS:
        print(f"{p.name:8}{repetitions(p, p.lam):3}{repetitions(p, 1):3}")

    print("\nThe u that suffices for q4 = 2^96.")
    for lam in (192, 256):
        print(f"lam = {lam}: {stale_calls(lam, TWO**-32)}")

    print("\nThe level from A0 and A2 with random IVs: by the first claim, by the general form.")
    for p in SETS:
        first, general = random_iv_levels(p)
        print(f"{p.name:8}{first:7.1f}{general:7.1f}")
        if p.lam == 128:
            assert 121.6 <= round(first, 1) <= 121.8
        else:
            assert round(first) == 124 and abs(general - {192: 155, 256: 186}[p.lam]) < 0.6

    print("\nKnown output blocks of hidden keys in a signature. Then, in log2: signatures until")
    print("two share an input; at qs = 2^64, bounds on the expected coinciding pairs and triples;")
    print("the total of signatures at which the bound on triples reaches 1.")
    for p in SETS:
        known = p.t_open * (p.lam // 128) + (p.tau * p.b_leaf if p.em else 0)
        hidden = TWO**64 * ((p.t_open + p.tau) * p.b_node + 1 + p.tau * (p.b_leaf + p.b_stream))
        values = [TWO**64.5 / known, hidden**2 / TWO**129, hidden**3 / 6 / TWO**256]
        values.append(TWO**64 / values[2] ** (1 / mpf(3)))
        assert values[3] > TWO**75
        print(f"{p.name:8}{known:5}" + "".join(f"{lg(x):7.1f}" for x in values))


if __name__ == "__main__":
    main()
