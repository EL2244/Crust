"""The paper's table of the bounds that the specification prints.

Every query count is t and every primitive has its generic advantage. The reductions' own
work is not charged. An entry has a star (a dagger in the paper) if it becomes void when the
qs * W classical cipher calls of the simulated signer are charged.
"""

from mpmath import binomial, mpf

import paper
from parameters import SETS, TWO, lg, threshold


def equal_blocks(p):
    """The advantage of the test y0 = y1 against a public key of two AES blocks."""
    return TWO**-128 if p.beta == 2 else 0


def rom(p, t, qs, charged=False):
    """Theorem 10.42 with Theorem 10.30."""
    N, tau = TWO**p.lam, p.tau
    work = t + (qs * p.W if charged else 0)
    adv = min(1, work / N)
    leaf = adv if p.em else 2 * adv
    Q = t + qs * (tau + 1)
    soundness = (4 * Q + 4) ** 2 / N**2 + (2 * Q) ** 2 / N**2 + (3 * t + 8) * 7 / N
    binding = (t + 1) * (work**2 / N**2 + p.L / N) if p.em else tau * (2 * t + qs + 1) / N
    key_only = (soundness + binding + adv + equal_blocks(p)) / (1 - p.rho)
    path = (p.D - 1) * adv + leaf
    hybrids = 2 * qs * (2 * adv + path) + 2 * qs * (adv + tau * path)
    statistical = (
        2 * (4 * qs * t + (2 * tau + 3) * qs**2 / 2 + t**2 / 2) / N**2
        + 2 * qs / N
        + 2 * p.lam * (qs * t + 2 * p.n_mult * qs**2) / N / TWO**128
        + 2 * (8 * (t + p.n_mult) + 4) / N
    )
    return 2 * key_only + hybrids + statistical


def qrom(p, t, qs, charged=False, repaired=False, by_iv=False, tests=0, joint=False):
    """Corollary 10.54.

    repaired applies the repairs of I1 and I4; those of I2, I3, I5 and I11 add nothing.
    by_iv replaces Lemma 10.52 with reprogramming on the entropy of the pre-IV (I8).
    tests charges this many evaluations of the one-way function for each query to A1.
    joint counts the calls of the simulated signer as quantum.
    """
    N, tau, n_mult = TWO**p.lam, p.tau, p.n_mult
    c = qs * p.W if charged else 0
    work = t + (qs * p.W if joint else 0)
    adv = min(1, (work**2 + c) / N)
    prg = min(1, ((work + tests * p.beta * t) ** 2 + c) / N)
    leaf = adv if p.em else 2 * adv
    Q = 7 * t + (tau + 4) * qs + 3 * tau + 26
    soundness = 10 * (tau + 1) * Q**3 / N**2 + 10 * Q**2 * (tau if p.em else tau + 7) / N
    binding = (work**2 * (work + c) + c**2) / N**2 + p.L / N if p.em else 0
    key_only = (soundness + binding + prg + equal_blocks(p)) / (1 - p.rho)
    root = 6 * qs * ((p.D + 1) * adv + 3 * t**0.5 / N + t / N**2) ** 0.5
    if by_iv:
        root = 3 * qs * ((t + qs) / TWO**128) ** 0.5
    if repaired:
        key_only *= mpf("2.01") * (p.lam + 2)
        root += 20 * (t + qs + 3) ** 3 / N**2 + 20 * qs * (t + 2) ** 2 / N**3 / TWO**64
    hybrids = 2 * qs * (2 * adv + tau * ((p.D - 1) * adv + leaf))
    wide = N * TWO**128
    statistical = (
        2 * qs * (2 * t + 3) ** 2 / N**2
        + 16 * n_mult * (1 / N + 1.5 * ((t + n_mult * qs) / wide) ** 0.5)
        + 2 * (1 + qs) / N
        + 3 * qs * (p.lam * n_mult * t / wide) ** 0.5
        + 4 * p.lam * n_mult * qs**2 / wide
    )
    return 2 * key_only + root + hybrids + statistical


def rho_cma_exponent(p, qs):
    """The exponent in the specification's factor rho_CMA."""
    beta = p.lam / 128
    root = 2 * beta + p.b_hi
    leaf = (2 * beta if p.em else 4 * beta * 2 ** max(p.d)) + p.b_stream
    squares = 2 * root**2 + 4 * (1 + p.tau) * (p.D - 1) * beta**2 + (1 + p.tau) * leaf**2
    return qs * squares / TWO**128


def entry(f, p, log_qs, **options):
    """log2 of the largest t for which the bound is below 1, and the star."""
    value = threshold(lambda t: f(p, t, TWO**log_qs, **options), 1)
    if value is None:
        return "   void "
    return f"{value:7.1f}" + ("*" if f(p, 1, TWO**log_qs, charged=True, **options) >= 1 else " ")


def check_repairs(p):
    """What the paper says of the quantum entries after the repairs (I1, I4) and in I8."""

    def level(log_qs, **options):
        return threshold(lambda t: qrom(p, t, TWO**log_qs, **options), 1)

    # The entry for one signature drops by about 4, and no other entry moves.
    assert round(level(0) - level(0, repaired=True)) == 4
    assert all(entry(qrom, p, s, repaired=True) == entry(qrom, p, s) for s in (32, 64))
    # Two key tests for each query, at 2^10 evaluations each, cost another 4 to 5.
    assert round(level(0, repaired=True) - level(0, repaired=True, tests=2 * 2**10)) in (4, 5)
    assert binomial(TWO**64, 7) * (p.K / TWO**128) ** 6 < TWO**-p.lam  # so delta_6 < 2^(1 - lam)
    # With one budget, these entries without a star become void, and no others.
    lost = [s for s in (0, 32, 64) if level(s, joint=True) is None and level(s, charged=True)]
    assert lost == {128: [32], 192: [], 256: [64]}[p.lam]
    for repaired in (False, True):
        before = {s: level(s, repaired=repaired) for s in range(65)}
        after = {s: level(s, repaired=repaired, by_iv=True) for s in range(65)}
        gain = {s: after[s] - before[s] for s in range(41)}
        assert after[41] is not None and after[42] is None
        if p.lam == 128:  # from about 27 to about 44 at 2^32
            assert 27 < before[32] < 28 and round(after[32]) == 44
        elif p.lam == 192:  # up to 10 bits near 2^20, and about one at 2^32
            best = max(gain, key=gain.get)
            assert round(gain[best]) == round(gain[20]) == 10 and abs(best - 20) <= 2
            assert 1 < gain[32] < 1.5 and after[64] is None
        else:  # a loss for every number of signatures
            assert all(after[s] is None or after[s] < before[s] for s in range(65))


def main():
    print("set      ROM at qs = 1, 2^32, 2^64, then QROM at the same")
    table = {}
    for p in SETS:
        row = [entry(f, p, s) for f in (rom, qrom) for s in (0, 32, 64)]
        table[p.name] = [cell.strip() for cell in row]
        print(f"{p.name:8}" + "".join(row))
    print("\nset      QROM with the repairs, then also without Lemma 10.52")
    for p in SETS:
        row = [entry(qrom, p, s, repaired=True, by_iv=v) for v in (0, 1) for s in (0, 32, 64)]
        print(f"{p.name:8}" + "".join(row))
        check_repairs(p)
    print("These entries are as the paper describes them.")
    print("\nIn log2: the factor of the PRP advantage at qs = 2^64 (I7); the Q at which")
    print("10 Q^3 / (tau 2^128) is 1 (I3); the largest t * qs, less lam / 2 (I8).")
    for p in SETS:
        hybrids = 2 * TWO**64 * p.tau * (p.D if p.em else p.D + 1)
        values = [lg(hybrids), lg(p.tau * TWO**128 / 10) / 3, -lg(36 * (p.D + 1)) / 2]
        print(f"{p.name:8}" + "".join(f"{x:7.1f}" for x in values))
        assert 72 < values[0] < 74 and round(values[1]) == 43 and -4.7 < values[2] < -4.4
    end = lg((TWO**64 / 3) ** (mpf(2) / 3))
    print(f"The term for reprogramming on the pre-IV exceeds 1 from qs = 2^{end:.1f} (I8).")
    assert round(end, 1) == 41.6
    largest = max(lg(rho_cma_exponent(p, TWO**64)) for p in SETS)
    print(f"The exponent of rho_CMA at qs = 2^64 is at most 2^{largest:.2f}.")
    paper.compare("tab:specbounds", table, paper.by_set("spec-issues.tex", "tab:specbounds"))


if __name__ == "__main__":
    main()
