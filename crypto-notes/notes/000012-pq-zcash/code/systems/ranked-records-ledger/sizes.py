#!/usr/bin/env python3
"""Lower bounds on the sizes of ranked records, and the size of a transaction (Section L of the page)."""

from math import ceil, e, floor, isqrt, log2, pi

BLOCK = 624  # BKZ block size for the LWE instance of ML-DSA-65
BLOCK_87 = 863  # and of ML-DSA-87


def log_delta(b):
    """log2 of the root Hermite factor at block size b."""
    return log2((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * b - 2)


LOG_DELTA = log_delta(BLOCK)


def dimension(Q, lam):
    """Least n >= 2*lam with log2(q/sigma)^2 <= 4 n Q log2(delta_0), for q = 2^Q and sigma = 2 sqrt(n)."""
    lo, hi = 2 * lam - 1, 64 * Q + 2 * lam
    while hi - lo > 1:
        n = (lo + hi) // 2
        if (Q - 1 - log2(n) / 2) ** 2 <= 4 * n * Q * LOG_DELTA:
            hi = n
        else:
            lo = n
    return hi


def primal_succeeds(n, Q, b):
    """The primal attack of conventions.md at block size b, for q = 2^Q and deviation 2 sqrt(n) / sqrt(2 pi)."""
    target, s = log2(2 * n * b / pi) / 2, log_delta(b)
    best = isqrt(int((n + 1) * Q / s))  # the bound is concave in d = n + m + 1, and greatest near this d
    return any(target <= (2 * b - d - 1) * s + (d - n - 1) * Q / d for d in (best, best + 1))


def primal_block(n, Q):
    """Least block size at which the primal attack succeeds."""
    b = 50
    while not primal_succeeds(n, Q, b):
        b += 1
    return b


def primal_dimension(block):
    """A rule like dimension: the least n >= 2*lam at which the primal attack needs this block size."""

    def rule(Q, lam):
        n = 2 * lam
        while primal_succeeds(n, Q, block - 1):
            n += 1
        return n

    return rule


def noise_bound(n, lam):
    """B = ceil(sigma sqrt(2 lam))."""
    return isqrt(8 * n * lam - 1) + 1


def least_modulus(lam, need, rule=dimension):
    """Least Q with 2^Q > need(n, Q), where n is the dimension for Q. Returns (n, Q)."""
    Q = 8
    while True:
        n = rule(Q, lam)
        if 2**Q > need(n, Q):
            return n, Q
        Q += 1


def key_modulus(lam, width):
    """The condition q > 4 l B_0 of Section C, for a key of width l = width(c) and 4^d_0 = (nQ)^2."""

    def need(n, Q):
        ell, B = width((n + 1) * Q), noise_bound(n, lam)
        m = (n + ell) * Q + 8 * lam
        return 4 * ell * (ell * (n * Q) ** 2 * B * m * m + B * m)

    return least_modulus(lam, need)


def hash_length(lam, columns):
    """kappa = nQ for a map of Lemma 1 with columns(kappa) columns, under B w < q/4."""
    n, Q = least_modulus(lam, lambda n, Q: 4 * noise_bound(n, lam) * columns(n * Q))
    return n * Q


def compiled(lam, square, factor=1):
    """The compiler at L = 8 lam + 1, with the least delta such that 2^delta >= factor * wires^2 (or wires)."""
    L, kappa = 8 * lam + 1, hash_length(lam, lambda k: 2 * k)
    delta = 1
    while True:
        head = 1 + kappa + ceil(log2(L + 2)) + delta * kappa  # a tuple without its nested cell
        n, Q = key_modulus(lam, lambda c: L * head + (L - 1) * c)  # ell_1
        c = (n + 1) * Q
        ell = [(L - i) * head + (L - i - 1) * c for i in range(L)]  # ell_1, ..., ell_L
        payload = total = 0
        for width in ell:  # ek_i reads S_1, ..., S_{i-1}
            total += payload
            payload += width * n * Q
        wires = total * c * c
        if 2**delta >= factor * (wires**2 if square else wires):
            return {
                'Q': Q,
                'wires': wires,
                'delta': delta,
                'L': L,
                'kappa': kappa,
                'object': 2**delta * sum(width + c for width in ell),
            }
        delta += 1


def outer_commitment(lam):
    """Bits in one commitment of the outer proof (Section D): a one-row link with B m < q/4."""
    n, Q = least_modulus(lam, lambda n, Q: 4 * noise_bound(n, lam) * ((n + 1) * Q + 8 * lam))
    return (n + 1) * Q


def ledger(lam, inner):
    """The object system with one input per transaction, whose witness holds two inner objects."""
    n, Q = key_modulus(lam, lambda c: 2 * inner * c)
    ell = 2 * inner * (n + 1) * Q
    wires = 2 * lam * (ell * Q) ** 2
    return {'Q': Q, 'T': wires**2}


def transaction(lam, rule=dimension, inputs=2, outputs=2, value=64, epoch=32, index=8):
    """Bits that a transaction sends: nullifiers, commitments, ci and x_a, with (n, Q) for each instance."""
    name = lambda k: 1 + epoch + k + index
    columns = lambda k: k + name(k) + epoch + k + 8 * lam  # nf is the widest commitment
    com = least_modulus(lam, lambda n, Q: 4 * noise_bound(n, lam) * columns(n * Q), rule)
    kappa = com[0] * com[1]
    xi = kappa + 8 * lam
    ell = inputs * (value + xi + 4 * lam + xi + name(kappa)) + outputs * (value + kappa + xi)
    need = lambda n, Q: 4 * ell * noise_bound(n, lam) * ((n + ell) * Q + 8 * lam)
    enc = least_modulus(lam, need, rule)
    strings = 2 * inputs + outputs + 1
    return kappa, strings * kappa, (enc[0] + 1) * enc[1] + ell, com, enc


def lg(x):
    return floor(10 * log2(x)) / 10


if __name__ == '__main__':
    print(f'Block size {BLOCK}: log2(delta_0) = {LOG_DELTA:.5f}')
    print('Sizes are in bits, as base-2 logarithms rounded down.')
    for lam in (128, 256):
        lists, linear = compiled(lam, True), compiled(lam, False)
        big = ledger(lam, lists['object'])
        print(f'\nlambda = {lam}, L = {lists["L"]}')
        print(f'  input bits of the function of Lemma 1: {2 * lists["kappa"]}')
        print(
            f'  lists: Q = {lists["Q"]}, links {lg(lists["wires"])}, T {lists["delta"]}, '
            f'object {lg(lists["object"])}'
        )
        c_Z = outer_commitment(lam)
        full = compiled(lam, True, lam * c_Z)
        print(
            f'  with the outer proof in the array: commitment {lg(c_Z)}, T {full["delta"]}, '
            f'object {lg(full["object"])}, L T eta {lg(full["L"]) + full["delta"] - 2 * lam:.1f}'
        )
        print(f'  with a linear outer proof: T {linear["delta"]}, object {lg(linear["object"])}')
        print(f'  ledger: Q = {big["Q"]}, T {lg(big["T"])}')
        kappa, strings, cipher, com, enc = transaction(lam)
        print(
            f'  transaction: kappa {kappa / 8000:.1f} kB, seven strings {strings / 8000:.1f} kB, '
            f'x_a {cipher / 8000:.1f} kB, total {(strings + cipher) / 8000:.0f} kB'
        )
        print(f'  primal block size: commitments {primal_block(*com)}, M_x {primal_block(*enc)}')
        for block in (BLOCK,) if lam == 128 else (BLOCK, BLOCK_87):
            _, strings, cipher, _, _ = transaction(lam, primal_dimension(block))
            print(f'  transaction sized for the primal attack at {block}: {(strings + cipher) / 8000:.0f} kB')
    print('\nFactor in Theorem 6 at R = H = 2^12, in bits')
    for E in (2**10, 2**20):
        print(f'  E = 2^{log2(E):.0f}: {log2(2 ** 12 * (2 ** 12 + 2 * E + 3)):.1f}')
