#!/usr/bin/env python3
"""The closing parameters: the shortest message whose fresh witness holds one step's verifier.

The verifier is written as an R1CS over K = GF(2^32), as Lemma 9 needs, with one wire per
carry bit. A fresh witness has 3k wires, so the count of wires fixes k, the rate fixes the
number of queries, and that fixes the count of wires.
"""

from math import ceil, isqrt, log2

from bounds import FOLD, johnson, list_size, list_threshold, open_tree, pin_rounds, rejection_bits, report, slack

CALL = 10416 + 768  # wires of a hash call: its carries and its input bits
MUL = 7  # wires of a product in F, by interpolation over K
PUBLIC = 9  # public coordinates: the constant and a 32-byte digest
GRIND = 28  # most bits of grinding in the query round


def blocks(nbytes):
    return ceil(nbytes / 64)


def verifier(t, h0, kappa, n, sigmas):
    """(calls for trees, accumulators and transcript; wires outside hash calls)."""
    s0, s1, s2 = sigmas
    # An accumulator without its word: root, r'', r', Omega*, theta*, pins, side statement.
    acc = 32 + 16 * (3 + kappa + 2 + 2 * s0 + 2 + n + kappa + 4)
    accs = 3 * (blocks(acc) + 1)  # two inputs and the output, each hashed with its header
    # Rounds as (bytes sent, bytes of challenge); a nonce or a word of grinding bits has 4 bytes.
    rounds = [
        (64, 16 * s1),
        (64 * s1 + 4, 20),
        (100, 20 + 16 * s2),
        (32 * s2 + 4, 20),
        (36, 20),
        (32, 16 * s0),
        (16 * s0 + 4, 4 * t + 4 + 16 * (n + 1)),
    ]
    rounds += [(52, 20)] * (n + 2) + [(36, 20)] * (kappa + 3) + [(148, 20)]
    rounds += [(36, 20)] * (n + kappa + 4)
    transcript = sum(blocks(sent) + blocks(drawn) - 1 for sent, drawn in rounds)
    tensors = 2 * (s0 + 1) + s1 + s2 + FOLD * t + 2 * PUBLIC
    products = tensors * (2 * kappa + 8) + 11 * (n + kappa + 4) + 8 * len(rounds) + 3 * s1 + s2
    symbols = 2 * 10 * FOLD * 4 * t  # products of a symbol in K by a coefficient in F
    digits = t * (31 * (2 * h0 + rejection_bits(t, h0)[0]) + 2 * h0)  # Lemma 12
    return (2 * open_tree(t, h0), accs, transcript), MUL * products + symbols + digits


def best_caps(N, k, s, l):
    """Coordinate search over symmetric caps for the lowest threshold."""
    half = [round(l * f) for f in ((0.416, 0.625) if s == 4 else (0.35, 0.55, 0.6))]
    full = lambda h: tuple(h + h[: s // 2][::-1])
    best = list_threshold(N, k, full(half), l)[0]
    for step in (l // 16, l // 64, l // 256):
        moved = True
        while moved:
            moved = False
            for i in range(len(half)):
                for d in (step, -step):
                    h = half[:i] + [min(l, max(1, half[i] + d))] + half[i + 1 :]
                    A = list_threshold(N, k, full(h), l)[0]
                    if A < best:
                        best, half, moved = A, h, True
    return best, full(half)


def close(t, h0, s):
    """Iterate k, pins and circuit size to a fixed point; None if 128 bits are not reached."""
    N, sigmas, k = t * 3**h0, (4, 12, 8), 1 << 21
    while True:
        kappa, n = (k - 1).bit_length(), (3 * k - 1).bit_length()
        calls, other = verifier(t, h0, kappa, n, sigmas)
        need = ceil((CALL * sum(calls) + other + PUBLIC) / 3 / 1024) * 1024
        if need > k or need < k - 1024 * 64:
            k = need
            continue
        l = min(1000, (2**32 - 2) // (k - 1))
        A, caps = best_caps(N, k, s, l)
        found = list_size(N, k, A, s, l)
        if not found:
            return None
        least = []
        for rnd in (2, 0, 1):
            sg = 1
            while pin_rounds(N, k, found[1], (sg,) * 3)[rnd] * 2**128 > 1:
                sg += 1
            least.append(sg)
        if tuple(least) != sigmas:
            sigmas = tuple(least)
            continue
        short = 128 - t * log2(N / (A + 2 * slack(N))) - rejection_bits(t, h0)[1]
        zeros = max(0, ceil(short))
        if zeros + rejection_bits(t, h0)[1] > GRIND:
            return None
        return k, caps, l, sigmas, zeros, calls, other, n


for limit, h0 in ((26, 13), (28, 14)):
    rows = [(r[0], t, s, r) for s in (4, 5) for t in range(12, 2**limit // 3**h0 + 1) for r in [close(t, h0, s)] if r]
    k, t, s, (_, caps, l, sigmas, zeros, calls, other, n) = min(rows)
    report(f"closing, at most 2^{limit} positions", t, h0, k, caps, l, sigmas, zeros)
    print(
        f"  one verifier: {sum(calls)} calls (trees {calls[0]}, accumulators {calls[1]},"
        f" transcript {calls[2]}), and {other} other wires; n = {n}"
    )
    print(
        f"  one merge: {2 * sum(calls)} calls; message {40 * k / 1e6:.0f} MB;" f" word {160 * t * 3**h0 / 1e9:.1f} GB"
    )


def close_at_johnson(t, h0):
    """The same step with A_0 just above the Johnson radius, and L from Lemma 3(a)."""
    N, sigmas = t * 3**h0, (2, 8, 5)
    calls, other = verifier(t, h0, 23, 24, sigmas)
    k = ceil((CALL * sum(calls) + other + PUBLIC) / 3 / 1024) * 1024
    nu = (k - 1) // FOLD
    A = isqrt(N * nu) * 1025 // 1024 + 1
    assert 2**22 < k <= 2**23 and 3 * k <= 2**24
    assert all(x * 2**128 <= 1 for x in pin_rounds(N, k, johnson(N, A, nu), sigmas))
    return t * log2(N / (A + 2 * slack(N))) + GRIND >= 128, k, sum(calls)


t = next(t for t in range(30, 43) if close_at_johnson(t, 13)[0])
_, k, calls = close_at_johnson(t, 13)
print(
    f"at the Johnson radius, at most 2^26 positions: t = {t}, k = {k}, one verifier {calls} calls,"
    f" message {40 * k / 1e6:.0f} MB"
)
print(f"calls that a low-rate witness holds: {3 * 82944 / CALL:.1f}")
