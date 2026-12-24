#!/usr/bin/env python3
"""Round errors of the IOP of Proposition 1: the hiding binary-field IOP with a claim of up to 64 variables moved along a line.

The errors are those of Theorem 1 of hiding-binary-iop, with one ordinary lane and one dot-product lane,
and with 65 more equations in the batch of its step 4. A level is (k, d, g, t), as on that page.
Also the number of rounds, the longest challenge, and the calls of one attempt in the compiler of Section A.
"""

from math import ceil, comb, log2, sqrt

VARS = 64


def bits(nb, levels, log_q, M):
    m = [nb + 8 - sum(x[0] for x in levels[: l + 1]) for l in range(len(levels))]
    code = []
    for l, (_, d, _, t) in enumerate(levels):
        n, D = t << d, (1 << m[l]) - 1
        A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
        code.append((n, A, n * (A - D) // (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D))
    L0 = code[0][2]
    out = [log_q - log2(c * L0) for c in (max(3 * 2 ** (nb + 2), VARS), 126, 8 + VARS + 1, 2**31)]
    for l, ((n, A, L, B), (_, _, g, t)) in enumerate(zip(code, levels)):
        after = code[l + 1][2] if l + 1 < len(code) else 1
        out.append(log_q - log2(B + 2 * L))
        if l:
            out.append(log_q - log2(comb(L, 2) << m[l - 1]))
        out.append(g - log2(((A - 1) / n) ** t + (t + 1) * after / 2**log_q))
    return min(out)


def plain(nb, log_q, target):
    """Folds of 6 and then 4 variables down to at most 9, rate near 1/16, 20 bits of grinding, and the fewest strata."""
    ks = [6] + [4] * ceil((nb + 2 - 9) / 4)
    levels, m = [], nb + 8
    for k in ks:
        m -= k
        t = 8
        while t * (log2(t * 2 ** (m + 4 - round(log2(t))) / 2**m) / 2 - 0.003) < target - 20:
            t += 1
        levels.append((k, m + 4 - round(log2(t)), 20, t))
    return levels


def hiding(name, nb, levels, e, sigma, salt, rows=49):
    slot = sigma // 8
    leaf = lambda words, first: 1 + ceil((8 * words - first * slot) / (2 * slot))
    c = leaf(rows + e + salt, 2)  # the tag takes one slot of the first call
    calls = (
        sum((t << d) * ((leaf(e << k, 3) if l else c) + 1) + 2 ** (g + 8) for l, (k, d, g, t) in enumerate(levels))
        + 1000
    )
    rounds = (
        2
        + (nb + 8)
        + 2
        + 14
        + 2
        + levels[0][0]
        + 1
        + sum(2 + x[0] for x in levels[1:])
        + 1
        + nb
        + 8
        - sum(x[0] for x in levels)
        + 1
    )
    longest = max(g + t * d + 64 * e for _, d, g, t in levels)
    print(
        f"{name}, hiding, nb {nb}, levels {levels}: {bits(nb, levels, 64 * e, 1024):.2f} bits, {rounds} rounds,"
        f" longest challenge {longest} bits, {c} calls per sealed leaf, log2 of calls per attempt {log2(calls):.1f}"
    )


hiding("P1", 11, [(6, 12, 18, 48), (4, 12, 19, 28)], 3, 256, 8)
hiding("P2", 13, [(6, 13, 18, 102), (5, 13, 17, 55)], 5, 384, 10)
for name, log_q, target in (("P1", 192, 128), ("P2", 320, 256)):
    for nb in (12, 14, 16, 18, 20):
        levels = plain(nb, log_q, target)
        print(f"{name}, plain, nb {nb}, levels {levels}: {bits(nb, levels, log_q, 256):.2f} bits")
