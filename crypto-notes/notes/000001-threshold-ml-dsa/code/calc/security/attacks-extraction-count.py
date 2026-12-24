"""Varve keys: an extraction with one output too many lets f corrupt dealers fix the signs that form the secret key.

Run: python3 attacks-extraction-count.py

Left out: the bound l < N - f on the outputs. Each of the N active dealers deals a uniform value y_j modulo 3329, and the extraction gives the values
a_l = sum_j j^l y_j for l < N - f + 1. That is one more than the N - f outputs that the honest dealers' values can
mask. The attack: some combination w of the outputs vanishes on the honest dealers, so sum_l w_l a_l follows from
the corrupt dealers' values alone. The squares a_l^2 open, so each a_l is plus or minus a known root, and this one
equation modulo 3329 fixes the signs of the column. The signs are the bits of the secret key. The mend: l < N - f,
so every combination of the outputs holds an honest dealer's value. With n outputs, each of the 2^n - n - 1 patterns
that differ from the true one in two or more signs fits by chance 1/3329. A column counts as read only if one pattern
fits and it is the true one, and the script prints the expected share beside the count. It falls as 2^n nears 3329.
Real: the modulus, the extraction (step 4 of section 2 of specs/varve-keys.md), squares and roots. The values are not
shared here, since the attacker reads only its own dealt values and the opened squares.
"""
import random

import numpy as np

Q = 3329


def left_kernel(rows):
    """A nonzero w with sum_l w_l rows[l] = 0 modulo Q, by elimination, or None if the rows are independent."""
    m, n = len(rows), len(rows[0])
    M = [list(r) + [int(i == l) for i in range(m)] for l, r in enumerate(rows)]
    rank = 0
    for c in range(n):
        p = next((r for r in range(rank, m) if M[r][c]), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        inv = pow(M[rank][c], -1, Q)
        M[rank] = [x * inv % Q for x in M[rank]]
        for r in range(m):
            if r != rank and M[r][c]:
                t = M[r][c]
                M[r] = [(x - t * y) % Q for x, y in zip(M[r], M[rank])]
        rank += 1
    return M[rank][n:] if rank < m else None


root = {r * r % Q: r for r in range(1, (Q + 1) // 2)}  # the root in [1, 1664] of each nonzero square


def run(n, f, outputs, columns, rng):
    dealers, corrupt = list(range(1, n + 1)), list(range(n - f + 1, n + 1))
    honest = [j for j in dealers if j not in corrupt]
    w = left_kernel([[pow(j, l, Q) for j in honest] for l in range(outputs)])
    if w is None:
        return "no combination of the outputs is known, and the signs stay hidden"
    read = total = 0
    patterns = 1 - 2 * (np.arange(2**outputs)[:, None] >> np.arange(outputs) & 1)
    for _ in range(columns):
        y = {j: rng.randrange(Q) for j in dealers}
        a = [sum(pow(j, l, Q) * y[j] for j in dealers) % Q for l in range(outputs)]
        if 0 in a:
            continue  # the scheme skips an output whose square is 0, and the count leaves its column out
        roots = [root[x * x % Q] for x in a]
        signs = [1 if x == r else -1 for x, r in zip(a, roots)]
        known = sum(w[l] * pow(j, l, Q) * y[j] for l in range(outputs) for j in corrupt) % Q
        fits = patterns[patterns @ (np.array(w) * roots) % Q == known]
        total += 1
        read += fits.tolist() == [signs]
    expected = (1 - 1 / Q) ** (2**outputs - outputs - 1)
    return f"the attacker reads all signs in {read} of {total} columns, {expected * total:.0f} expected"


rng = random.Random(8)
for n, f in ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6)):
    for outputs in (n - f + 1, n - f):
        print(f"N = {n}, f = {f}, {outputs} outputs per column: {run(n, f, outputs, 4000, rng)}")
