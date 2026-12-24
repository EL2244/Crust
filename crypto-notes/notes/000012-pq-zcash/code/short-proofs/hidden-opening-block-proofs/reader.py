#!/usr/bin/env python3
"""An estimate of the reader's work on an honest log, as lg of products in B.

For a level of the keel: transforms that evaluate f_(i+1) and the u_a, the test of each tagged symbol (A - 1 products in F,
at 16 products in B each), three transforms for each P_a, a locator polynomial, and the key equations. The last layer
is read as in ../flat-block-proof/reader.py, and Reb repeats the calls of the wallet proofs.
"""

from math import log2 as lg
import shape

M = lambda n: 3 * n * lg(2 * n)


def last_level(w, k, n, A, p, J=13):
    b = 1
    while -(-n // b) * (k + 2 * J - 1) >= A:
        b *= 2
    return (
        n * w * (2 * lg(p) + 32)
        + 4 * w * (b * lg(b) + lg(J) * M(2 * J) + M(k))
        + b * lg(b) ** 2
        + 16 * lg(J) * M(2 * J)
    )


for s in sorted(
    shape.plain([key for _, key in shape.KEYS] + list(shape.OTHERS + shape.BATCHES)), key=lambda s: s.slots
):
    w, nu, H, n = s.last['level'][:4]
    total = last_level(w, H << nu, n, s.last['A'], s.last['p'])
    for _, A, k, N, t, e, j, x, tau in s.keel:
        total += (
            N * (2 * lg(k) + 2 * (A - 1) * lg(2 * j) + 16 * (A - 1) + 6 * A * lg(N) + lg(N) ** 2)
            + 12 * A * e * lg(2 * e) ** 2
        )
    print(
        '%d slots: products 2^%.1f, tags 2^%.1f, calls of Reb 2^%.1f, largest A %d'
        % (s.slots, lg(total), lg(s.tags), lg(s.slots * shape.counts()['calls']), max(x[1] for x in s.keel))
    )
