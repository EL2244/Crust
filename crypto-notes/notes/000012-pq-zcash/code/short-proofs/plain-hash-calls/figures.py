#!/usr/bin/env python3
"""log2 of the queries at which each bound of Section 2 reaches 1/2 and 2^-20, rounded down."""

from math import floor

p = 2.0**-256


def reach(bound, level):
    lo, hi = 0.0, 140.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < level else (lo, mid)
    return floor(100 * lo) / 100


def row(name, oracle, cipher):
    print(
        '%-32s oracle %7.2f %7.2f   cipher %7.2f %7.2f'
        % (name, *(reach(b, level) for b in (oracle, cipher) for level in (0.5, 2.0**-20)))
    )


for name, e in (('sixteen circuits', 2.0**-132), ('history', 2.0**-160), ('service', 2.0**-140)):
    row(
        name + ', plain',
        lambda c: c * e + c * c * p / 2,
        lambda c: c * (e + 2.0**-213) + 1.5 * c * c * p + c * c * 2.0**-513,
    )
    # Lemma 2 of proof-cycle-twins with t = 237; Theorem 3 of the format page
    if name == 'sixteen circuits':
        for u in (2, 3):
            row(
                name + ', keyed, u = %d' % u,
                lambda c: c * e + 238 * c * c * p / 4,
                lambda c: c * (e + 2.0**-244 + 2 * p) + u * c * c * p / 2,
            )
    else:  # Theorem 2 of the page on inner proofs
        row(name + ', keyed', lambda c: c * e + c * c * p / 2, lambda c: c * (e + 2.0**-208) + c * c * p / 2)
