"""Floating-point lower bounds on L for perfect designs over F_p (section 4).

The unknowns are the mean numbers of slots with each nonzero coefficient
vector, up to scaling and permuting the parties. D_0 has only zero-sum vectors,
D_1 has n lone ones, and each nonzero view occurs equally often in both.
"""

import sys
from functools import cache
from itertools import combinations_with_replacement
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def bound(n, p):
    inverse = [0] + [pow(x, -1, p) for x in range(1, p)]

    def orbit(c):
        return min((tuple(sorted(x * inverse[y] % p for x in c)) for y in c if y), default=None)

    view = cache(orbit)
    vectors = sorted({orbit((1,) + c) for c in combinations_with_replacement(range(p), n - 1)})
    index, rows, columns, values, cost, ranges = {}, [], [], [], [], []
    for c in vectors:
        in_D1 = sum(c) % p != 0
        # A zero-sum vector may occur in either list, so it gets two unknowns.
        for sign in (1,) if in_D1 else (1, -1):
            for h in range(n):
                v = view(c[:h] + c[h + 1 :])
                if v:
                    rows.append(index.setdefault(v, len(index)))
                    columns.append(len(cost))
                    values.append(sign)
            cost.append(1 if sign == 1 else 0)
            ranges.append((n if c.count(0) == n - 1 else 0, None))
    result = linprog(
        cost, A_eq=coo_matrix((values, (rows, columns))), b_eq=[0] * len(index), bounds=ranges, method="highs-ipm"
    )
    assert result.success
    return result.fun


for p in map(int, sys.argv[1:]):
    print(
        f"p = {p}: n = 3: {bound(3, p):.4f} (6p/(p+1) = {6 * p / (p + 1):.4f});",
        f"n = 4: {bound(4, p):.4f}",
        flush=True,
    )
