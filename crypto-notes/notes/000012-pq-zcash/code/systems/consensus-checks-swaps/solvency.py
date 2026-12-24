#!/usr/bin/env python3
"""All systems of three writes and two credits: Theorems 1 and 2, and Lemma 2 on the causal ones."""

import itertools as it

from scipy.optimize import linprog

WRITES, CREDITS = (0, 1, 2), (0, 1)


def solvent(S, V, K):
    """Maximizes o(S) - v(K(S)) under the checks, with o <= 1."""
    checks = [[int(x in V[w]) for x in S] + [-int(c in K[w]) for c in CREDITS] for w in S]
    claimed = set().union(*[K[w] for w in S])
    objective = [-1] * len(S) + [int(c in claimed) for c in CREDITS]
    return -linprog(objective, A_ub=checks, b_ub=[0] * len(S), bounds=[(0, 1)] * len(S) + [(0, 9)] * 2).fun < 1e-9


def has_kernel(V, K):
    """A fractional kernel with weights in sixths."""
    return any(
        all(sum(l[w] for w in WRITES if x in V[w]) >= 6 for x in WRITES)
        and all(sum(l[w] for w in WRITES if c in K[w]) <= 6 for c in CREDITS)
        for l in it.product(range(7), repeat=3)
    )


def ordered(V, K):
    """Theorem 1(d): the claimants of each credit have an order in which each sees all earlier ones."""
    sees_earlier = lambda p: all(p[i] in V[p[j]] for j in range(len(p)) for i in range(j))
    return all(any(map(sees_earlier, it.permutations([w for w in WRITES if c in K[w]]))) for c in CREDITS)


systems = cycle_bad = kernel_bad = with_cycle = causal = with_pair = monotone = monotone_bad = 0
for seen in it.product(range(4), repeat=3):
    V = [{w} | {x for i, x in enumerate(y for y in WRITES if y != w) if seen[w] >> i & 1} for w in WRITES]
    for K in it.product(({0}, {1}, {0, 1}), repeat=3):
        order, whole = ordered(V, K), solvent(WRITES, V, K)
        systems += 1
        cycle_bad += order != (whole and all(solvent(S, V, K) for S in it.combinations(WRITES, 2)))
        kernel_bad += whole != has_kernel(V, K)
        with_cycle += whole and not order
        if all(x <= w for w in WRITES for x in V[w]):
            prefixes = whole and solvent((0, 1), V, K)
            mono = all(K[x] <= K[w] for w in WRITES for x in V[w])
            causal += 1
            with_pair += prefixes and not order
            monotone += mono
            monotone_bad += mono and prefixes != order
print(
    'systems',
    systems,
    'cycle mismatches',
    cycle_bad,
    'kernel mismatches',
    kernel_bad,
    'solvent with blind cycle',
    with_cycle,
    '| causal',
    causal,
    'prefix-solvent with blind pair',
    with_pair,
    'monotone',
    monotone,
    'monotone mismatches',
    monotone_bad,
)
assert cycle_bad == kernel_bad == monotone_bad == 0
