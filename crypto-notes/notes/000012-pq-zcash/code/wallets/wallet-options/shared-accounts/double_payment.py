#!/usr/bin/env python3
# Proposition 2.3: a malicious coordinator has a shared account pay a debt twice. Tries all sets of corrupt seats. One debt, two plans on disjoint notes; ideal signatures.
# With one approval per member the debt is paid twice iff n-f >= 2(t-f). Control: members count no debts.
import itertools as it


def twice(n, t, C, once):
    H = [i for i in range(n) if i not in C]
    Q = [set(A) for A in it.combinations(H, t - len(C))]  # honest pressers of one plan
    return any(not (once and A & B) for A in Q for B in Q)


for n, t in [(3, 2), (4, 2), (5, 3), (6, 3), (7, 4)]:
    P = [C for f in range(t) for C in it.combinations(range(n), f)]
    print(
        "n",
        n,
        "t",
        t,
        "plays",
        len(P),
        "paid twice",
        sum(twice(n, t, C, 1) for C in P),
        "off the bound",
        sum(twice(n, t, C, 1) != (n - len(C) >= 2 * (t - len(C))) for C in P),
        "| no count of debts: paid twice",
        sum(twice(n, t, C, 0) for C in P),
    )
