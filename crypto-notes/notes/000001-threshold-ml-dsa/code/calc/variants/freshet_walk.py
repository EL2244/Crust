"""Freshet: the most decodings in one walk of the search for true shares, for N from 4 to 128.

Run: python3 freshet_walk.py
The walk is step 5 of the finalization in specs/freshet.md, as guess() in code/freshet/src/finalization.rs runs it.
W holds T true shares and x others, g points are erased, and the walk tries each set of g points inside each group.
The first try, without the least trusted points, is one decoding more.
"""
import sys
from itertools import combinations
from math import comb, gcd

STRIDE = 10007
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + text)


def setting(n):
    f = (n - 1) // 3
    slots = 5 if f >= 4 else 2 if f == 1 else 3
    return f, n - f, f + slots - 1


def plan(n, size):
    """Points erased and number of groups for a set W of this size."""
    _, t, e = setting(n)
    g = max(0, size + e + 1 - 2 * t)
    return g, size if g < 2 else (size - t - 1) // (g - 1)


def by_formula(n, size):
    g, groups = plan(n, size)
    small, large = divmod(size, groups)
    return 0 if g == 0 else large * comb(small + 1, g) + (groups - large) * comb(small, g)


def erased(size, g, groups):
    """The sets of places that the loop of the code erases. Member c of group r stands at place r + c groups."""
    within = list(combinations(range(-(-size // groups)), g))
    for k in range(groups * len(within)):
        places = [k % groups + groups * c for c in within[k // groups * STRIDE % len(within)]]
        if places[-1] < size:
            yield frozenset(places)


def ends(n, size, extra=0):
    """Whether each placing of the x other points holds an erased set."""
    g, groups = plan(n, size)
    sets = set(erased(size, g, groups + extra))
    return all(any(frozenset(s) in sets for s in combinations(others, g)) for others in combinations(range(size), size - setting(n)[1]))


most = {n: max(by_formula(n, size) for size in range(setting(n)[1], n + 1)) for n in range(4, 129)}
print("N | f, T, e | with all N shares: g, groups | most decodings in a walk, over all sizes of W")
for n in (4, 7, 10, 13, 16, 19, 22, 25, 37, 64, 100, 128):
    print(n, "|", *setting(n), "|", *plan(n, n), "|", most[n])
worst = max(most, key=most.get)
print("largest at N =", worst, "with", most[worst], "decodings, and", most[worst] + 1, "with the first try")

cases = [(n, size) for n in range(4, 129) for size in range(setting(n)[1], n + 1) if plan(n, size)[0] > 0]
check("no walk erases more than four points", all(plan(*c)[0] <= 4 for c in cases))
check("the stride is prime to each number of choices", all(gcd(STRIDE, comb(-(-s // plan(n, s)[1]), plan(n, s)[0])) == 1 for n, s in cases))
check("the loop of the code erases as many distinct sets as the formula counts, in %d cases" % len(cases),
      all(len(set(erased(s, *plan(n, s)))) == len(list(erased(s, *plan(n, s)))) == by_formula(n, s) for n, s in cases))
check("up to N = 22 each placing of the other points holds an erased set", all(ends(n, s) for n, s in cases if n <= 22))
check("control: with one group more some placing holds none, at N = 13, 19 and 22", not any(ends(n, n, 1) for n in (13, 19, 22)))
sys.exit(bad > 0)
