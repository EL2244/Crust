# Exact toys of the search for a message digest. A digest is a test bit, which passes if it is 0, and a "rest".
from itertools import product
from collections import Counter

# 1. The swap of Theorem A'. Three randomizers, three counters (Sign tries the first two), two tries of R,
# and every table of test bits. The reduction asks for counter 0 under the swapped map until an answer passes.
NR, NG, SG, NJ = 3, 3, 2, 2
bad = inj = noswap = cases = 0
for f in product(range(2), repeat=NR * NG):
    z = lambda R, g: f[R * NG + g]
    star = [next((g for g in range(SG) if z(R, g) == 0), None) for R in range(NR)]
    tau = lambda R, g: g if star[R] is None else (star[R] if g == 0 else 0 if g == star[R] else g)
    inj += any(tau(R, tau(R, g)) != g for R in range(NR) for g in range(NG))
    for Rs in product(range(NR), repeat=NJ):
        s = next(((R, g) for R in Rs for g in range(SG) if z(R, g) == 0), None)  # Sign
        t = next(((R, tau(R, 0)) for R in Rs if z(R, tau(R, 0)) == 0), None)  # the reduction
        # control: the same without the swap
        u = next(((R, 0) for R in Rs if z(R, 0) == 0), None)
        cases += 1
        bad += s != t
        noswap += s != u
print('swap not an involution', inj, '; reduction differs from Sign', bad, 'of', cases, '; without the swap', noswap)


# 2. The lists of Theorem B'. Replace the rest at the chosen point by an entry drawn in advance, and compare the
# distribution of (randomizers, test bits, all rests) with the real one. Randomizers may repeat.
def lists_exact(passes):
    NR, G, J = 2, 2, 2
    real = Counter()
    lst = Counter()
    for ks in product(range(NR), repeat=J):
        for f in product(range(2), repeat=NR * G):
            for r in product(range(3), repeat=NR * G):
                ch = next((R * G + g for R in ks for g in range(G) if passes(f[R * G + g], r[R * G + g])), None)
                real[ks, f, r] += 3
                for e in range(3):
                    lst[ks, f, r if ch is None else r[:ch] + (e,) + r[ch + 1 :]] += 1
    return real == lst


print(
    'lists exact:',
    lists_exact(lambda bit, rest: bit == 0),
    '; control, a search that also reads the rest:',
    lists_exact(lambda bit, rest: bit == 0 and rest > 0),
)
