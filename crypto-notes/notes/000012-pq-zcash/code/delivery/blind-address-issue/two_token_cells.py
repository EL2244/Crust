# The two schemes for two tokens (Section 3): a simulation for "two lines", and address sizes.
#
# In one part j of the two-lines scheme, a holder knows F(j,d) + F'(j,d') for its own d and d'.
# Draw that as an edge from d to d' in a bipartite graph with p^2 vertices on each side. The holders
# can compute the target's value exactly when its d and d' lie in one connected component.
import random
from collections import Counter

random.seed(1)


def ds(p, t, trials):
    # Probability that a random d and d' are connected, averaged over random sets of t holders.
    n = p * p
    w = 0
    for _ in range(trials):
        par = list(range(2 * n))

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for _ in range(t):
            par[f(random.randrange(n))] = f(n + random.randrange(n))
        L = Counter(f(i) for i in range(n))
        R = Counter(f(n + i) for i in range(n))
        w += sum(L[c] * R[c] for c in L) / n**2
    return w / trials


for p in (16, 32):
    for g in (0.25, 0.5, 0.9, 1.5):
        t = int(g * p * p)
        print(
            "two lines p",
            p,
            "t/p^2",
            g,
            "connected",
            f"{ds(p,t,200):.2e}",
            "bound t/(p^4-t^2)",
            f"{t/(p**4-t*t):.2e}" if g < 1 else "none",
        )
# Address bytes at p = 2^16, U = lambda = 128, phi = 2^-16.
lp, U, lam, lphi = 16, 128, 128, 16
# Labels: a key and U tags.
print("address bytes, labels", (lam + U * lphi) // 8)
# Two lines: each part has two points and two vectors. Find tries p^2 pairs, so a vector has 2 lp + lphi bits.
print("address bytes, two lines", U * (2 * 2 * lp + 2 * (2 * lp + lphi)) // 8)
# Proposition 6 against quantum queries: the term 8 Q 2^(-lambda/2) reaches 1 at this lg Q.
print("lg quantum queries at which 8 Q 2^(-lambda/2) reaches 1:", lam // 2 - 3)
