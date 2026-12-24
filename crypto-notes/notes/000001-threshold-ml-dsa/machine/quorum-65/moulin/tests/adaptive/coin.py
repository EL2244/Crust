"""coin.py: a toy in a small field. The coordinator spoils the shares of a coin; each set of f + 1 holders then defines another value, and the set that stands is chosen after the opening."""
import random, itertools
p, f, D, N = 10007, 3, 6, 40000; pts = range(1, 2 * f + 2); random.seed(1)
def lag(H, j):
    a = 1
    for k in H:
        if k != j: a = a * k * pow(k - j, -1, p) % p
    return a
sets = [[(j, lag(H, j)) for j in H] for H in itertools.combinations(pts, f + 1)]; roots = set(random.sample(range(p), D)); e = {j: random.randrange(p) for j in pts}; st = ad = 0
for _ in range(N):
    c = [random.randrange(p) for _ in range(f + 1)]; sh = {j: sum(a * j ** i for i, a in enumerate(c)) + e[j] for j in pts}
    v = [sum(l * sh[j] for j, l in H) % p in roots for H in sets]; st += v[0]; ad += any(v)
print('ok  ' if abs(st - N * D / p) < 20 and abs(ad - N * D * len(sets) / p) < 120 else 'FAIL', 'coin is a root: fixed set %d, chosen set %d of %d (expected %d, %d)' % (st, ad, N, round(N * D / p), round(N * D * len(sets) / p)))
