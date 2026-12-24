# keys as prefixes, by enumeration, b = 3, c = 1, kappa = 1, one key, two output blocks: joint law of (key, pi, table)
# and support of the patch
import itertools as it, collections as C

n = 8
S = list(it.permutations(range(n)))


def expl(pi, k):
    L = []
    for rho in (0, 1):
        x = (k << 1 | rho) << 1
        for j in (0, 1):
            v = pi[x]
            L.append((x, v))
            if v & 1 == 0:
                break
            x = v
    return tuple(L)


law = [C.Counter(tuple(v for _, v in expl(p, k)) for p in S) for k in (0, 1)]
print('values free of the key', law[0] == law[1])
import random

random.seed(1)
ok = True
for p in random.sample(S, 6):
    L = expl(p, 1)
    c = C.Counter()
    for h in S:
        q = list(h)
        for x, v in L:
            j = q.index(v)
            q[j], q[x] = q[x], v
        ok &= all(q[z] == h[z] for z in range(n) if z not in [x for x, _ in L] and h[z] not in [v for _, v in L])
        c[tuple(q)] += 1
    ok &= len(set(c.values())) == 1 and set(c) == {t for t in S if expl(t, 1) == L}
print('patch uniform on the extensions, changes only named lines', ok)
