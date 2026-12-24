# sponge by tag: counts of Bad values by block, cuts read on paths that spell inputs of the part; b = 7, c = 3 or 4;
# last block: bit 0 pad, bit 1 tag
import random

R = random.Random(3)
b = 7
n = 1 << b


def paths(D, c, L, v0):
    o = []
    st = [((), v0)]
    for _ in range(L):
        st = [(p + ((x ^ v) >> c,), y) for p, v in st for x, y in D.items() if (x ^ v) % (1 << c) == 0]
        o += st
    return o


def bad(D, c, L, v0, cut, empty=True, one=False):
    P = paths(D, c, L, v0)
    A = [y & cut for p, y in P if p[-1] & 3 == 3 and (not one or len(p) == 1)]
    if len(A) > len(set(A)):
        return True
    if one:
        return False
    I = [y % (1 << c) for p, y in P if len(p) < L] + [v0 % (1 << c)] * empty
    return len(I) > len(set(I))


for nm, empty, one in (('long', 1, 0), ('one block', 1, 1), ('control: no empty path', 0, 0)):
    mw = mu = mi = 0
    k = 0
    for _ in range(6000):
        c = R.choice((3, 4))
        L = 1 if one else R.choice((2, 3))
        v0 = R.randrange(n)
        s = R.choice((2, 3))
        cut = sum(1 << i for i in R.sample(range(b), s))
        D = {}
        wired = lambda x: (x ^ v0) % (1 << c) == 0 and ((x ^ v0) >> c) & 3 != 3
        for _ in range(R.randrange(1, 6)):
            e = [v0] + list(D.values())
            x = R.randrange(n >> c) << c | R.choice(e) % (1 << c) if R.random() < 0.8 else R.randrange(n)
            y = R.randrange(n >> c) << c | R.choice(e) % (1 << c) if R.random() < 0.2 else R.randrange(n)
            if x not in D and y not in D.values():
                D[x] = y
        if bad(D, c, L, v0, cut, empty, one):
            continue
        k += 1
        j = len(D) + 1
        j1 = sum(not wired(x) for x in D)
        F = [y for y in range(n) if y not in D.values()]
        X = [x for x in range(n) if x not in D]
        pc = 0 if one else j * (n >> c)
        for x in R.sample([x for x in X if (x ^ v0) % (1 << c) == 0], 2) + R.sample(X, 2):
            m = sum(bad({**D, x: y}, c, L, v0, cut, empty, one) for y in F)
            if wired(x):
                mw = max(mw, m - pc)
            else:
                mu = max(mu, m - pc - j1 * (n >> s))
        y = R.choice(F)
        mi = max(mi, sum(bad({**D, x: y}, c, L, v0, cut, empty, one) for x in X) - (n >> c) * (1 if one else j))
    print(nm, k, 'excess over the bound: wired', mw, 'other', mu, 'inverse', mi)
