# Best cheater on a fold over GF(16), 3 index bits, one child with a sub-cube claim, three random tables, defects from
# {0,1,2,7}; mutants.
import itertools, random
from fractions import Fraction as Fr


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a >> 4:
            a ^= 0x13
    return r


q = 16
M2 = [[mul(a, b) for b in range(q)] for a in range(q)]
X = lambda a, b: M2[a][b]


def fold(t, y):
    return [t[i] ^ X(y, t[i] ^ t[i + 1]) for i in range(0, len(t), 2)]


def dot(a, b):
    s = 0
    for x, y in zip(a, b):
        s ^= X(x, y)
    return s


def best(c, w, M, late):  # max chance that F2 and the decider both pass; all messages tried
    if len(M) == 1:
        return Fr(X(w[0], M[0]) == c)
    if c == dot(w, M):
        return Fr(1)
    k = (len(M), c ^ dot(w, M), late)
    if k in memo and random.random() > 0.002:
        return memo[k]
    nx = {}
    # defect 1 stands for every nonzero defect: the cheater picks any quadratic error e with e(0)+e(1) = defect,
    # whatever the tables, and scaling e keeps its roots; the assert spot-checks this
    for y in range(q):
        a, b = fold(w, y), fold(M, y)
        t = dot(a, b)
        nx[y] = (t, best(t ^ 1, a, b, late))
    o = 0
    for h0 in range(q):
        for h2 in range(q):
            v = [(1 if h0 ^ X(y, c ^ h2) ^ X(X(y, y), h2) == nx[y][0] else nx[y][1]) for y in range(q)]
            o = max(o, max(v) if late else sum(v) / Fr(q))
    assert memo.setdefault(k, o) == o
    return o


memo = {}
random.seed(1)
res = {}
for mut in ['-', 'pad after coin', 'v1 after mu', 'one power twice', 'no 1+p beyond range']:
    top = 0
    for _ in range(3):
        M = [random.randrange(q) for _ in range(8)]
        W = [[random.randrange(1, q) for _ in range(4)] + [0] * 4] + [
            [random.randrange(1, q) for _ in range(8)] for _ in range(2)
        ]
        tr = [dot(w, M) for w in W]
        if mut[:2] == 'no':
            W[0] = W[0][:4] * 2
        for d in itertools.product((0, 1, 2, 7), repeat=3):
            if d[0] == 0 and d[2] == 0 and (mut[:2] == 'v1' or d[1] == 0):
                continue
            if mut[:2] == 'no':
                d = (dot(W[0], M) ^ tr[0], 0, 0)
            if not any(d):
                continue
            s = 0
            for mu in range(q):
                p = [1, mu, mu if mut[:3] == 'one' else X(mu, mu)]
                e = list(d)
                if mut[:2] == 'v1' and mu:
                    e[1] = next(z for z in range(q) if X(z, mu) == e[0] ^ X(p[2], e[2]))
                w = [X(p[0], a) ^ X(p[1], b) ^ X(p[2], c) for a, b, c in zip(*W)]
                c = dot(p, [a ^ b for a, b in zip(tr, e)])
                k = (tuple(w), tuple(M), c == dot(w, M), mut[:3] == 'pad')
                if k not in res:
                    res[k] = best(c, w, M, k[3])
                s += res[k]
            top = max(top, s / q)
    print('fold', mut, 'best', float(top), 'bound 1-(1-2/q)^4 =', 1 - (1 - 2 / q) ** 4)
