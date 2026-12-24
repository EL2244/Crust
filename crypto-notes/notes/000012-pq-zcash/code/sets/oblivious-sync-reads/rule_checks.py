# What our schemes would leak or miss without some of their rules, on toy linear models (K=2, Q=2^96, q=2^32).
import random

random.seed(3)
Q, q, K, k, v = 2**96, 2**32, 2, 2, 6
R = random.randrange
mat = lambda a, b, M: [[R(M) for _ in range(b)] for _ in range(a)]
mul = lambda x, A, M: [sum(x[i] * A[i][j] for i in range(len(x))) % M for j in range(len(A[0]))]


def solve(A, y, M):
    W = [[A[i][j] for i in range(len(A))] + [y[j]] for j in range(len(y))]
    n = len(A)
    for c in range(n):
        p = next(i for i in range(c, len(W)) if W[i][c] & 1)
        W[c], W[p] = W[p], W[c]
        iv = pow(W[c][c], -1, M)
        W[c] = [x * iv % M for x in W[c]]
        for i in range(len(W)):
            if i != c:
                m = W[i][c]
                W[i] = [(x - m * z) % M for x, z in zip(W[i], W[c])]
    return [W[i][n] for i in range(n)]


add = lambda M, *a: [sum(z) % M for z in zip(*a)]
neg = lambda a: [-x for x in a]
# Section 6, two messages for one epoch with different randomness: a shared mask th gives r-r2, independent masks do
# not.
for rule in (0, 1):
    ok = 0
    for _ in range(5):
        M = mat(K, 18, Q)
        th = mat(2, 18, Q)
        r, r2 = mat(2, K, Q)
        ok += solve(M, add(Q, mul(r, M, Q), neg(th[0]), neg(mul(r2, M, Q)), th[rule]), Q) == add(Q, r, neg(r2))
    print('two masks' if rule else 'one mask', 'on two messages, r-r2:', ok, 'of 5')
# Section 6, one epoch under two parameter sets: a shared mask gives both secrets. The rule derives the mask from pp.
for rule in (0, 1):
    ok = 0
    for _ in range(5):
        h = mat(2, 12, Q)
        th = mat(2, 12, Q)
        r = [R(Q), R(Q)]
        dl = [[(r[i] * a - b) % Q for a, b in zip(h[i], th[i * rule])] for i in (0, 1)]
        ok += solve([h[0], neg(h[1])], add(Q, dl[0], neg(dl[1])), Q) == r
    print('with rule' if rule else 'without rule', 'parameter change r,r2:', ok, 'of 5')
# A wallet that gives labels for uncertified matrices, here 2^j times a unit vector, reveals s bit by bit.
s = [R(q) for _ in range(k)]
g = [0] * k
for i in range(k):
    for j in range(32):
        rho = R(q)
        lab = lambda x: (((x << (31 - j)) + rho + q // 32) % q) >> 28
        if lab(s[i]) != lab(g[i]):
            g[i] += 1 << j
print('s from labels on uncertified matrices:', g == s)
# The rounding margin must be gam times the noise N at the root, or the list can miss the true label.
N, gam = 2**10, 64
D = 4 * gam * N
for E in (N, gam * N):
    print(
        'margin',
        E // N,
        'N: true label missing',
        sum(
            (lambda x, v: x // D not in ((v - E) // D, (v + E) // D))(x, x + N * sum(R(2) for _ in range(gam)))
            for x in [R(q) for _ in range(2000)]
        ),
        'of 2000',
    )
# Section 3, an index used twice: given bits(xi)-bits(xi') for xi=r*h and xi'=u*h, recover the seal secrets r and u,
# low bit first. A run succeeds if at most four candidates remain and the true pair is among them.
random.seed(1)
LQ = 192
Q = 1 << LQ
ok = 0
for _ in range(20):
    h = [random.randrange(Q) for _ in range(40)]
    r, u = random.randrange(Q), random.randrange(Q)
    df = [[((x * r % Q) >> j & 1) - ((x * u % Q) >> j & 1) for j in range(LQ)] for x in h]
    c = [(0, 0)]
    for j in range(LQ):
        c = [(a | p << j, b | w << j) for a, b in c for p in (0, 1) for w in (0, 1)]
        c = [(a, b) for a, b in c if all((x * a >> j & 1) - (x * b >> j & 1) == d[j] for x, d in zip(h, df))][:64]
    ok += (r, u) in c and len(c) <= 4
print('seal secrets from a reused index:', ok, 'of 20')
