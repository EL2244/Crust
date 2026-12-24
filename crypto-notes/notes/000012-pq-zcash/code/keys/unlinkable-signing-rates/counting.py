# Small cases of the counting steps in Theorem 6, and of the product bound behind Theorem 7
import itertools, random
from fractions import Fraction as Fr

bad = 0
cnt = 0
# two accounts; cells: Y0 (2), Y1 (2), common (2); N uses each, v<=3
Q = 2
for N in (2, 3):
    for v in (2, 3):
        S = [
            [frozenset(c) for k in range(v + 1) for c in itertools.combinations(Y + [4, 5], k)]
            for Y in ([0, 1], [2, 3])
        ]
        for a in itertools.combinations_with_replacement(S[0], N):
            sa = Fr(sum(len(x & y) for x, y in itertools.permutations(a, 2)), N * (N - 1))
            for r in (1, 2):
                n = sum(len(x & {0, 1}) >= r for x in a)  # same side
                sh = sum(bool(x & y & {0, 1}) for x, y in itertools.permutations(a, 2))
                if sh < Fr(n * n * r, Q) - n:
                    bad += 1
            for b in itertools.combinations_with_replacement(S[1], N):
                sb = Fr(sum(len(x & y) for x, y in itertools.permutations(b, 2)), N * (N - 1))
                cr = Fr(sum(len(x & y) for x in a for y in b), N * N)
                for r in (1, 2):
                    p = Fr(sum(len(x & {0, 1}) >= r for x in a) + sum(len(x & {2, 3}) >= r for x in b), 2 * N)
                    cnt += 1
                    if (sa + sb) / 2 - cr < p * p * r * r / Q - Fr(v, N - 1):
                        bad += 1
print('two accounts: cases', cnt, 'bad', bad)
# U accounts, others may meet Y_u
R = random.Random(2)
bad = 0
for it in range(200000):
    U = R.randint(2, 6)
    N = R.randint(2, 6)
    Q = R.randint(1, 3)
    v = R.randint(1, 4)
    r = R.randint(1, min(Q, v))
    cells = list(range(U * Q + 2))
    us = []
    w = R.random()
    for u in range(U):
        row = []
        for i in range(N):
            s = set(R.sample(range(u * Q, u * Q + Q), r)) if R.random() < w else set()
            while len(s) < v and R.random() < 0.8:
                s.add(R.choice(cells))
            row.append(s)
        us.append(row)
    same = sum(len(x & y) for row in us for x, y in itertools.permutations(row, 2)) / (U * N * (N - 1))
    cross = sum(len(x & y) for a, b in itertools.permutations(us, 2) for x in a for y in b) / (U * (U - 1) * N * N)
    p = sum(len(x & set(range(u * Q, u * Q + Q))) >= r for u in range(U) for x in us[u]) / (U * N)
    if same - cross < (max(0, p * r * U - v) / (U - 1)) ** 2 / Q - v / (N - 1) - 1e-12:
        bad += 1
print('U accounts: bad', bad)
# The product bound of Lemma 11 in the setting of Theorem 7, for two runs and a fixed device view with cells G={0,1}.
# A is the set of cells of G that the runs check, and beta is the probability that a rival is accepted and checks no
# cell of G outside the view.
# Over pairs of accepted runs that share no cell outside G, E[prod 1/beta] should be at most 2^Q = 4.
mx = 0
for seed in range(400):
    R = random.Random(seed)
    tab = {}
    h = lambda k, m: tab.setdefault(k, R.randrange(m))
    n = 6
    G = {0: 0, 1: 1}

    def run(i, c, f):
        x = h((i, c), n)
        y = f[x]
        x2 = h((i, c, y), n)
        y2 = f[x2]
        x3 = h((i, c, y, y2), n)
        return h(('a', i, c, y, y2, f[x3]), 5) > 0, {x2, x3}, {x, x2, x3}

    F = [dict(G, **{}) for _ in range(16)]
    for j, f in enumerate(F):
        for k in range(4):
            f[2 + k] = (j >> k) & 1
    tot = Fr(0)
    for f in F:
        for c0 in range(3):
            for c1 in range(3):
                r0, r1 = run(0, c0, f), run(1, c1, f)
                if not (r0[0] and r1[0]) or (r0[2] & r1[2]) - set(G):
                    continue
                A = frozenset((r0[1] | r1[1]) & set(G))
                x = h(('k', A), n)
                x2 = h(('k', A, f[x]), n)
                L = set(A) | {x, x2}
                pr = Fr(1)
                for i in (0, 1):
                    FF = [g for g in F if all(g[z] == f[z] for z in L)]
                    b = Fr(
                        sum(1 for g in FF for c in range(3) if run(i, c, g)[0] and run(i, c, g)[1] & set(G) <= L),
                        3 * len(FF),
                    )
                    pr /= b
                tot += pr / (16 * 9)
    mx = max(mx, tot)
assert mx <= 4
print('product step: max', float(mx), '<= 4')
