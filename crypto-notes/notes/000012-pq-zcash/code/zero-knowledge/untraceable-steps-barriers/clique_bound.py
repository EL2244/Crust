# Checks of the counting steps of Section 4: the inequality in the proof of Theorem 14 (one face per member),
# its conclusion on concrete rules for choosing partners, and the tokens that cuts need in trees and forests.
import random
import numpy as np

print('Theorem 14, r = 1: least ratio of (tau-1)/(nbar+1) E max(k-1,0) to mu^2 pbar/3p, for p >= 1/2 (must be >= 1)')
least = 9
for n in (16, 20, 64, 100, 910, 1024):
    for tau in range(max(3, (n + 1) // 2), n):
        u = n - tau
        for mu in (0.01, 0.05, 0.1, 0.3, 0.5, 0.7, 1):
            a = mu / (tau - 1)
            excess = (u + 1) * a - 1 + (1 - a) ** (u + 1)  # E max(k-1,0) for k binomial (u+1, a)
            least = min(least, (tau - 1) / (u + 1) * excess / (mu * mu * u / (3 * tau)))
print(f'  {least:.3f}')

print('Share mu of members whose partner survives a redraw of the rest of the pool, except with probability delta.')
print('n = 910; rules: nearest name, four-way trie; bound 3 delta p/pbar')
rng = np.random.default_rng(2)
n = 910
for p in (0.5, 0.9, 0.99):
    tau = int(p * n)
    u = n - tau
    near = 1 - (1 - 2 * np.abs(rng.random((40000, tau - 1)) - 0.5).min(1)) ** u
    cell = []
    # the member sits at 0; its face is the least cell with 2 to 4 names
    for x in rng.random((8000, tau - 1)):
        k = 0
        while (x < 4.0**-k).sum() + 1 > 4:
            k += 1
        width = 4.0 ** -k if (x < 4.0**-k).any() else 4.0 ** -(k - 1)
        cell.append(1 - (1 - width) ** u)
    cell = np.array(cell)
    for d in (1e-3, 1e-2, 1e-1):
        print(
            f'  p {p} delta {d}: nearest {(near < d).mean():.4f}, trie {(cell < d).mean():.4f}, bound {min(1, 3*d*p/(1-p)):.3f}'
        )


def random_rule(n, tau, letters, seed):
    """Releases have types from a random alphabet, and a random symmetric rule picks a partner or none."""
    R = random.Random(seed)
    u = n - tau
    pr = [R.random() ** R.choice((1, 4, 9)) for _ in range(letters)]
    pr = [x / sum(pr) for x in pr]
    score = [R.random() for _ in range(letters)]
    mode = R.randrange(4)

    def partner(X):
        if mode == 0:
            return min(X, key=lambda x: (score[x[0]], x[1]))
        if mode == 1:
            types = [t for t, _ in X]
            return min((x for x in X if types.count(x[0]) == 1), key=lambda x: score[x[0]], default=None)
        if mode == 2:
            return min((x for x in X if pr[x[0]] < 1.5 / n), key=lambda x: (pr[x[0]], x[1]), default=None)
        h = sum(t for t, _ in X) % letters
        return min(X, key=lambda x: ((x[0] - h) % letters, x[1]))

    draw = lambda m: [(t, R.random()) for t in R.choices(range(letters), pr, k=m)]
    errs = []
    for _ in range(200):
        X = draw(tau - 1)
        k = partner(X)
        errs.append(1.0 if k is None else sum(partner(X + draw(u)) != k for _ in range(200)) / 200)
    return max(sum(x < d for x in errs) / len(errs) / (3 * d * tau / u) for d in (0.01, 0.03, 0.1, 0.2))


print('Random rules: largest ratio of mu to the bound (must be <= 1)')
for n, tau in ((20, 10), (20, 16), (40, 36)):
    print(f'  n {n} tau {tau}: {max(random_rule(n, tau, A, s) for A in (8, 40, 200) for s in range(8)):.2f}')

print('Binary tree of deterministic merges: one XOR per merge proof lets Up cut any one member, given its token')
R = random.Random(1)
table = {}
merge = lambda *k: table.setdefault(k, R.getrandbits(64))
for d in (3, 6, 9):
    L = [[R.getrandbits(64) for _ in range(2**d)]]
    while len(L[-1]) > 1:
        L.append([merge(L[-1][j], L[-1][j + 1]) for j in range(0, len(L[-1]), 2)])
    xors = [[x[j] ^ x[j + 1] for j in range(0, len(x), 2)] for x in L[:-1]]
    ok = True
    for b in range(2**d):
        v = L[0][b]
        for h in range(d):
            i = b >> h
            s = xors[h][i >> 1] ^ v
            ok &= s == L[h][i ^ 1]
            v = merge(*((s, v) if i & 1 else (v, s)))
    print(f'  tau {2**d}: all siblings recovered {ok}, XORs {sum(map(len, xors))}')

print('Random forests: tokens guessed while Up is given the unknown members one at a time, less tau-1 (least value)')
R = random.Random(1)
least = 9
for _ in range(4000):
    n = R.randrange(2, 40)
    parent, kids, tops, k = {}, {}, list(range(n)), n
    while len(tops) > 1 and R.random() < 0.93:
        kids[k] = R.sample(tops, min(len(tops), R.choice((1, 2, 2, 3, 4))))
        for x in kids[k]:
            parent[x] = k
            tops.remove(x)
        tops.append(k)
        k += 1

    def above(a):
        out = [a]
        while out[-1] in parent:
            out.append(parent[out[-1]])
        return out

    A = {a: above(a) for a in range(n)}
    have, guesses = set(), 0
    known = lambda x: x in have or (x in kids and all(known(y) for y in kids[x]))
    while unknown := [a for a in range(n) if a not in have]:
        b = R.choice(unknown)
        have.add(b)
        for a in range(n):
            if a != b:  # the cut of b evaluates some token above a that is free of b
                free = [x for x in A[a] if x not in A[b]]
                x = free[-1] if R.random() < 0.8 else R.choice(free)
                guesses += not known(x)
                have.add(x)
    least = min(least, guesses - (n - 1))
print(f'  {least}')
