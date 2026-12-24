# Completeness and optimal cheating probability of the fold lookup on sampled tables over GF(5).
import itertools, random

random.seed(1)
print("== fold lookup, GF(5), m=2, exhaustive over all messages and challenges")
p = 5
m = 2


def fold(f, r):
    n = len(f) // 2
    return [(f[i] + r * (f[n + i] - f[i])) % p for i in range(n)]


idx = lambda z: int("".join(map(str, z)) or "0", 2)
worst = 0
cb = 0
for _ in range(300):
    T0 = [random.randrange(p) for _ in range(4)]
    T1 = [random.randrange(p) for _ in range(4)]
    for z in itertools.product((0, 1), repeat=m):
        pad = [random.randrange(p) for _ in range(m)]
        sg = sum(a * b for a, b in zip(z, pad)) % p

        def ok(R, b, es, rs, v):
            return (
                R[0]
                + b * R[1]
                + sg
                - sum(r * q for r, q in zip(rs, pad))
                - sum(x * y for x, y in zip(es, z))
                - v
                + sum(r * x for r, x in zip(rs, es))
            ) % p == 0

        def game(R, b, f, es, rs):
            if len(es) == m:
                return 1.0 if ok(R, b, es, rs, f[0]) else 0.0
            return max(sum(game(R, b, fold(f, r), es + [x], rs + [r]) for r in range(p)) / p for x in range(p))

        for b, r1, r2 in itertools.product(range(p), repeat=3):
            f = [(x + b * y) % p for x, y in zip(T0, T1)]
            es = []
            for i, r in enumerate((r1, r2)):
                n = len(f) // 2
                j = idx(z[i + 1 :])
                es.append((f[n + j] - f[j] + pad[i]) % p)
                f = fold(f, r)
            cb += not ok((T0[idx(z)], T1[idx(z)]), b, es, [r1, r2], f[0])
        if _ < 12:
            R = (random.randrange(p), random.randrange(p))
            if R != (T0[idx(z)], T1[idx(z)]):
                worst = max(
                    worst, sum(game(R, b, [(x + b * y) % p for x, y in zip(T0, T1)], [], []) for b in range(p)) / p
                )
print(
    "completeness failures",
    cb,
    "best cheating prover",
    round(worst, 4),
    "1-(1-1/p)^(m+1)",
    round(1 - (1 - 1 / p) ** 3, 4),
)
