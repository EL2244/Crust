# Total degree a = a1+a2: B(U) by brute force against the complement of the greedy basis of the matroid union M v M on
# R'.
# usage: p m a1 a2 n0 cases; a2 = 0 is a control; at a1 = a2 = 2 the runs go beyond the hypothesis n0 < 2^(a1-1)
import sys
from labels import *


def rank(M, p):
    return len(rowpiv(np.array(M), p)[0]) if len(M) else 0


def run(p, m, a1, a2, n0, trials):
    a = a1 + a2
    mon = lambda d: [e for e in itertools.product(range(d + 1), repeat=m) if sum(e) <= d]
    A = mon(a)
    ix = {e: i for i, e in enumerate(A)}
    A1 = mon(a1)
    A2 = mon(a2)
    ev = lambda z, M: np.array([np.prod([pow(x, k, p) for x, k in zip(z, e)]) % p for e in M], dtype=np.int64)
    cube = list(itertools.product((0, 1), repeat=m))
    E = [ev(w, A) for w in cube]
    E1 = [ev(w, A1) for w in cube]
    r = random.Random(3)
    n = bad = miss = ne = 0
    for trial in range(trials):
        pts = [
            r.choice(cube) if r.random() < 0.7 else tuple(r.choice([0, 1, r.randrange(p)]) for _ in range(m))
            for _ in range(n0)
        ]
        U = [sum(r.choice([0, 1, r.randrange(p)]) * ev(z, A) for z in pts) % p for _ in range(r.randrange(1, n0 + 1))]
        ru = rank(U, p)
        Up = [np.array([u[ix[tuple(x + y for x, y in zip(e, f))]] for e in A1]) for u in U for f in A2]
        piv = rowpiv(np.array(Up), p)[0]
        Up = [Up[i] for i in piv]
        Rp = [w for w in range(len(cube)) if Up and inspan(Up, E1[w], p)]
        rk = lambda Y: rank(U + [E[w] for w in Y], p) - ru
        pool = sorted(set([cube.index(z) for z in pts if z in cube] + r.sample(range(len(cube)), 3) + Rp))
        val = {Y: len(Y) - 2 * rk(Y) for k in range(len(pool) + 1) for Y in itertools.combinations(pool, k)}
        h = lambda w0: max(v for Y, v in val.items() if all(w >= w0 for w in Y))
        B = {w for w in pool if h(w) > h(w + 1)}
        ind = lambda Y: rk(Y) == len(Y)

        def ind2(Y):
            return any(
                ind([y for i, y in enumerate(Y) if s >> i & 1]) and ind([y for i, y in enumerate(Y) if not s >> i & 1])
                for s in range(2 ** len(Y))
            )

        bas = []
        B2 = set()
        for w in sorted(Rp, reverse=True):
            if ind2(bas + [w]):
                bas.append(w)
            else:
                B2.add(w)
        n += 1
        ne += len(B) > 0
        bad += B != B2
        miss += len(Rp) > n0
    print(
        'p',
        p,
        'm',
        m,
        'a1',
        a1,
        'a2',
        a2,
        'n0',
        n0,
        'cases',
        n,
        'nonempty',
        ne,
        'B mismatch',
        bad,
        '|R\'|>n0',
        miss,
        flush=True,
    )


a = list(map(int, sys.argv[1:]))
run(*a)
