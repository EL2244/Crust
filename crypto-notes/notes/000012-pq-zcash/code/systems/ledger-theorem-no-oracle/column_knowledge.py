# Column knowledge on GF(7): for sampled oracles (pieces of codewords, noise), ALL instances, challenges, messages and
# sets A. Also: a* below k' must fail.
import random, sys
from toy_iop import *


def rf(R):
    ps = [(R.choice(LIN), R.choice(LIN)) for _ in range(R.randint(1, 3))]
    f = []
    for q in range(l):
        a, b = R.choice(ps)
        f.append((TL[a][q], TL[b][q]) if R.random() < 0.85 else (R.randrange(p), R.randrange(p)))
    return f


def run(a, n, seed):
    R = random.Random(seed)
    e3 = cov(a - 1)
    chk = bad = chk2 = bad2 = 0
    m1 = m2x = 0
    for _ in range(n):
        f = rf(R)
        b1 = B1(f, a)
        m1 = max(m1, len(b1))
        for g in set(range(p)) - b1:
            for m2 in LIN:
                S = [q for q in range(l) if TL[m2][q] == comb(f[q], g)]
                if len(S) < 2:
                    continue
                for r in range(p):
                    for m3 in QU:
                        P = [q for q in S if TQ[m3][q] == psi(f[q], r)]
                        if len(P) < 2:
                            continue
                        for x2 in range(p):
                            X = ((m3[0] - r * x2) % p, x2)
                            b2 = B2(X, f, g, m2, a)
                            m2x = max(m2x, len(b2))
                            if r in b2:
                                continue
                            c = (X, g, m2, r, m3)
                            for nA in range(2, len(P) + 1):
                                for A in combinations(P, nA):
                                    if len(acc(c, f, A)) / len(RH) > e3:
                                        chk += 1
                                        bad += not wit(X, dec(c, {q: f[q] for q in A}))
                            if len(acc(c, f, range(l))) / len(RH) > e3:
                                G = R.sample(P, R.randint(k, len(P)))
                                cols = {q: f[q] for q in G}
                                o = [q for q in range(l) if q not in G]
                                R.shuffle(o)
                                for q in o[: len(G) - k]:
                                    oth = [v for v in LIN if v != f[q] and ok(c, q, v)]
                                    if oth:
                                        cols[q] = R.choice(oth)
                                chk2 += 1
                                bad2 += not wit(X, decp(c, cols))
    print(
        'a*',
        a,
        'eps3',
        round(e3, 3),
        'oracles',
        n,
        'max|B1|',
        m1,
        'max|B2|',
        m2x,
        'CK cases',
        chk,
        'failures',
        bad,
        'CK+ cases',
        chk2,
        'failures',
        bad2,
        flush=True,
    )


for a in (3, 4, 5, 2):
    run(a, 60, a)
