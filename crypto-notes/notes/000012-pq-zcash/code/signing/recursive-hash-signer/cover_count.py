# exact toy of the cover and count steps for fixed functions: nR keys, G counters searched, G2 >= G accepted, cap C
# tries, Q messages, q0 queries
import random, itertools
from fractions import Fraction as F
from functools import lru_cache
from math import comb

random.seed(5)
nR, G, G2, C, nM, Q = 3, 2, 3, 3, 3, 2
bad = dict(sim=0, win=0, count=0, ineq=0)
n = cov = over = 0
for rep in range(400):
    # (test bit, I, J0, J1)
    H = {
        (r, g, m): (random.randrange(3) > 0, random.randrange(2), random.randrange(2), random.randrange(2))
        for r in range(nR)
        for g in range(G2)
        for m in range(nM)
    }
    least = lambda r, m: next((g for g in range(G) if not H[r, g, m][0]), None)

    def tau(r, m, g):
        s = least(r, m)
        return g if s is None else (s if g == 0 else 0 if g == s else g)

    Map = lambda r, g, m: (lambda d: {(d[0], d[1], 0, d[2]), (d[0], d[1], 1, d[3])})(H[r, tau(r, m, g), m])
    p = min(F(sum(least(r, m) is not None for r in range(nR)), nR) for m in range(nM))
    for q0 in (2, 3, 4, 5):
        for ms in itertools.permutations(range(nM), Q + 1):
            pc = pw = po = 0
            for Rs in itertools.product(range(nR), repeat=C * Q):
                op = set()
                tries = 0
                U = set()
                asked = set()
                ans = []
                real = []
                for i, m in enumerate(ms[:Q]):
                    t = next(
                        (t for t in range(C * G) if not H[Rs[C * i + t // G], t % G, m][0]), None
                    )  # Sign: least G j + g
                    real.append(None if t is None else (Rs[C * i + t // G], t % G))
                    if t is not None:
                        d = H[Rs[C * i + t // G], t % G, m]
                        op |= {(d[1], 0, d[2]), (d[1], 1, d[3])}
                    a = None
                    for j in range(C):  # reduction: ask (0,m)
                        tries += 1
                        r = Rs[C * i + j]
                        if tries <= q0:
                            U |= Map(r, 0, m)
                            asked.add((r, 0, m))
                        if not next(iter(Map(r, 0, m)))[0]:
                            a = (r, tau(r, m, 0))
                            break
                    ans.append(a)
                bad['sim'] += ans != real
                m = ms[Q]
                n += 1
                f = next(
                    (
                        (r, g)
                        for r in range(nR)
                        for g in range(G2)
                        if not H[r, g, m][0]
                        and {(H[r, g, m][1], 0, H[r, g, m][2]), (H[r, g, m][1], 1, H[r, g, m][3])} <= op
                    ),
                    None,
                )
                o = tries > q0
                po += o
                if f:
                    pc += 1
                    w = (f[0], tau(f[0], m, f[1]), m) not in asked and Map(f[0], tau(f[0], m, f[1]), m) <= U
                    if not o:
                        pw += w
                        bad['win'] += not w
            cov += pc
            over += po
            bad['ineq'] += pc > pw + po
            bad['count'] += F(po, nR ** (C * Q)) > sum(comb(q0, k) * p**k * (1 - p) ** (q0 - k) for k in range(Q))
    if n > 2500000:
        break
print('runs', n, 'covers', cov, 'overruns', over, 'failures', bad)
assert not any(bad.values())
# adaptive choice of messages: worst overrun against the binomial
viol = 0
tot = 0
for ps in itertools.product([F(1, 4), F(1, 3), F(1, 2), F(3, 4)], repeat=3):
    for Q_, C_, q0 in itertools.product((1, 2, 3), (2, 3, 5), range(1, 9)):

        @lru_cache(None)
        def V(left, used, t):  # choose next message
            if left == 0:
                return F(0)
            return max(W(left, used | 1 << i, t, i, 0) for i in range(3) if not used >> i & 1)

        @lru_cache(None)
        def W(left, used, t, i, j):
            if j == C_:
                return V(left - 1, used, t)
            if t + 1 > q0:
                return F(1)
            return ps[i] * V(left - 1, used, t + 1) + (1 - ps[i]) * W(left, used, t + 1, i, j + 1)

        p = min(ps)
        tot += 1
        viol += V(Q_, 0, 0) > sum(comb(q0, k) * p**k * (1 - p) ** (q0 - k) for k in range(min(Q_, q0 + 1)))
print('adaptive cases', tot, 'above binomial', viol)
# tweak words: r < 2^15 keeps (s,l,r,gamma) decodable; largest r used
print(
    'max r',
    1024 * 25 + 255,
    'max ad',
    7 + 16 * 1023 + 2**14 * (2**15 - 1) < 2**32,
    'alias at r=2^18',
    4 + 2**14 * 2**18 == 4 + 2**32,
)
