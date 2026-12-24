# Small cases of the counting bound (Lemma 2) and of the cap on live notes (Theorem 3(d)).
import itertools as it, random
from math import log2 as L
from collections import Counter as C

R = random.Random(5)
H = lambda c: (lambda t: -sum(v / t * L(v / t) for v in c.values() if v > 0))(sum(c.values()))
d = lambda a, b: (a * L(a / b) if a else 0) + ((1 - a) * L((1 - a) / (1 - b)) if a < 1 else 0)
# counting bound on random small states
bad = 0
for _ in range(400):
    K, n, S = R.choice((4, 5, 6)), 3, R.choice((2, 5, 12, 30))
    A = [set(R.sample(range(K), R.randint(1, K - 1))) for _ in range(S)]
    st = {
        k: max(range(S), key=lambda s: (sum(x in A[s] for x in k), R.random())) for k in it.product(range(K), repeat=n)
    }
    p = sum(x in A[s] for k, s in st.items() for x in k) / n / len(st)
    e = sum(len(A[s]) for s in st.values()) / K / len(st)
    bad += p >= e and H(C(st.values())) < n * d(p, e) - 1e-9
print('counting bound violations', bad, '/400')


# cap on live notes, random issuance and fees, v0=2 so that dust exists
def mx(fl, v0):
    S = {()}
    for f in fl:
        T = set()
        for s in S:
            for I in [()] + [(i,) for i in range(len(s))] + list(it.combinations(range(len(s)), 2)):
                t = sum(s[i] for i in I) + f
                if t >= 0:
                    for x in range(t // 2 + 1):
                        T.add(tuple(sorted([y for i, y in enumerate(s) if i not in I] + [y for y in (x, t - x) if y])))
        S = T
    return max(sum(y >= v0 for y in s) for s in S)


up = eq = n = 0
while n < 150:
    fl = [R.choice((0, 0, 0, 3, 5, -2, -4, -7)) for _ in range(5)]
    fl[0] = R.randint(4, 10)
    cs = list(it.accumulate(fl))
    if min(cs) < 0 or max(cs) > 13:
        continue
    try:
        m = mx(fl, 2)
    except ValueError:
        continue
    u = 0
    for f, v in zip(fl, cs):
        u = min(u + 1 + (f > 0), v // 2)
    if m < u:
        print('cap not attained', fl, m, u)
    n += 1
    up += m > u
    eq += m == u
print('cap exceeded', up, 'attained', eq, '/150')
