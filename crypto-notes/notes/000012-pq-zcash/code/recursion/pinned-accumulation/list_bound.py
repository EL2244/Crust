# interpolation list bound in characteristic 2 with caps and partial windows (GF(2^8), gamma=x, poly 0x11d)
import numpy as np, itertools, random
from math import comb

E = [0] * 510
Lg = [0] * 256
x = 1
for i in range(255):
    E[i] = E[i + 255] = x
    Lg[x] = i
    x <<= 1
    if x & 256:
        x ^= 0x11D
mul = lambda a, b: 0 if a == 0 or b == 0 else E[Lg[a] + Lg[b]]
pw = lambda a, n: 1 if n == 0 else (0 if a == 0 else E[Lg[a] * n % 255])
MT = np.array([[mul(a, b) for b in range(256)] for a in range(256)], dtype=np.uint8)
N = 16
xs = [16 + i for i in range(N)]
m = s = 2


def ev(f, x):
    r = 0
    for c in reversed(f):
        r = mul(r, x) ^ c
    return r


def setup(k, l, cap, D, W):
    B = [b for b in itertools.product(range(cap + 1), repeat=s) if sum(b) <= l]
    mon = [(a, b) for b in B for a in range(D - (k - 1) * sum(b) + 1)]
    con = sum(max(mu - sum(b[i] for i in range(s) if 0 <= i + j < m), 0) for j, mu in W.items() for b in B)
    return B, mon, con


def trial(k, l, cap, D, W, A, seed):
    random.seed(seed)
    B, mon, con = setup(k, l, cap, D, W)
    fs = [[random.randrange(256) for _ in range(k)] for _ in range(N // A)]
    u = [
        [ev(fs[i // A], mul(x, E[j])) if i // A < len(fs) else random.randrange(256) for j in range(m)]
        for i, x in enumerate(xs)
    ]
    rows = []
    for i, x in enumerate(xs):
        for j, mu in W.items():
            pt = mul(x, E[j % 255])
            y = [u[i][t + j] if 0 <= t + j < m else 0 for t in range(s)]
            for b in B:
                for a in range(mu - sum(b[t] for t in range(s) if 0 <= t + j < m)):
                    r = []
                    for ea, eb in mon:
                        c = comb(ea, a) & 1
                        for t in range(s):
                            c &= comb(eb[t], b[t])
                        if c:
                            c = pw(pt, ea - a)
                            for t in range(s):
                                c = mul(c, pw(y[t], eb[t] - b[t]))
                        r.append(c)
                    rows.append(r)
    M = np.array(rows, dtype=np.uint8)
    r = 0
    piv = []
    for c in range(M.shape[1]):
        z = np.nonzero(M[r:, c])[0]
        if len(z) == 0:
            continue
        M[[r, r + z[0]]] = M[[r + z[0], r]]
        M[r] = MT[E[255 - Lg[int(M[r, c])]], M[r]]
        col = M[:, c].copy()
        col[r] = 0
        M ^= MT[col[:, None], M[r][None, :]]
        piv.append(c)
        r += 1
        if r == M.shape[0]:
            break
    fr = [c for c in range(len(mon)) if c not in set(piv)]
    v = np.zeros(len(mon), dtype=np.uint8)
    for c in fr:
        v[c] = random.randrange(1, 256)
    for i, c in enumerate(piv):
        v[c] = np.bitwise_xor.reduce(MT[M[i, fr], v[fr]])

    def R0(f):
        for x in range(1, D + 2):
            t = 0
            a0 = ev(f, x)
            a1 = ev(f, mul(2, x))
            for cf, (ea, eb) in zip(v, mon):
                t ^= mul(mul(int(cf), pw(x, ea)), mul(pw(a0, eb[0]), pw(a1, eb[1])))
            if t:
                return False
        return True

    return len(rows), N * con, len(mon), [R0(f) for f in fs]


best = []
k = 4
for l in range(6, 15):
    for cap in range(4, l + 1):
        for mu0 in range(2, 7):
            W = {-1: 1, 0: mu0, 1: 1}
            D = (k - 1) * l
            B, mon, con = setup(k, l, cap, D, W)
            if len(mon) > N * con:
                best.append((D // (mu0 + 2) + 1, len(mon), l, cap, mu0))
best.sort()
print(best[:4])
A, _, l, cap, mu0 = best[0]
W = {-1: 1, 0: mu0, 1: 1}
D = (k - 1) * l
for sd in (1, 2):
    print('seed', sd, 'agreement', A, trial(k, l, cap, D, W, A, sd))
print('seed 3 agreement', A - 1, trial(k, l, cap, D, W, A - 1, 3))
