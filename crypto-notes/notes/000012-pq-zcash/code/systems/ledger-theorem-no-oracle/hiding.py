# Perfect hiding of the masked IOP. Exhaustive: GF(5), k0=1, t=1, relation x0^2=X; law of the view for both witnesses
# against the simulator. Rank test for larger t. Control: shift k0+1 instead of k0.
from itertools import product
from collections import Counter
import random


def ev(c, z, p):
    return sum(a * pow(z, i, p) for i, a in enumerate(c)) % p


p = 5
X = 4
bad = 0
for g1, g2, g3, r2, z in product((0, 2), (1, 3), (0, 4), (1, 3), (1, 2, 4)):
    L = []
    for w in (2, 3):
        C = Counter()
        for a, m0, m1, b1, c0, c1 in product(range(p), repeat=6):
            F, M, A, B = (w, a), (m0, m1), (0, b1), (c0, c1)
            m2 = tuple((M[i] + g1 * F[i] + g2 * A[i] + g3 * B[i]) % p for i in (0, 1))
            m3 = ((r2 * w * w) % p, (r2 * 2 * w * a + b1 + c0) % p, (r2 * a * a + c1) % p)
            C[(m2, m3, tuple(ev(c, z, p) for c in (F, M, A, B)))] += 1
        L.append(C)
    S = Counter()
    for u0, u1, v1, v2, f, b in product(range(p), repeat=6):
        m3 = (r2 * X % p, v1, v2)
        a = (ev(m3, z, p) - r2 * f * f - z * b) % p
        S[((u0, u1), m3, (f, (ev((u0, u1), z, p) - g1 * f - g2 * a - g3 * b) % p, a, b))] += 1
    bad += not (L[0] == L[1] == S)
print('exhaustive: challenge tuples with a different law', bad, 'of 48')


def rank(M, p):
    r = 0
    M = [x[:] for x in M]
    for c in range(len(M[0])):
        q = next((i for i in range(r, len(M)) if M[i][c]), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        iv = pow(M[r][c], -1, p)
        for i in range(r + 1, len(M)):
            if M[i][c]:
                k = M[i][c] * iv
                M[i] = [(x - k * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


p = 101
R = random.Random(1)
for k0, t, J in ((1, 2, 3), (3, 2, 2), (4, 5, 4), (6, 3, 3)):
    for sh in (k0, k0 + 1):
        k = k0 + t
        kp = k + J * sh
        Z = R.sample(range(1, p), t)
        rows = [[1 if d - j * sh == i else 0 for j in range(J + 1) for i in range(k)] for d in range(kp)]
        rows += [
            [pow(z, i, p) if jj == j else 0 for jj in range(J + 1) for i in range(k)]
            for j in range(1, J + 1)
            for z in Z
        ]
        print('k0,t,J', k0, t, J, 'shift', sh, 'rank', rank(rows, p), 'needed', kp + J * t)
