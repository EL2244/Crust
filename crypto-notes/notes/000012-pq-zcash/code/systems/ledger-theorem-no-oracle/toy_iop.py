# The Reed-Solomon IOP over GF(7): 2 rows, k=2, k'=3, 6 points in 2 strata of 3. Relation: F1(0)^2=x1, F1(0)F2(0)=x2.
from itertools import product, combinations

p = 7
Z = [1, 2, 3, 4, 5, 6]
l = 6
k = 2
kp = 3
ST = [[0, 1, 2], [3, 4, 5]]
RH = list(product(*ST))
ev = lambda c, z: sum(a * z**i for i, a in enumerate(c)) % p
LIN = list(product(range(p), repeat=2))
QU = list(product(range(p), repeat=3))
TL = {c: tuple(ev(c, z) for z in Z) for c in LIN}
TQ = {c: tuple(ev(c, z) for z in Z) for c in QU}


def cov(a):
    return max(sum(all(q in A for q in r) for r in RH) for A in combinations(range(l), a)) / len(RH)


def fit(row, S):
    "the codeword equal to row on S (|S|>=k), or None"
    S = list(S)
    a, b = S[:2]
    s = (row[b] - row[a]) * pow(Z[b] - Z[a], -1, p) % p
    c = ((row[a] - s * Z[a]) % p, s)
    return c if all(TL[c][q] == row[q] for q in S) else None


comb = lambda col, g: (col[0] + g * col[1]) % p
psi = lambda col, r: (col[0] * col[0] + r * col[0] * col[1]) % p
wit = lambda X, F: F is not None and None not in F and F[0][0] ** 2 % p == X[0] and F[0][0] * F[1][0] % p == X[1]


def rows(f, S):
    return tuple(fit([c[j] if c else 0 for c in f], S) for j in (0, 1))


def B1(f, a):
    o = set()
    for g in range(p):
        w = [comb(c, g) for c in f]
        for c in LIN:
            S = [q for q in range(l) if TL[c][q] == w[q]]
            if len(S) >= a and any(None in rows(f, U) for n in range(a, len(S) + 1) for U in combinations(S, n)):
                o.add(g)
    return o


def B2(X, f, g, m2, a):
    S = [q for q in range(l) if TL[m2][q] == comb(f[q], g)]
    if len(S) < a:
        return set()
    F = rows(f, S)
    if None in F or wit(X, F):
        return set()
    return {r for r in range(p) if psi((F[0][0], F[1][0]), r) == (X[0] + r * X[1]) % p}


ok = lambda c, q, col: TL[c[2]][q] == comb(col, c[1]) and TQ[c[4]][q] == psi(col, c[3])
test = lambda c: c[4][0] == (c[0][0] + c[3] * c[0][1]) % p


def acc(c, f, A):
    return {r for r in RH if test(c) and all(q in A and ok(c, q, f[q]) for q in r)}


def dec(c, cols):
    S = [q for q in sorted(cols) if ok(c, q, cols[q])][:k]
    return rows([cols.get(q) for q in range(l)], S) if len(S) == k else None


def decp(c, cols):
    "unique decoding of each row with up to (n-k)//2 errors"
    n = len(cols)
    e = (n - k) // 2
    F = []
    for j in (0, 1):
        m = [cw for cw in LIN if sum(TL[cw][q] != cols[q][j] for q in cols) <= e]
        F.append(m[0] if len(m) == 1 and n >= k else None)
    return tuple(F)
