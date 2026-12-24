# Mixes c + c' - c'' of unproved clues at full size (n = 2048; oracles are a seeded generator): verdicts and seven-level
# views.
import numpy as np

g = np.random.default_rng(5)
nu, k, q, p = 2048, 32, 2**27, 101
t = nu // k
Du, Db, Dv = 2**9, 2**7, 2**19
hx = q / (2 * p) + 262188 + 801
R1 = 1066556


def mul(a, b, n=nu):
    c = np.append(np.convolve(a, b), 0)
    return c[:n] - c[n:]


cen = lambda a, m: (a + m // 2) % m - m // 2
top = lambda w: ((2 * p * w + q) // (2 * q)) % p
up = lambda y: (2 * q * y + p) // (2 * p)
E = lambda n=nu: np.rint(g.normal(0, 3.19, n)).astype(np.int64)
U = lambda: g.integers(0, q, nu)
T = lambda: g.integers(-1, 2, nu)
Rd = lambda y, D, tau: ((y + tau) % q) // D
Lf = lambda b, D, tau: D * b + D // 2 - tau


def sh(a, j):
    return np.concatenate([-a[len(a) - j :], a[: len(a) - j]]) if j else a


def solve(M, z):
    A = np.concatenate([M, z[:, None]], 1) % p
    for c in range(k):
        r = next((r for r in range(c, k) if A[r, c]), None)
        if r is None:
            return None
        A[[c, r]] = A[[r, c]]
        A[c] = A[c] * pow(int(A[c, c]), -1, p) % p
        f = A[:, c].copy()
        f[c] = 0
        A = (A - np.outer(f, A[c])) % p
    return A[:, k]


def form(b0, b1):
    return np.stack([sh(b0, j) for j in range(k // 2)] + [sh(b1, j + 1) for j in range(k // 2)], 1)


def addr(s):
    while 1:
        A, a1, tau = U(), U(), g.integers(0, Db, nu)
        w = (mul(A, s) + E()) % q
        w1 = (mul(a1, s) + E()) % q
        b = Rd(w, Db, tau)
        c = [w1[0::t], w1[t - 1 :: t]]
        ga = [top(x) for x in c]
        be = [cen(x - up(y), q) for x, y in zip(c, ga)]
        lo = list(be)
        a0 = U()
        w2 = ((mul(a0, s) + E()) % q)[::t]
        z = top(w2)
        lo.append(cen(w2 - up(z), q))
        if max(abs(x).max() for x in lo) > q / 2 / p - 2:
            continue
        h = solve(form(*ga), -z % p)
        if h is None:
            continue
        h = cen(h, p)
        H = np.zeros(nu, np.int64)
        H[0 : nu // 2 : t] = h[: k // 2]
        H[1 : nu // 2 : t] = h[k // 2 :]
        return A, (a0 + mul(H, a1)) % q, Lf(b, Db, tau), form(*be) @ h


def clue(a):
    r = T()
    return Rd(a[1] + mul(r, a[0]) + E(), Du, 0), Rd(mul(r, a[2])[::t] + E(k) + a[3], Dv, 0)


X = lambda c, s: cen(Lf(c[1], Dv, 0) - mul(Lf(c[0], Du, 0), s)[::t], q)


def dist(x):
    return np.linalg.norm(np.maximum(abs(x) - hx, 0)) / R1


n = hp = mp = fp = 0
d7 = 0
mx = 0
for _ in range(25):
    s, s2 = T(), T()
    a, b, f = addr(s), addr(s), addr(s2)
    for _ in range(12):
        c, c1, c2, f1, f2 = clue(a), clue(b), clue(b), clue(f), clue(f)
        mix = lambda x, y, z: ((x[0] + y[0] - z[0]) % (q // Du), (x[1] + y[1] - z[1]) % (q // Dv))
        x, m, e = X(c, s), X(mix(c, c1, c2), s), X(mix(c, f1, f2), s)
        n += 1
        hp += dist(x) <= 1
        mp += dist(m) <= 1
        fp += dist(e) <= 1
        mx = max(mx, dist(m))
        d7 += 1 - np.prod(1 - abs(x - m) / (q / 7))
print(
    'n',
    n,
    'honest pass',
    hp,
    'own mix pass',
    mp,
    'max dist/R1 %.2f' % mx,
    'foreign mix pass',
    fp,
    '7-level views differ %.3f' % (d7 / n),
)
