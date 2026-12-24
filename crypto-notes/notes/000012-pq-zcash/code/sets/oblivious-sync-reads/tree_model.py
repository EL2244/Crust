# Tree scheme at T=16 places, one matrix C per level; the switch is an ideal oracle on arbitrary a. Algebra only, no
# security.
import numpy as np, hashlib, random

rng = np.random.default_rng(7)
random.seed(7)
U = np.uint64
k, b, L = 2, 2, 32
m0 = k * L
J = 4
T = 16
l = 4
W = 96
G = np.zeros((k, m0), dtype=U)
for i in range(k):
    for j in range(L):
        G[i, i * L + j] = U(1 << (b * j))
Gi = lambda X: np.concatenate([np.stack([(X[i] >> U(b * j)) & U(3) for j in range(L)]) for i in range(X.shape[0])])
un = lambda *s: rng.integers(0, 2**64, size=s, dtype=U)
nz = lambda n, B, r=rng: r.integers(-B, B + 1, size=n).astype(np.int64).astype(U)
bits = lambda v: int(np.abs(v.astype(np.int64).astype(float)).max() + 1).bit_length()
H = lambda n, *a: hashlib.shake_128(
    b''.join(x.tobytes() if hasattr(x, 'tobytes') else repr(x).encode() for x in a)
).digest(n)
RO = lambda *a: np.frombuffer(H(8 * k * m0, *a), dtype=U).reshape(k, m0).copy()
A = un(2, T, l, k, m0)
C = un(J + 1, T, k, W)


def tree(e, S, i=0, p=0, ln=0):
    if i == l:
        return (0 * G if p in S else G), {p: []}
    X0, d0 = tree(e, S, i + 1, 2 * p, ln)
    X1, d1 = tree(e, S, i + 1, 2 * p + 1, ln)
    D = Gi(X1 - X0)
    return X0 + A[ln, e, i] @ D, {a: [D] + v for a, v in {**d0, **d1}.items()}


def key(j, lo, Pr, El, Er, Bo):  # a=(N,Pr,El,Er,Bo); node covers [lo,lo+2^j)
    w = (j + 1) * m0
    Pi = (np.frombuffer(H(W * w, 'pi', j, lo, Pr, *El, *Er, Bo), dtype=np.uint8) & 1).astype(U).reshape(W, w)
    xs = range(lo + 2 ** (j - 1), lo + 2**j)
    lev = [C[j, x] @ Pi for x in xs]
    D = {x: [] for x in xs}
    Xe = dict(zip(xs, lev))
    for bb in range(1, j):
        nx = []
        for i in range(0, len(lev), 2):
            d = Gi(lev[i + 1] - lev[i])
            nx.append(lev[i] + Er[bb - 1] @ d)
            for x in xs:
                if (x - xs[0]) >> bb == i // 2:
                    D[x].append(d)
        lev = nx
    X = lev[0]
    bl = lambda M, i: M[..., i * m0 : (i + 1) * m0]
    Zr = Gi(G - bl(X, 0))
    Tm = np.concatenate(
        [bl(X, 0) + Pr @ Zr] + [bl(X, i) + Er[i - 1] - El[i - 1] for i in range(1, j)] + [bl(X, j) + G], 1
    )
    Zm = Gi(Tm)
    return dict(Xe=Xe, D=D, X=X, Zr=Zr, Zm=Zm, Gam=Bo @ Zm, T=Tm, j=j)


def ledger(S):
    nd = {}
    for e in range(T):
        P, d = tree(e, S[e])
        nd[0, e] = dict(P=P, E=[], d=d)
    for j in range(J + 1):
        for lo in range(0, T, 2**j):
            if j:
                a, c = nd[j - 1, lo], nd[j - 1, lo + 2 ** (j - 1)]
                K = key(j, lo, c['P'], a['E'], c['E'], a['Bo'])
                N = a['P'] @ K['Zm']
                nd[j, lo] = dict(
                    P=N[:, :m0],
                    E=[N[:, i * m0 : (i + 1) * m0] + a['E'][i - 1] for i in range(1, j)] + [N[:, j * m0 :]],
                    K=K,
                )
            n = nd[j, lo]
            ch = [sorted(x) for x in S[: lo + 2**j]]
            n['Bo'] = RO('B', j, lo, ch, n['P'])
    return nd


class Tok:
    def __init__(o):
        o.s = un(k)
        o.tau = [random.randrange(1, 2**l) for _ in range(T)]
        o.t = un(T, k)
        o.c = [
            [o.s @ (A[0, e, i] - U((o.tau[e] >> (l - 1 - i)) & 1) * G) + nz(m0, 1) for i in range(l)] for e in range(T)
        ]

    def yb(o, e, n, j):
        return o.s @ (n['P'] - G) + o.t[e] @ n['Bo'] + nz(m0, 1 << (11 + 7 * j))

    def Ev(o, e, K):
        return o.s @ K['Xe'][e] - o.t[e] @ K['Gam'] + nz(K['T'].shape[1], W)


def climb(o, e, nd, an, top=J):
    p = sum(c @ d for c, d in zip(o.c[e], nd[0, e]['d'][o.tau[e]]))
    ee = []
    out = [(p, [])]
    for j in range(1, top + 1):
        lo = e >> j << j
        K = nd[j, lo]['K']
        if (e >> (j - 1)) & 1:
            a = o.yb(e, an[j - 1, lo], j - 1) @ K['Zm'] + o.Ev(e, K)
            for x, d in zip(ee, K['D'][e]):
                a = a + x @ d
            a[:m0] += p @ K['Zr']
        else:
            a = p @ K['Zm']
        p = a[:m0]
        ee = [a[i * m0 : (i + 1) * m0] + ee[i - 1] for i in range(1, j)] + [a[j * m0 :]]
        out.append((p, ee))
    return out


def dec(v):  # s from s^T G + noise
    s = []
    for i in range(k):
        x = 0
        for j in range(L - 1, -1, -1):
            r = (int(v[i * L + j]) - (x << (b * j))) % 2**64
            x += (((r + (1 << 61)) >> 62) & 3) << (b * (L - 1 - j))
        s.append(x)
    return np.array(s, dtype=U)
