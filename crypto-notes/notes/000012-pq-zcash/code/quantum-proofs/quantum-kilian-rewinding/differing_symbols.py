# The game for differing symbols: every operator step and the whole game, on explicit matrices. Optional argument:
# number of walks.
# registers: omega(6) x box0(3) x box1(3) x copies of "filled"(2x2) x index(2) x weight qubit x control qubit; two
# epochs, a copy between
import numpy as np, itertools as it, sys, scipy.sparse as sp

rng = np.random.default_rng(6)
cx = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
dag = lambda a: a.conj().T
n2 = lambda v: np.linalg.norm(v) ** 2
I = np.eye
dims = (6, 3, 3, 2, 2, 2, 2, 2)
S = np.array(list(it.product(*map(range, dims))))
D = len(S)
ix = lambda s: int(np.ravel_multi_index(s, dims))
op = [{0: 1}, {0: 2}, {1: 1}, {1: 2}, {0: 1, 1: 2}, {}]
acc = [1, 1, 1, 1, 1, 0]  # symbols 1,2; box value 0 is empty


def emb(A, ax):
    M = sp.eye(1)
    for a, d in enumerate(dims):
        M = sp.kron(M, A if a == ax else sp.eye(d), format='csr')
    return M


dg = lambda v: sp.diags(v * 1.0)
pw = lambda w: np.outer([w**0.5, (1 - w) ** 0.5], [w**0.5, (1 - w) ** 0.5])


def chosen(s):
    e = [p for p in sorted(op[s[0]]) if not s[3 + p]]
    return e[s[5]] if acc[s[0]] and s[5] < len(e) else None


def Y0(wp, wm, w0):
    Y = np.zeros((D, D))
    for s in S:
        p = chosen(s)
        for b in range(2):
            u = s.copy()
            u[6] = b
            if not acc[s[0]]:
                Y[ix(u), ix(s)] = pw(w0)[b, s[6]]
            elif p is not None:
                m = op[s[0]][p]
                if s[1 + p] in (0, m):
                    Y[ix(u), ix(s)] = (pw(wp) + pw(wm))[b, s[6]] / 2
                    u[1 + p] = m - s[1 + p]
                    Y[ix(u), ix(s)] = (pw(wp) - pw(wm))[b, s[6]] / 2
                else:
                    Y[ix(u), ix(s)] = pw(w0)[b, s[6]]
    return sp.csr_matrix(Y)


C = np.zeros((D, D))
for s in S:
    u = s.copy()
    u[3] ^= int(s[1] > 0)
    u[4] ^= int(s[2] > 0)
    C[ix(u), ix(s)] = 1
C = sp.csr_matrix(C)
Pi = [np.array([chosen(s) == p and s[1 + p] in (0, op[s[0]][p]) for s in S]) for p in range(2)]
Mk = [np.array([bool(acc[s[0]]) and op[s[0]].get(p, -1) == s[1 + p] for s in S]) for p in range(2)]
full = lambda s: acc[s[0]] and all(s[1 + p] > 0 for p in op[s[0]])
dif = lambda s, p: p in op[s[0]] and s[1 + p] != op[s[0]][p]
Z = [np.array([bool(full(s) and dif(s, p) and not any(dif(s, q) for q in range(p))) for s in S]) for p in range(2)]
E = dict.fromkeys('projector commute decomposition marked witness rot half-success branches'.split(), 0.0)
R = dict(xi=0, F=0, low=0, X=0)
rat = []
big = 0
up = lambda k, v, d=E: d.__setitem__(k, max(d[k], float(v)))
NW = int(sys.argv[1]) if len(sys.argv) > 1 else 16
for rep in range(NW):
    T = int(rng.integers(4, 9))
    d = int(rng.integers(1, 3))
    Y = Y0(*((1, 0.75, 0.875) if rep % 2 else (1, 0, 0.5)))
    up('projector', abs(Y @ Y - Y).max())
    W = emb(np.linalg.qr(cx(6, 6))[0], 0) @ emb(np.array([[1, -1], [1, 1]]) / 2**0.5, 5)
    clean = (S[:, 0] < d) & (S[:, 5] == 0) & (S[:, 6] == 0)
    St = []
    G = []
    for j in range(T):
        q = cx(2)
        q /= np.linalg.norm(q)
        Q = emb(np.outer(q, q.conj()) if rep % 4 < 2 else I(2), 7)
        St.append(sp.eye(D) - 2 * Y @ Q)
        g = W @ dg(2 * clean - 1) @ dag(W)
        G.append(C @ g if j == T // 2 else g)
    x = cx(D) * clean * (S[:, 1:5].sum(1) == 0)
    ph = [W @ x / np.linalg.norm(x)]
    for j in range(T):
        ph.append(G[j] @ (St[j] @ ph[j]))
    Phi = ph[T]
    a = sum(n2(Z[p] * Phi) for p in range(2))
    z = max(a / 2, 1e-3)
    tau = z / 16 / T**2
    n = int(np.ceil((2 * tau) ** -0.5))
    big = max(big, a)
    sx = np.zeros(T)
    F = low = suc = adv = 0
    for p in range(2):
        Sp = [s @ dg(~Pi[p]) + dg(Pi[p]) for s in St]
        U = [None] * T
        U[T - 1] = G[T - 1].toarray()
        for j in range(T - 2, -1, -1):
            U[j] = U[j + 1] @ Sp[j + 1] @ G[j]
        same = S[:, 1 + p][:, None] == S[:, 1 + p][None, :]
        up(
            'commute',
            max(
                abs(U[0] * ~same).max(),
                abs(St[0].toarray() * (Pi[p][:, None] != Pi[p][None, :])).max(),
                abs(dag(U[0]) @ U[0] - I(D)).max(),
            ),
        )
        fil = S[:, 1 + p] > 0
        xi = [fil * (St[j] @ (Pi[p] * ph[j]) - Pi[p] * ph[j]) for j in range(T)]
        sx += [n2(y) for y in xi]
        up('decomposition', abs(fil * Phi - sum(U[j] @ xi[j] for j in range(T))).max())
        up('marked', max(n2(y * ~Mk[p]) for y in xi))
        v = Z[p] * Phi
        c = (2 * T) ** -0.5
        al = lambda w: np.tile(w, (T, 2, 1)) * c
        als = lambda w: Z[p] * w.sum((0, 1)) * c
        rew = lambda w: np.array([(w[j].conj() @ U[j]).conj() for j in range(T)])
        fwd = lambda w: np.array([w[j] @ U[j].T for j in range(T)])
        # the projector on U_j(marked) is P_j P_j^*
        M0 = np.zeros((T, 2, D), bool)
        M0[:, 0] = Mk[p]
        P = [u[:, Mk[p]] for u in U]

        def Yb(w):
            o = np.zeros_like(w)
            o[:, 0] = [P[j] @ (w[j, 0].conj() @ P[j]).conj() for j in range(T)]
            return o

        wit = np.zeros((T, 2, D), complex)
        wit[:, 0] = [U[j] @ xi[j] / c for j in range(T)]
        up('witness', max(abs(Yb(wit) - wit).max(), abs(als(wit) - v).max()))
        ev, V = np.linalg.eigh(sum(u[Z[p]] @ dag(u[Z[p]]) for u in P) * c * c)
        w = abs(dag(V) @ v[Z[p]]) ** 2
        ev = ev.clip(0, 1)
        up('X', ev.max(), R)
        F += w @ (tau / (tau + ev))
        low += w @ (ev < tau)
        pred = np.sin(np.outer(2 * np.arange(n) + 1, np.arcsin(ev**0.5))) ** 2 @ w
        suc += pred.mean()
        rot = lambda w: (lambda y: 2 * al(als(y)) - y)(w - 2 * Yb(w))
        tor = lambda w: (lambda y: y - 2 * Yb(y))(2 * al(als(w)) - w)
        sym = np.array([op[s[0]].get(p, 0) * acc[s[0]] for s in S])
        js = sorted(set([0, 1, 3, min(7, n - 1)]))
        got = np.zeros(n)
        for m in (1, 2):  # the box is measured
            b0 = al(v * (S[:, 1 + p] == m))
            y = b0
            for jp in range(max(js) + 1):
                got[jp] += n2(Yb(y))
                if jp in js:  # the whole game, both worlds
                    b1 = M0 * rew(y)
                    up('branches', max(n2(b1 * (sym != m)), n2(b0 * ((sym == m) | (sym == 0)))))

                    def plus(u0, u1):
                        u1 = fwd(u1)
                        for _ in range(jp):
                            u1 = tor(u1)
                        return n2(u0 + u1) / 4

                    up(
                        'half-success',
                        abs(plus(b0, b1) - sum(plus(b0 * (sym == s_), b1 * (sym == s_)) for s_ in (1, 2)) - n2(b1) / 2),
                    )
                y = rot(y)
        up('rot', abs(got - pred)[: max(js) + 1].max())
    up('xi', sx.max() / 4, R)
    up('F', F / (8 * tau * T * T), R)
    up('low', low / z, R)
    if a > z:
        rat.append(suc / 2 / ((a - z) / 8))
print(NW, 'walks, dimension', D, 'errors', {k: '%.0e' % v for k, v in E.items()})
print('ratios to bounds', {k: round(v, 3) for k, v in R.items()}, '(X against 0.5)')
print('advantage / ((a-zeta)/8) >= %.2f on %d cases; largest a %.2f' % (min(rat), len(rat), big))
th = np.linspace(1e-4, np.pi / 4, 4000)
n = np.ceil((2 * np.sin(th) ** 2) ** -0.5)
print(
    'least mean success %.3f'
    % min(
        (0.5 - np.sin(4 * N * t) / (4 * N * np.sin(2 * t))).min()
        for N, t in [(N, th[i:]) for i, N in enumerate(n)][::7]
    )
)
