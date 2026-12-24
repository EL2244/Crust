# Theorem 1 end to end at depth 1: supply of effects, Fill on exact density matrices (true n, sine window; return
# idealised). Argument: prover 0..5.
import numpy as np, itertools, sys
from toy_prover import *

k = int(sys.argv[1])
kap, mix, w = [
    (0, 0, [0.9, 0.08, 0.02]),
    (0.15, 0, [0.9, 0.08, 0.02]),
    (0.3, 1, [0.8, 0.15, 0.05]),
    (0.5, 1, [0.6, 0.3, 0.1]),
    (0.2, 0.5, [0.9, 0.08, 0.02]),
    (0.8, 0.3, [0.4, 0.4, 0.2]),
][k]
tau = 0.02
m_ = 14
z = 0.25
t = Toy(kap, list('LN'), k, mix)
keep = [i for i, p in enumerate(t.path) if p[0][1][4] != 0 or p[0][1][3] < 2]
t.S = [t.S[i] for i in keep]
t.path = [t.path[i] for i in keep]
t.phi = t.phi[keep]
N0 = len(keep)
b = t.phi @ t.phi
nn = int(np.ceil(np.sqrt(2 / (tau * m_))))


def kern(ev, n1, M):
    th = 2 * np.arcsin(np.sqrt(0.25 + ev / (2 * n1)))
    dl = th[:, None] - th[None, :]

    def f(y):
        s = np.sin(y / 2)
        o = abs(s) < 1e-13
        return np.where(o, 1, np.sin(M * y / 2) / (M * np.where(o, 1, s))) * np.cos(y * (M - 1) / 2)

    return f(dl) - 0.5 * f(dl + 2 * np.pi / M) - 0.5 * f(dl - 2 * np.pi / M)


def fill(H, Th, psi, nu, vals):
    N = len(vals)
    m = int(np.ceil(np.log(2 / z) / np.log(1.25)))
    M = 2 ** int(np.ceil(np.log2(np.pi * (nu + 2) * 28 * m * N / z)))
    st = {(): np.outer(psi, psi)}
    lam = z / 2
    for ep in range(m):
        nx = {}
        cache = {}
        for tb, r in st.items():
            emp = tuple(p for p in range(N) if p not in dict(tb))
            dims = [len(vals[p]) + 1 for p in emp]
            S = int(np.prod(dims))
            if not emp or np.trace(r) < 1e-7:
                nx[tb] = nx.get(tb, 0) + r
                continue
            if emp not in cache:
                Ht = np.kron(H + lam * sum(Th[p, v] for p in emp for v in vals[p]), np.eye(S))
                for i, p in enumerate(emp):
                    for u, v in enumerate(vals[p]):
                        e = np.zeros((dims[i],) * 2)
                        e[0, u + 1] = e[u + 1, 0] = 1
                        Ht += (
                            lam
                            / 7
                            * np.kron(
                                Th[p, v],
                                np.kron(
                                    np.eye(int(np.prod(dims[:i]))), np.kron(e, np.eye(int(np.prod(dims[i + 1 :]))))
                                ),
                            )
                        )
                ev, W = np.linalg.eigh(Ht)
                cache[emp] = (W, kern(ev, nu + 2, M))
            W, G = cache[emp]
            W0 = W[::S]
            X = (W0.T @ r @ W0) * G
            for i, c in enumerate(itertools.product(*map(range, dims))):
                key = tuple(sorted(tb + tuple((p, vals[p][u - 1]) for p, u in zip(emp, c) if u)))
                nx[key] = nx.get(key, 0) + W[i::S] @ X @ W[i::S].T
        st = nx
        lam *= 1.25
    return st, m, M


E = {O: np.zeros((N0, N0)) for O in range(4)}
Gam = 0
err = 0
for zc in ('N0', 'N1'):
    idx = [i for i in range(N0) if t.path[i][0][1][0] == zc]
    B = t.B(zc, idx, w)
    F = fun(B, Ft(tau))
    for R in sorted(set(t.path[i][0][1][1] for i in idx)):
        sub = [a for a, i in enumerate(idx) if t.path[i][0][1][1] == R]
        gl = [idx[a] for a in sub]
        y = np.array([t.path[i][0][1][3] for i in gl])
        a_ = np.array([t.path[i][0][1][4] for i in gl])
        Bl = B[np.ix_(sub, sub)]
        BO = {
            O: sum(np.outer(d, d) * Bl for d in [(-1.0) ** tr[mul[g, y ^ mul[a_, O]]] for g in (1, 2, 3)]) / 3
            for O in t.bodies(R)
        }
        e, U = np.linalg.eigh(sum(BO.values()))
        G = gam(e, m_, nn)
        for O, X in BO.items():
            E[O][np.ix_(gl, gl)] = U @ ((U.T @ X @ U) * G) @ U.T
        Fx = (2 + 0.25 / tau) * F[np.ix_(sub, sub)]
        H = Fx + sum(E.values())[np.ix_(gl, gl)]
        ph = t.phi[gl]
        body = np.array([t.path[i][1] for i in gl])
        st, m, M = fill(
            H, {(0, v): np.diag(1.0 * (body == v)) for v in range(4)}, ph, 4 + 0.25 / tau, [pre[int(zc[1])]]
        )
        Gam += ph @ Fx @ ph
        aft = sum(np.trace(r @ H) + (0 if tb else np.trace(r)) for tb, r in st.items())
        ne = sum(np.diag(r) @ (body != tb[0][1]) for tb, r in st.items() if tb)
        err += aft - ph @ H @ ph + ne
        print(
            ' node item',
            zc,
            R,
            'weight %.3f <= energy after %.3f + differing %.3f; growth/zeta %.2f'
            % (ph @ ph, aft, ne, (aft - ph @ H @ ph) / (z * ph @ ph)),
            flush=True,
        )
FL = (1 + 1 / 3 / tau) * fun(t.B('L', list(range(N0)), w), Ft(tau))
coin = np.array([p[0][0][4] for p in t.path])
Th = {(p, v): E[v] * np.outer(coin == p, coin == p) for p in range(3) for v in ValL[p]}
Ep = sum(E.values())
assert abs(sum(Th.values()) - Ep).max() < 1e-12
H = np.eye(N0) - Ep + FL
psi = t.phi
Gam += psi @ FL @ psi
st, m, M = fill(H, Th, psi, 2 + 1 / 3 / tau, [ValL[p] for p in range(3)])
emp = lambda tb: sum((Th[p, v] for p, v in Th if p not in dict(tb)), 0 * H)
dif = lambda tb: sum((Th[p, v] for p, v in Th if dict(tb).get(p, v) != v), 0 * H)
aft = sum(np.trace(r @ (H + emp(tb))) for tb, r in st.items())
wit = sum(np.trace(r) for tb, r in st.items() if len(tb) >= 2)
ne = sum(np.trace(r @ dif(tb)) for tb, r in st.items())
end = min(np.linalg.eigvalsh(H + emp(tb) + dif(tb))[0] for tb in st if len(tb) < 2)
print(
    'prover',
    k,
    'dim',
    N0,
    'epochs',
    m,
    'n',
    M,
    'b %.3f read fails %.4f; leaf growth/zeta %.2f, differing %.3f; least eigenvalue of H+empty+differing on tables with no witness %.4f (>=1); no witness %.3f <= filters %.3f + measured errors %.3f'
    % (b, b - psi @ Ep @ psi, (aft - psi @ H @ psi) / (z * b), ne, end, b - wit, Gam, err + aft - psi @ H @ psi + ne),
)
