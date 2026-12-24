# records on small permutations; exact operator norms. usage: records.py N kmax
import sys, itertools as it, numpy as np, scipy.sparse as sp, scipy.linalg as sl
from math import factorial as F, sqrt

N, km = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(1)


def recs(X, Y, k):
    return [tuple(zip(a, b)) for a in it.combinations(X, k) for b in it.permutations(Y, k)]


def harmonic(R, k):  # orthonormal basis of zero row and column sums
    if k == 0:
        return np.eye(1)
    c = {}
    I = []
    J = []
    for j, D in enumerate(R):
        for i in range(k):
            C = D[:i] + D[i + 1 :]
            for key in ((C, 0, D[i][0]), (C, 1, D[i][1])):
                I.append(c.setdefault(key, len(c)))
                J.append(j)
    A = sp.csr_matrix((np.ones(len(I)), (I, J)))
    w, U = np.linalg.eigh((A.T @ A).toarray())
    return U[:, w < 1e-8]


X = list(range(N))
P = list(it.permutations(X))
Pa = np.array(P)
R = [recs(X, X, k) for k in range(km + 2)]
ix = [{D: i for i, D in enumerate(r)} for r in R]


def Vm(k):
    I = []
    J = []
    for a in it.combinations(X, k):
        for p, pi in enumerate(P):
            I.append(p)
            J.append(ix[k][tuple((x, pi[x]) for x in a)])
    return sp.csr_matrix((np.full(len(I), F(N - k) ** -0.5), (I, J)), shape=(len(P), len(R[k])))


V = [Vm(k) for k in range(km + 2)]
B = [harmonic(R[k], k) for k in range(km + 1)]
op = lambda M: sqrt(max(np.linalg.eigvalsh(M.T @ M)[-1], 0))
x = 0
VG = []
VB = [V[k] @ B[k] for k in range(km + 1)]
for k in range(km + 1):
    g = np.linalg.eigvalsh(VB[k].T @ VB[k])
    o = max([abs(V[j].T @ VB[k]).max() for j in range(k)] + [0])
    # U psi0 at level k+1, reduced projector fibre by fibre
    U = sp.lil_matrix((len(R[k + 1]), len(R[k])))
    for j, D in enumerate(R[k]):
        if all(a != x for a, _ in D):
            for y in set(X) - {b for _, b in D}:
                U[ix[k + 1][tuple(sorted(D + ((x, y),)))], j] = (N - k) ** -0.5
    UB = U.tocsr() @ B[k]
    Gm = np.zeros_like(UB)
    r0 = recs(X[1:], X[1:], k)
    Bv = harmonic(r0, k)
    for y in X:
        m = [v for v in X if v != y]
        rows = [ix[k + 1][((x, y),) + tuple((a, m[b - 1]) for a, b in D)] for D in r0]
        Gm[rows] = UB[rows] - Bv @ (Bv.T @ UB[rows])
    VG.append(V[k + 1] @ Gm)
    print(
        'N',
        N,
        'k',
        k,
        'dim',
        B[k].shape,
        'G in [%.4f,%.4f] bound %.4f' % (g[0], g[-1], 1 + k / (N - 2 * k)),
        'lower levels %.1e' % o,
        '|gam|^2 %.4f <= %.4f' % (op(Gm) ** 2, 1 / (N - 2 * k + 1)),
        '|V gam|^2 %.4f <= %.4f' % (op(VG[-1]) ** 2, k / (N - 2 * k) + 1 / (N - 2 * k + 1)),
        'orth %.1e' % max([abs(VG[j].T @ VG[k]).max() for j in range(k)] + [0]),
    )
# one query: exact V^-1 O V against K O K, from harmonic levels <= km-1
off = np.cumsum([0] + [len(r) for r in R[: km + 1]])
n = off[-1]
hasx = np.zeros(n, bool)
val = np.full(n, -1)
for k in range(km + 1):
    for j, D in enumerate(R[k]):
        if D and D[0][0] == x:
            hasx[off[k] + j] = True
            val[off[k] + j] = D[0][1]
ps = []
for k in range(km):
    for j, D in enumerate(R[k]):
        if not hasx[off[k] + j]:
            rows = [off[k] + j] + [off[k + 1] + ix[k + 1][((x, y),) + D] for y in set(X) - {b for _, b in D}]
            ps.append((rows, [1] + [-((N - k) ** -0.5)] * (N - k)))
Ps = sp.csr_matrix(
    ([v for r in ps for v in r[1]], ([v for r in ps for v in r[0]], [i for i, r in enumerate(ps) for _ in r[0]])),
    shape=(n, len(ps)),
)
Kf = lambda M: M - Ps @ (Ps.T @ M)
Ball = sl.block_diag(*B)
VBall = np.hstack(VB)
nin = sum(b.shape[1] for b in B[:km])
Gi = np.linalg.inv(VBall.T @ VBall)
t = km - 1
w = 0
dl = lambda t: (N - 2 * t + 1) ** -0.5 + sqrt(t / (N - 2 * t) + 1 / (N - 2 * t + 1))
for _ in range(3):
    ph = rng.choice([-1.0, 1.0], N)
    T = ph[Pa[:, x]][:, None] * VBall[:, :nin]
    c = Gi @ (VBall.T @ T)
    res = abs(VBall @ c - T).max()
    loc = Kf(np.where(hasx, ph[val], 0)[:, None] * Kf(Ball[:, :nin]))
    w = max(w, op(Ball @ c - loc))
print('query error %.4f, span residual %.1e, bound %.4f' % (w, res, dl(t) + dl(t + 1) * sqrt(1 + t / (N - 2 * t))))
# known pair: harmonic psi with V psi on pi(x)=0
M = VBall[Pa[:, x] != 0]
ww, UU = np.linalg.eigh(M.T @ M)
Z = Ball @ UU[:, ww < 1e-9]
print('known pair off record %.4f <= %.4f' % (op(Z[val != 0]), dl(km) + sqrt(2 / (N - km))), Z.shape)
