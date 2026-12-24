# gating: blocks Pi P^(t) Pi agree for the run with and without the gated call iff Pi <= N (log empty); superposed reads
# of independent entries on random programs
import numpy as np
from numpy.linalg import qr, norm

rng = np.random.default_rng(5)
haar = lambda n: qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
k = np.kron
I = np.eye


def ctl(us):
    return sum(k(u, np.diag(I(len(us))[c])) for c, u in enumerate(us))


w = [0, 0]
for _ in range(50):  # work(4) x log(2) x secret(2) x cell(3)
    q = lambda: ctl([k(k(haar(4), I(2)), I(2)) for _ in range(3)])
    log = k(sum(k(np.diag(I(4)[x]), I(2)[::-1] if x & 1 else I(2)) for x in range(4)), I(6))
    u = [haar(4), haar(4)]
    read = k(
        sum(k(k(u[s] if l else I(4), np.diag(I(2)[l])), np.diag(I(2)[s])) for l in range(2) for s in range(2)), I(3)
    )
    O1, O2 = q(), q()
    P = k(I(16), np.ones((3, 3)) / 3)
    A, B = O2 @ read @ log @ O1, O2 @ log @ O1
    D = A @ P @ A.conj().T - B @ P @ B.conj().T
    r = rng.random(48) < 0.6
    N = np.array([(j // 6) % 2 == 0 for j in range(48)])
    for i, m in enumerate((r & N, r)):
        w[i] = max(w[i], norm(D[np.ix_(m, m)], 2))
print("gated block difference %.1e; control without N %.2f" % tuple(w))
o = 0
for _ in range(300):  # two entries of 3 values, t reads, best projector on the work space
    p = rng.dirichlet([1] * 3, 2)
    ps = p * np.exp(rng.normal(size=(2, 3)) * rng.choice([0.02, 0.2]))
    ps /= ps.sum(1)[:, None]
    d = max(norm(np.sqrt(p[i]) - np.sqrt(ps[i])) for i in range(2))
    t = rng.integers(1, 5)
    U = [haar(4) for _ in range(t + 1)]
    ph = np.exp(2j * np.pi * rng.random((t, 2, 3)))
    R = [0, 0]
    for a in range(3):
        for b in range(3):
            v = U[0][:, 0]
            for s in range(t):
                v = U[s + 1] @ (np.array([ph[s, 0, a], ph[s, 1, a], ph[s, 0, b], ph[s, 1, b]]) * v)
            for i, l in enumerate((p, ps)):
                R[i] = R[i] + l[0, a] * l[1, b] * np.outer(v, v.conj())
    e, W = np.linalg.eigh(R[0] - R[1])
    for c in range(4):
        o = max(
            o,
            abs(np.sqrt(abs(W[:, c].conj() @ R[0] @ W[:, c])) - np.sqrt(abs(W[:, c].conj() @ R[1] @ W[:, c])))
            / (2 * t * d),
        )
print("reads: largest gap of roots / 2td = %.3f" % o)
