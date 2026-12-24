# Fill as an exact channel on density matrices, with the true n and the real return.
import numpy as np, itertools
from scipy.linalg import expm


def kern(ev, n1, n, C):
    th = np.arcsin(np.sqrt(0.25 + ev / (2 * n1)))

    def m(y):  # mean of cos((2j+1)y) under the squared sine window
        def f(x):
            s = np.sin(x / 2)
            o = abs(s) < 1e-13
            return np.where(o, 1, np.sin(n * x / 2) / (n * np.where(o, 1, s))) * np.exp(1j * x * (n - 1) / 2)

        return np.real(np.exp(1j * y) * (f(2 * y) - 0.5 * f(2 * y + 2 * np.pi / n) - 0.5 * f(2 * y - 2 * np.pi / n)))

    a = m(th[:, None] - th[None, :])
    b = m(th[:, None] + th[None, :])
    s = np.outer(np.sin(th), np.sin(th))
    c = np.outer(np.cos(th), np.cos(th))
    r = 2 * s * c * sum((s * s + c * c) ** k for k in range(C - 1))
    return (a + b) / 2 * (c + s * r) + (a - b) / 2 * (s + c * r)


def fill(r0, io, ok, op, N, t, z, nv=2):  # rows of io are transcripts; op[w] = {place: value}
    J = int(np.ceil(np.log(2 * t / z) / np.log(1.25)))
    n = 2 ** int(np.ceil(np.log2(66 * 8 / 7 * J * N / z)))
    C = int(np.ceil(np.log(9 * J / z) / np.log(4 / 3)))
    st = {(): r0}
    lam = z / 2 / t
    eff = lambda x: io.conj().T @ (x[:, None] * io)
    for ep in range(J):
        nx = {}
        for tb, r in st.items():
            emp = [p for p in range(N) if p not in dict(tb)]
            q = nv + 1
            S = q ** len(emp)
            cnt = np.array([sum(p in emp for p in o) for o in op])
            act = ok & (lam * cnt < 1)
            Ht = np.kron(eff(np.where(ok, np.minimum(1, lam * cnt), 1.0)), np.eye(S))
            for i, p in enumerate(emp):
                for u in range(nv):
                    e = np.zeros((q, q))
                    e[0, u + 1] = e[u + 1, 0] = 1
                    Ht = Ht + lam / 7 * np.kron(
                        eff(1.0 * (act & np.array([o.get(p) == u for o in op]))),
                        np.kron(np.eye(q**i), np.kron(e, np.eye(q ** (len(emp) - i - 1)))),
                    )
            ev, W = np.linalg.eigh(Ht)
            X = (W[::S].conj().T @ r @ W[::S]) * kern(ev, 8 / 7, n, C)
            for i, c in enumerate(itertools.product(range(q), repeat=len(emp))):
                k = tuple(sorted(tb + tuple((p, u - 1) for p, u in zip(emp, c) if u)))
                nx[k] = nx.get(k, 0) + W[i::S] @ X @ W[i::S].conj().T
        st = nx
        lam *= 1.25
    return st
