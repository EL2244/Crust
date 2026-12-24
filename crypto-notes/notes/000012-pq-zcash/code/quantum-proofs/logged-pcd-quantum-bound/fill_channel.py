# The fill lemma as an exact channel: density matrices merged by table, true n, sine window, C return turns. Optional
# argument: seed.
import numpy as np, math, itertools, sys
from numpy.linalg import eigh, qr, norm

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def haar(n):
    return qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]


def win(D, n):  # sum_j a_j^2 exp(2ijD) for the sine window, closed form
    def d(x):
        z = np.exp(2j * x) - 1
        bad = abs(z) < 1e-12
        return np.where(bad, 1, (np.exp(2j * n * x) - 1) / np.where(bad, 1, z) / n)

    return d(D) - (d(D + np.pi / n) + d(D - np.pi / n)) / 2


def dephase(x, n, C):
    th = np.arcsin(np.sqrt(x))
    s, c = np.sin(th), np.cos(th)
    o = lambda u, v: np.outer(u, np.conj(v))
    gram = lambda p, m: sum(
        o(u, v) * win(i * th[:, None] - j * th[None, :], n) for u, i in ((p, 1), (m, -1)) for v, j in ((p, 1), (m, -1))
    )
    A, B = gram((s - 1j * c) / 2, (s + 1j * c) / 2), gram((c + 1j * s) / 2, (c - 1j * s) / 2)
    K = o(s, s) * A + o(c, c) * B
    R = o(c, c) * A + o(s, s) * B
    st = o(c * c, c * c) + o(s * s, s * s)
    bk = 2 * o(s * c, s * c)
    for _ in range(C - 1):
        K = K + R * bk
        R = R * st
    return K, (1 - np.real(np.diag(K))).max() / 0.75**C


w = 0
for n in (2, 4, 16, 256):
    a = math.sqrt(2 / n) * np.sin(np.pi * np.arange(n) / n)
    for t in np.linspace(np.pi / 6, np.pi / 3, 301):
        p = abs(np.fft.fft(a * np.exp(2j * t * np.arange(n)))) ** 2 / n
        w = max(w, p @ (np.sin(np.pi * np.arange(n) / n) ** 2 - np.sin(t) ** 2) ** 2 / (np.pi / 2 / n) ** 2)
print("Dephase: largest mean square / (pi/2n)^2 = %.4f" % w)


def case(D, N, zeta, nval, kind):
    om = [
        None if i >= D - 1 else {p: (i % nval if p == 0 else 0) for p in range(N) if p == 0 or rng.random() < 0.5}
        for i in range(D)
    ]
    Np = max(len(w) for w in om if w)
    J = math.ceil(math.log(2 * Np / zeta) / math.log(1.25))
    n = 1 << math.ceil(math.log2(math.pi * 3 * 28 * J * N / zeta))
    C = math.ceil(math.log(6 * J / zeta) / math.log(4 / 3))
    U = haar(D)
    if kind == 'sup':
        U = np.exp(2j * np.pi * np.outer(np.arange(D), np.arange(D)) / D) / math.sqrt(D)
    if kind == 'weak':
        U = qr(np.eye(D)[:, ::-1] + 0.15 * haar(D))[0]
    ev = {
        'rand': rng.random(D),
        'gap': np.r_[0, 0.02, np.ones(D - 2)],
        'dense': np.r_[np.arange(D - 1) * zeta / 50, 1],
        'sup': np.r_[0, np.ones(D - 1)],
        'weak': np.r_[0, np.ones(D - 1)],
    }[kind]
    H = (U * ev) @ U.conj().T
    chi = U[:, 0]
    st = {(): np.outer(chi, chi.conj())}
    before = ev[0]
    mu = zeta / 2 / Np
    worst = 0
    ms = 0
    pen = lambda tb, mu: np.array([min(1, mu * len(set(w) - {p for p, _ in tb})) if w else 0 for w in om])
    en = (
        lambda st, mu: sum(np.real(np.trace((H + np.diag(pen(t, mu))) @ r)) for t, r in st.items())
        + 1
        - sum(np.real(np.trace(r)) for r in st.values())
    )
    for j in range(J):
        new = {}
        e0 = en(st, mu)
        for tb, r in st.items():
            emp = [p for p in range(N) if p not in {q for q, _ in tb}]
            bx = list(itertools.product(*[range(-1, nval if p == 0 else 1) for p in emp]))
            ix = {b: i for i, b in enumerate(bx)}
            B = len(bx)
            Hp = np.kron(H + np.diag(pen(tb, mu)), np.eye(B))
            for i, w in enumerate(om):
                if w and pen(tb, mu)[i] < 1:
                    for k, p in enumerate(emp):
                        if p in w:
                            for b in bx:
                                if b[k] == -1:
                                    c = ix[b[:k] + (w[p],) + b[k + 1 :]]
                                    Hp[i * B + c, i * B + ix[b]] += mu / 7
                                    Hp[i * B + ix[b], i * B + c] += mu / 7
            x, W = eigh(0.25 * np.eye(D * B) + Hp / 6)
            K, m = dephase(x, n, C)
            ms = max(ms, m)
            W0 = W[0::B, :]
            R = W @ ((W0.conj().T @ r @ W0) * K) @ W.conj().T
            for b in bx:
                t = tuple(sorted(tb + tuple((p, v) for p, v in zip(emp, b) if v >= 0)))
                new[t] = new.get(t, 0) + R[ix[b] :: B, ix[b] :: B]
        st = new
        mu *= 1.25
        worst = max(worst, (en(st, mu) - e0) * 2 * J / zeta)
    return (en(st, 1) - before) / zeta, worst, ms, J, n


for kind, nval in [('rand', 1), ('gap', 1), ('dense', 1), ('sup', 1), ('weak', 1), ('sup', 2), ('gap', 3)]:
    for zeta in [0.5, 0.1, 0.02]:
        a = np.array([case(7, 3, zeta, nval, kind) for _ in range(6)])
        print(
            kind,
            "values",
            nval,
            "zeta",
            zeta,
            "J,n",
            a[0, 3:].astype(int),
            "max growth/zeta %.3f, max epoch cost/(zeta/2J) %.3f, no return/(3/4)^C %.4f" % tuple(a[:, :3].max(0)),
            flush=True,
        )
