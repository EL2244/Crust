# Operator steps with explicit registers: ridge identity, Test, Dephase, realisations; light places; forking.
import numpy as np, itertools
from scipy.linalg import block_diag
from fill import fill

rng = np.random.default_rng(9)
cx = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
uni = lambda n: np.linalg.qr(cx(n, n))[0]
dag = lambda a: a.conj().T
I = np.eye
kron = lambda *a: a[0] if len(a) == 1 else np.kron(a[0], kron(*a[1:]))
# ridge identity
w = 9
for _ in range(300):
    B = cx(3, 4)
    tau = 10 ** rng.uniform(-3, 1)
    F = tau * np.linalg.inv(dag(B) @ B + tau * I(4))
    x = cx(4)
    s = 10 ** rng.uniform(-6, 0)
    y = F @ x + s * cx(4)
    z = B @ F @ x / tau + s * cx(3)
    m = np.real(x.conj() @ F @ x)
    n2 = lambda v: np.linalg.norm(v) ** 2
    w = min(w, m - (2 * np.real(y.conj() @ x) - n2(y) - n2(B @ y) / tau), n2(x - dag(B) @ z) + tau * n2(z) - m)
print('ridge identity: 300 cases, least slack %.2e' % w)
# Test on a grid; Dephase with an explicit Rot
lo, hi, ok = 9, 0, True
for tau in np.logspace(-8, 2, 60):
    la = 1 + 2 * tau - 2 * np.sqrt(tau * (1 + tau))
    k = int(np.ceil(5 / -np.log(la)))
    ok &= k - 1 <= 1 + 3 / np.sqrt(tau)
    s = np.r_[np.logspace(-10, 0, 400)]
    g = np.exp(2j * np.arcsin(np.sqrt(s)))
    r = abs((1 - la) * (1 - (la * g) ** k) / ((1 - la * g) * (1 - la**k))) ** 2 * (tau + s) / tau
    lo = min(lo, r.min())
    hi = max(hi, r.max())
print('Test: ratio in [%.6f, %.4f], call count holds %s' % (lo, hi, ok))
er = rm = 0
for _ in range(20):
    d = 3
    U = uni(2 * d)
    Y0 = U[:, :d] @ dag(U[:, :d])
    Y = block_diag(I(2 * d), Y0, Y0, 0 * Y0)
    i0 = np.kron(np.ones((4, 1)) / 2, I(2 * d)[:, :d])
    X = dag(i0) @ Y @ i0
    P = i0 @ dag(i0)
    R = (2 * P - I(8 * d)) @ (I(8 * d) - 2 * Y)
    n = 8
    a = np.sqrt(2 / n) * np.sin(np.pi * np.arange(n) / n)
    St = np.fft.fft(np.array([a[j] * np.linalg.matrix_power(R, j) @ i0 for j in range(n)]), axis=0) / np.sqrt(n)
    S = 0
    for y in range(n):
        for h in itertools.chain(*[itertools.product((0, 1), repeat=c) for c in (1, 2, 3)]):
            v = St[y]
            for t, b in enumerate(h):
                v = (Y if b else I(8 * d) - Y) @ v
                v = (P if t == len(h) - 1 else I(8 * d) - P) @ v
            K = dag(i0) @ v
            er = max(er, abs(K @ X - X @ K).max())
            D = (X - np.sin(np.pi * y / n) ** 2 * I(d)) @ K
            S = S + dag(D) @ D
    rm = max(rm, np.linalg.eigvalsh(S)[-1] / (np.pi / 2 / n) ** 2)
print('Dephase: 20 explicit walks, histories commute with X to %.0e, mean square / bound <= %.2f' % (er, rm))
# realisation of H'/nu', the state of the game, B as a block, rate step with three places
e1 = e2 = e3 = 0
wr = -9
for rep in range(40):
    d, K, N, nv, t = 2, 6, 3, 2, 2
    W = uni(K)
    io = W[:, :d]
    op = [
        dict((int(p), int(rng.integers(nv))) for p in rng.choice(N, size=rng.integers(0, t + 1), replace=False))
        for _ in range(K)
    ]
    okk = rng.random(K) < 0.8
    mu = rng.choice([0.2, 0.45, 0.7])
    ga = mu / 7
    th = rng.choice([0.01, 0.1])
    g = ga * np.sqrt(th)
    n1, n2_ = 8 / 7, 1.5
    act = [okk[o] and mu * len(op[o]) < 1 for o in range(K)]
    E = lambda o: np.diag(I(K)[o])
    bx = lambda p, m: kron(I(3**p), m, I(3 ** (N - p - 1)))
    sw = lambda u: np.outer(I(3)[0], I(3)[u + 1]) + np.outer(I(3)[u + 1], I(3)[0])
    S = 3**N
    IO = np.kron(io, I(S))

    def Hbig(skip):
        return sum(
            np.kron(
                E(o),
                (
                    sum((mu * I(S) + (ga * bx(p, sw(u)) if p != skip else 0) for p, u in op[o].items()), 0 * I(S))
                    if act[o]
                    else I(S)
                ),
            )
            for o in range(K)
        )

    # registers: index (idle,1,2) x coin of 8; accept 7/8 if inactive; else on index j accept 6/8 + (2/8)(1+swap)/2
    def Ybig(skip):
        cap = [j for j in (1, 2) if j < 1 / mu]
        amp = np.array([np.sqrt(1 - mu * len(cap))] + [np.sqrt(mu) * (j in cap) for j in (1, 2)])
        bl = []
        for j in range(3):
            for c in range(8):
                M = 0
                for o in range(K):
                    pl = sorted(op[o])
                    if not act[o]:
                        x = I(S) * (c < 7)
                    elif j == 0 or j > len(pl):
                        x = 0 * I(S)
                    elif c < 6:
                        x = I(S)
                    else:
                        p = pl[j - 1]
                        s = sw(op[o][p])
                        x = I(S) * (c == 6) if p == skip else bx(p, (s @ s + s) / 2 + (I(3) - s @ s) * (c == 6))
                    M = M + np.kron(E(o), x)
                bl.append(M)
        return bl, np.kron(amp, np.ones(8) / np.sqrt(8))

    bl, am = Ybig(None)
    H = dag(IO) @ Hbig(None) @ IO
    e1 = max(
        e1,
        max(abs(y @ y - y).max() for y in bl),
        abs(sum(a * a * dag(IO) @ y @ IO for a, y in zip(am, bl)) - H / n1).max(),
    )
    ev, V = np.linalg.eigh(H)
    assert ev[0] > -1e-12 and ev[-1] < n1 + 1e-12
    ee = ev[rng.integers(len(ev))]
    Xi = V @ (np.exp(-(((ev - ee) / (ga * th)) ** 2)) * cx(len(ev)))
    Xi /= np.linalg.norm(Xi)
    ro = ee * Xi - H @ Xi
    big = (IO @ Xi).reshape((K,) + (3,) * N)
    for p in range(N):
        cut = lambda v, u, k: np.take(v.reshape((k,) + (3,) * N), u, axis=p + 1).reshape(-1)
        Tm = [np.kron(np.diag([1.0 * (act[o] and op[o].get(p) == u) for o in range(K)]), I(S // 3)) for u in range(nv)]
        Th = sum(Tm)
        i3 = np.kron(io, I(S // 3))
        x0 = cut(Xi, 0, d)
        xm = [cut(Xi, u + 1, d) for u in range(nv)]
        z = [np.r_[Tm[u] @ i3 @ x0, Tm[u] @ i3 @ xm[u]] for u in range(nv)]
        gm = np.zeros((2, K, S // 3), complex)
        # the game: keep active omega whose j-th place is p, box empty or equal; move the alternative to a qubit
        for o in range(K):
            if act[o] and p in op[o]:
                gm[0, o] = np.take(big[o], 0, axis=p).ravel()
                gm[1, o] = np.take(big[o], op[o][p] + 1, axis=p).ravel()
        e2 = max(e2, abs(gm.ravel() - sum(z)).max())
        sel = np.take(np.arange(d * S).reshape((d,) + (3,) * N), 0, axis=p + 1).ravel()
        De = ee * I(d * S // 3) - (dag(IO) @ Hbig(p) @ IO)[np.ix_(sel, sel)]
        bp, _ = Ybig(p)
        Rf = sum(a * a * dag(IO) @ (I(K * S) - 2 * y) @ IO for a, y in zip(am, bp))[np.ix_(sel, sel)]
        e3 = max(e3, abs((ee - n1 / 2) * I(len(sel)) + n1 / 2 * Rf - De).max())
        assert abs(ee - n1 / 2) + n1 / 2 + ga + 2 * g <= n2_
        M = K * S // 3
        B = np.block([[g * I(M), 0 * I(M), -ga * Th @ i3], [0 * dag(i3), g * dag(i3) @ Th, -De]]) / n2_
        tau = (ga * th / n2_) ** 2
        F = (tau * np.linalg.inv(dag(B) @ B + tau * I(B.shape[1])))[: 2 * M, : 2 * M]
        v = sum(z)
        n2 = lambda q: np.linalg.norm(q) ** 2
        a, b = n2(v[:M]), n2(v[M:])
        c = sum(n2(Th @ i3 @ y) for y in xm) - b
        u0 = th * n2(x0) + n2(cut(ro, 0, d)) / g**2
        u1 = th * (a + sum(map(n2, xm))) + sum(n2(cut(ro, u + 1, d)) for u in range(nv)) / g**2
        wr = max(
            wr,
            a + b - np.real(v.conj() @ F @ v) - u0,
            sum(np.real(y.conj() @ F @ y) for y in z) - (a / 9 + 25 * b / 9 + 4 * (c + u1) / 9),
        )
print(
    '40 cases x 3 places: realisation of H\' %.0e, game state %.0e, Delta as a block %.0e, (U),(M) excess %.1e'
    % (e1, e2, e3, wr),
    flush=True,
)
# Lemma 3 on light (rarely opened) places: one state opens each of N places with probability x; run all of Fill for a
# range of x
z = 1.0
best = 0
for x in np.logspace(-3.5, -0.8, 14):
    N = 4
    io = np.sqrt(np.r_[[x] * N, 1 - N * x])[:, None]
    op = [{p: 0} for p in range(N)] + [{}]
    st = fill(np.ones((1, 1)), io, np.ones(N + 1, bool), op, N, 1, z, 1)
    best = max(best, 1 - sum(np.real(r[0, 0]) * (1 - x * (N - len(tb))) for tb, r in st.items()))
print('light places: largest loss / zeta %.3f' % best, flush=True)
# forking: n challenges, unique responses, random projectors that do not commute
z = 0.4
w = -9
for rep in range(10):
    n, d = 5, 4
    Ps = [uni(d) for _ in range(n)]
    rk = 1 + rep % 3
    io = np.vstack(Ps) / np.sqrt(n)
    ok = np.tile(np.arange(d) < rk, n)
    op = [{j: 0} for j in range(n) for _ in range(d)]
    e, V = np.linalg.eigh(dag(io) @ (ok[:, None] * io))
    psi = V[:, -1] if rep % 2 else uni(d)[:, 0]
    eta = np.linalg.norm(ok * (io @ psi)) ** 2
    st = fill(np.outer(psi, psi.conj()), io, ok, op, n, 1, z, 1)
    w = max(w, (eta - sum(np.real(np.trace(r)) * len(tb) for tb, r in st.items()) / n) / z)
print('forking: 10 provers, largest (eta - E|W|/n)/zeta %.2f' % w)
