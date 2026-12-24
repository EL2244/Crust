# Operator inequalities for forks, bad challenges, the read and classical queries, on dense random instances. Arguments:
# read|forks [seed].
import numpy as np, math, sys
from numpy.linalg import eigvalsh, eigh, inv, norm, qr

rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def haar(n, s=None):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    if s is None:
        return qr(z)[0]
    h = (z + z.conj().T) / 2 / math.sqrt(n)
    w, v = eigh(h)
    return (v * np.exp(1j * s * w)) @ v.conj().T


def fn(X, f):
    w, v = eigh((X + X.conj().T) / 2)
    return (v * f(np.clip(w, 0, 1))) @ v.conj().T


POLY = {2: 7, 3: 11, 4: 19}


def mul(a, b, e):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> e:
            a ^= POLY[e]
    return r


def tr(a, e):
    t = 0
    for _ in range(e):
        t ^= a
        a = mul(a, a, e)
    return t & 1


def gs(s, m, n):
    th = np.arcsin(np.sqrt(s))
    g = sum(np.sin(2 * j * th) ** 2 for j in range(1, n + 1)) / n
    return 1 - (1 - s) * (1 - g) ** m


def read(e, k, q, tau, m, honest):
    # cell z=(zero bit,a), other cell, A=(address,y,bit)
    K = 1 << e
    NA = K**k
    C = 2 * NA
    C2 = 2 if e < 4 else 1
    W = 2 * K * 2
    dig = lambda a: [(a // K**i) % K for i in range(k)]
    ip = lambda a, b: np.bitwise_xor.reduce([mul(x, y, e) for x, y in zip(dig(a), dig(b))])
    val = [o for o in range(NA) if rng.random() < 0.4] or [1]
    D = C * C2 * W
    idx = np.arange(D)
    cz = idx // (C2 * W)
    y = (idx % (2 * K)) // 2
    bit = idx % 2
    zero = cz // NA == 0
    a = cz % NA

    def step():  # U then query, block diagonal in the cells
        U = haar(W, None if not honest else rng.choice([0.2, 0.6, 1.5]))
        q0 = []
        om = [val[rng.integers(len(val))], rng.integers(NA)]
        for c in range(C):
            if honest:
                P = np.zeros((2 * K, 2 * K))
                for yy in range(K):
                    for b in range(2):
                        P[2 * (yy ^ ip(c % NA, om[b])) + b, 2 * yy + b] = 1
                q0.append(P @ haar(2 * K, 0.2))
            else:
                q0.append(haar(2 * K))
        q1 = [haar(2 * K) for _ in range(C2)]
        return U, q0, q1

    # A_t as block lists
    blocks = [[np.eye(W, dtype=complex) for _ in range(C * C2)]]
    for t in range(q):
        U, q0, q1 = step()
        nb = []
        for c in range(C):
            for d in range(C2):
                O = np.zeros((W, W), complex)
                O[: 2 * K, : 2 * K] = q0[c]
                O[2 * K :, 2 * K :] = q1[d]
                nb.append(blocks[-1][c * C2 + d] @ U @ O)
        blocks.append(nb)
    keep = np.where(zero & (rng.random(D) < rng.choice([0.5, 0.9, 1])))[0]
    Lam = 2 * q + 1
    w = [2 / Lam] * q + [1 / Lam]  # blocks[0] is time q, blocks[q] is time 0

    def frame(vecs, t):  # columns: A_t (vec (x) basis of other cell and A), restricted to keep
        out = []
        for v in vecs:
            Mx = np.zeros((D, C2 * W), complex)
            for c in range(C):
                if v[c] != 0:
                    for d in range(C2):
                        Mx[(c * C2 + d) * W : (c * C2 + d + 1) * W, d * W : (d + 1) * W] = v[c] * blocks[t][c * C2 + d]
            out.append(Mx[keep])
        return np.hstack(out)

    plus = np.array([1.0] * NA + [0.0] * NA) / math.sqrt(NA)
    B = sum(w[t] * (lambda S: S @ S.conj().T)(frame([plus], t)) for t in range(q + 1))
    n = len(keep)
    I = np.eye(n)
    F = tau * inv(B + tau * I)
    Cm = np.zeros((n, n), complex)
    Ec = np.zeros((n, n), complex)
    nn = math.ceil(math.sqrt(2 / (m * tau)))
    for g in range(1, K):
        ph = np.array([(-1.0) ** tr(mul(g, int(v), e), e) for v in range(K)])[y[keep]]
        vec = []
        for o in val:
            f = np.array([(-1.0) ** tr(mul(g, int(ip(x, o)), e), e) for x in range(NA)]) / math.sqrt(NA)
            vec += [np.r_[f, 0 * f], np.r_[0 * f, f]]
        Qg = sum(w[t] * (lambda S: S @ S.conj().T)(frame(vec, t)) for t in range(q + 1))
        Qg = ph[:, None] * Qg * ph[None, :]
        Cm += Qg / (K - 1)
        Ec += fn(Qg, lambda s: gs(s, m, nn)) / (K - 1)
    E = fn(Cm, lambda s: gs(s, m, nn))
    ex = ec = ew = -9
    for o in val:
        M = np.diag((y[keep] == np.array([ip(int(x), o) for x in range(NA)])[a[keep]]) * 1.0)
        G = I - K / (K - 2) * (I - M) - F
        ex = max(ex, eigvalsh(G - E)[-1])
        ec = max(ec, eigvalsh(G - Ec)[-1])
        ew = max(ew, eigvalsh(M - Ec - F)[-1])
    bad = rng.random(NA) < 0.3
    eps = bad.mean()
    Dm = np.diag((bad[a[keep]] & (bit[keep] == 0)) * 1.0)
    return ex - 0.75**m, ew - 0.75**m - 2 / (K - 2), ec - 0.75**m, eigvalsh(Dm - (1 + eps / tau) * F)[-1]


def forks(n, eps, sched, tau0, grover):
    # n cells, each span(bad, uniform over good); A=(address, work bit, one kept address register per classical query)
    qc = sched.count('c')
    q = sched.count('q')
    W = n * 2 * n**qc
    G = 1 << n
    amp = np.array(
        [np.prod([math.sqrt(eps) if g >> z & 1 else math.sqrt(1 - eps) for z in range(n)]) for g in range(G)]
    )
    ia = np.arange(W)
    ad = ia // (2 * n**qc)
    cp = [(ia // n**j) % n for j in range(qc)]

    def U(done):  # acts on address, work and unused kept registers, controlled on used ones
        if grover:
            d = 2 * np.ones((n, n)) / n - np.eye(n)
            return np.kron(d, np.eye(W // n))
        R = np.zeros((W, W), complex)
        nd = n**done
        for r in range(nd):
            s = np.where(ia % nd == r)[0]
            R[np.ix_(s, s)] = haar(len(s), rng.choice([None, 0.5]))
        return R

    ops = []
    addr = []
    done = 0
    for ch in sched:
        A = ad if ch == 'q' else cp[done]
        if ch == 'c':
            done += 1
        Os = []
        loc = {(z, b): (haar(2) if not grover else (-1.0) ** b * np.eye(2)) for z in range(n) for b in range(2)}
        for g in range(G):
            O = np.zeros((W, W), complex)
            h = n**qc
            for i in ia[(ia // h) % 2 == 0]:
                O[np.ix_([i, i + h], [i, i + h])] = loc[A[i], g >> A[i] & 1]
            Os.append(O)
        u = U(done)
        ops.append([u @ O for O in Os])
        addr.append(A)
    L = len(sched)
    At = [None] * (L + 1)
    At[L] = [np.eye(W)] * G
    for t in range(L - 1, -1, -1):
        At[t] = [At[t + 1][g] @ ops[t][g] for g in range(G)]
    s0 = np.kron(np.ones(n) / math.sqrt(n), np.eye(W // n)[0]) if grover else haar(W)[:, 0]
    phi = np.concatenate([amp[g] * At[0][g] @ s0 for g in range(G)])
    Lam = 2 * q + math.sqrt(qc + 1)
    tot = 0
    pb = 0
    worstD = 0
    proj = 0
    for z in range(n):

        def col(t, mask=None):
            S = np.zeros((G * W, (G // 2) * W), complex)
            r = 0
            for g in range(G):
                if g >> z & 1:
                    continue
                for b in range(2):
                    gg = g | b << z
                    S[gg * W : (gg + 1) * W, r * W : (r + 1) * W] = (
                        (math.sqrt(eps) if b else math.sqrt(1 - eps))
                        * At[t][gg]
                        * (1 if mask is None else mask[None, :])
                    )
                r += 1
            return S @ S.conj().T

        B = 0
        J = np.ones(W)
        Pc = 0
        for t, ch in enumerate(sched):
            if ch == 'q':
                B = B + (col(t) + col(t + 1)) / Lam
            else:
                first = J * (addr[t] == z)
                Pc = Pc + col(t, first)
                J = J - first
        Pc = Pc + col(L, J)
        proj = max(proj, norm(Pc @ Pc - Pc, 2))
        B = B + math.sqrt(qc + 1) / Lam * Pc
        badm = np.repeat([g >> z & 1 for g in range(G)], W) == 1
        keep = np.where((np.tile(ad, G) == z) & (badm if grover else rng.random(G * W) < 0.8))[0]
        Bk = B[np.ix_(keep, keep)]
        ch = phi[keep]
        tot += tau0 * np.real(ch.conj() @ np.linalg.solve(Bk + tau0 * np.eye(len(keep)), ch))
        dd = np.where(badm[keep])[0]
        worstD = max(worstD, norm(Bk[np.ix_(dd, dd)], 2) / eps)
        pb += norm(ch[dd]) ** 2
    return tot / (tau0 * Lam**2), worstD, proj, pb / ((eps + tau0) * Lam**2)


if __name__ == "__main__":
    for e, k, N in ([] if sys.argv[1] == 'forks' else [(2, 1, 60), (2, 2, 9), (3, 1, 30), (4, 1, 9)]):
        r = [
            read(
                e,
                k,
                int(rng.integers(1, 4)),
                rng.choice([0.3, 0.03, 0.003, 3e-4]),
                int(rng.choice([8, 20, 40])),
                i % 3 > 0,
            )
            for i in range(N)
        ]
        print(
            "read |K|=%d k=%d cases %d: max eig of 1-E-(|K|/(|K|-2))(1-M)-F-(3/4)^m = %.2e; control (walk about Pi for each gamma): sharp form fails %d (max %.3f), form with 2/(|K|-2) fails %d (max %.3f); bad challenge max eig %.1e"
            % (
                1 << e,
                k,
                N,
                max(x[0] for x in r),
                sum(x[2] > 1e-9 for x in r),
                max(x[2] for x in r),
                sum(x[1] > 1e-9 for x in r),
                max(x[1] for x in r),
                max(x[3] for x in r),
            ),
            flush=True,
        )
    if sys.argv[1] == 'read':
        sys.exit()
    for sched in ['q', 'qq', 'c', 'cc', 'qc', 'cq', 'cqc', 'qcq', 'ccq']:
        r = [forks(3, rng.choice([0.5, 0.1, 0.01]), sched, rng.choice([1e-1, 1e-3, 1e-6]), False) for i in range(8)]
        print(
            "forks",
            sched,
            "max ratio %.4f, |DS|^2/eps %.6f, projector defect %.1e" % tuple(max(x[j] for x in r) for j in range(3)),
            flush=True,
        )
    for sched in ['q', 'qq']:
        r = forks(6, 1e-3, sched, 1e-7, True)
        print("grover n=6", sched, "ratio %.4f, Pr[bad]/((eps+tau0)Lam^2) %.4f" % (r[0], r[3]), flush=True)
