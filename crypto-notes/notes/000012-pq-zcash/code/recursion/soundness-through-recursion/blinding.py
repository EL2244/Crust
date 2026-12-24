# Two steps in the proof of Lemma 3, computed with explicit matrices on small cases:
# the overlap of the database measurements Theta_0 and Theta_1 (World 2), and the Grover step.
# N is the number of values per cell (L in the proof), S the nonempty set of unblinded values,
# u the probability that a value is unblinded, c the number of cells, and eta is |s/L - 1/4| (at most theta in the
# proof).
import numpy as np, itertools, math


def setup(N, u):
    Ss = [S for S in range(1, 2**N)]
    sz = np.array([bin(S).count('1') for S in Ss])
    p = u**sz * (1 - u) ** (N - sz)
    p /= p.sum()
    mem = np.array([[(S >> a) & 1 for a in range(N)] for S in Ss], float)
    return sz, p, mem


def kraus(N, u):
    # outcome (S, d) d in {bot,0..N-1}; each outcome is a functional/operator on C^N. U is Theta_0 and W is Theta_1
    sz, p, mem = setup(N, u)
    plus = np.ones(N) / math.sqrt(N)
    Pp = np.eye(N) - np.outer(plus, plus)
    U = []
    W = []
    for s, pr, m in zip(sz, p, mem):
        amp = math.sqrt(pr * N / s)
        st = m / math.sqrt(s)
        U.append(math.sqrt(pr) * plus)
        W.append(amp * st)  # bot
        D = np.diag(m)
        Q = D - np.outer(st, st)
        for a in range(N):
            U.append(amp * m[a] * Pp[a])
            W.append(amp * Q[a])
    return np.array(U), np.array(W), sz, p, mem


for N, u in [(4, 0.25), (4, 0.5), (8, 0.25), (8, 0.5), (12, 0.25), (12, 0.5)]:
    U, W, sz, p, mem = kraus(N, u)
    d2 = (N * (p / sz).sum() - 1) / (N - 1)
    assert np.allclose(U.T @ U, np.eye(N)) and np.allclose(W.T @ W, np.eye(N))
    op = np.linalg.norm(U - W, 2) ** 2
    # blinded prob of another value given d
    pb_bot = (p * (1 - mem[:, 0])).sum()
    w = p * N / sz * mem[:, 0]
    pb_val = (w * (1 - mem[:, 1])).sum() / w.sum()
    line = f"N={N} u={u} delta2={d2:.4f} N*delta2={N*d2:.3f} |U-W|^2={op:.4f} <=2delta2={2*d2:.4f} Pr[blind|bot]={pb_bot:.4f} Pr[blind|val]={pb_val:.4f}"
    if N <= 8:
        # c cells, states with <=t non-plus cells: norm of U^c-W^c via Gram G=U^T W
        G = U.T @ W
        plus = np.ones(N) / math.sqrt(N)
        P = np.outer(plus, plus)
        Pp = np.eye(N) - P
        c = 3
        Gc = np.kron(np.kron(G, G), G)
        for t in (1, 2, 3):
            Pt = sum(
                np.kron(np.kron(*[(Pp if b else P) for b in bs[:2]]), (Pp if bs[2] else P))
                for bs in itertools.product((0, 1), repeat=3)
                if sum(bs) <= t
            )
            M = Pt @ (2 * np.eye(N**c) - Gc - Gc.T) @ Pt
            line += f" | t={t}: {np.linalg.eigvalsh(M).max():.4f}<={2*t*d2:.4f}"
    print(line)
for n in (8, 12, 16):
    N = 2**n
    from math import lgamma, exp, log

    e = sum(
        exp(lgamma(N + 1) - lgamma(s + 1) - lgamma(N - s + 1) + s * log(0.25) + (N - s) * log(0.75)) / s
        for s in range(1, N + 1)
    )
    print("N=2^%d u=1/4 N*delta2=%.4f" % (n, N * (N * e - 1) / (N - 1)))
# Grover step: |C'-C| <= 5.1 eta, exact matrices
for N, s in ((256, 62), (256, 63), (256, 64), (256, 66), (1024, 248), (1024, 264)):
    eta = abs(s / N - 0.25)
    plus = np.r_[np.ones(N) / math.sqrt(N), 0]
    bot = np.r_[np.zeros(N), 1]
    u = np.r_[np.ones(s) / math.sqrt(s), np.zeros(N - s), 0]
    G = np.eye(N + 1)
    P = np.outer(plus, plus)[:N, :N]
    G[:N, :N] = (2 * P - np.eye(N)) @ np.diag([-1.0] * s + [1.0] * (N - s))
    C = lambda a: np.eye(N + 1) - np.outer(a - bot, a - bot)
    print(N, s, "eta", eta, "norm", round(float(np.linalg.norm(G @ C(plus) @ G.T - C(u), 2)), 6), "bound", 5.1 * eta)
# overlap operator for a symmetric distribution of S, conditioned on its size
for N, sizes in ((6, (1, 2)), (8, (2, 3)), (10, (2, 3))):
    Ss = [S for k in sizes for S in itertools.combinations(range(N), k)]
    p = np.array([0.25 ** len(S) * 0.75 ** (N - len(S)) for S in Ss])
    p /= p.sum()
    plus = np.ones(N) / math.sqrt(N)
    Pp = np.eye(N) - np.outer(plus, plus)
    U = []
    W = []
    for S, pr in zip(Ss, p):
        mm = np.zeros(N)
        mm[list(S)] = 1
        s = len(S)
        amp = math.sqrt(pr * N / s)
        st = mm / math.sqrt(s)
        U.append(math.sqrt(pr) * plus)
        W.append(amp * st)
        Qm = np.diag(mm) - np.outer(st, st)
        for a in range(N):
            U.append(amp * mm[a] * Pp[a])
            W.append(amp * Qm[a])
    U = np.array(U)
    W = np.array(W)
    d2 = (N * sum(pr / len(S) for S, pr in zip(Ss, p)) - 1) / (N - 1)
    print(N, "G ok", np.allclose(U.T @ W, np.outer(plus, plus) + (1 - d2) * Pp), round(float(d2), 6))
print("log2 2(3/4)^2048", 1 + 2048 * math.log2(0.75), "log2 2e^-2048", 1 - 2**11 * math.log2(math.e))
