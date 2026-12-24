# One-cell operator norms, and |W F|^2 <= eps on cosets of <J, ev_xi> (W: bad challenge, F: empty cell, Q: its labels; d
# in 'cell': the density of L).
# usage: cell trials | p m d located trials; d = 3 and located = 1 are controls
import sys
from labels import *


def cell(trials):
    r = random.Random(5)
    n = 0
    mx = [0, 0, 0, 0]
    ctl = [0, 0]
    for trial in range(trials):
        Y = r.choice([2, 3, 4, 8, 16, 32, 64])
        l = r.randrange(1, max(2, Y // r.choice([1, 2, 4, 8, 16]) + 1))
        l = min(l, Y)
        de = l / Y
        ph = np.append(np.ones(Y) / Y**0.5, 0)
        a = ph.copy()
        a[Y] = -1
        S = np.eye(Y + 1) - np.outer(a, a)
        L = np.diag([1.0] * l + [0.0] * (Y + 1 - l))
        k = r.randrange(1, l + 1)
        tau = [1 + (i if i < k else r.randrange(k)) for i in range(l)] + [0] * (Y + 1 - l)
        P = [np.diag([float(t == j) for t in tau]) for j in range(k + 1)]
        nr = lambda X: np.linalg.norm(X, 2)
        c = nr(np.vstack([S @ p - p @ S for p in P]))
        mx[0] = max(mx[0], nr(S @ L - L @ S) / (2 * de) ** 0.5)
        mx[1] = max(mx[1], c / (2 * de**0.5 + 3 * de))
        mx[3] = max(mx[3], c / (2 * de**0.5))
        Pr = np.eye(Y + 1) - np.outer(ph, ph)
        K = sum(np.outer(p @ ph, p @ ph) for p in P)
        mx[2] = max(mx[2], np.linalg.eigvalsh(Pr @ (K - 2 * de * L) @ Pr).max())
        # constant 1 in place of 2
        ctl[0] = max(ctl[0], np.linalg.eigvalsh(Pr @ (K - de * L) @ Pr).max() / de)
        # reading the cell by address
        Pb = [np.diag([float(i == j) for i in range(Y + 1)]) for j in range(Y + 1)]
        if n % 20 == 0:
            ctl[1] = max(ctl[1], nr(np.vstack([S @ p - p @ S for p in Pb])))
        n += 1
    print(
        'cell n',
        n,
        'max |[S,L]|/sqrt(2d) %.4f; |[S,M]|/(2sqrt d+3d) %.4f; /(2 sqrt d) %.4f; max eig(K-2dL) on phi0-perp %.2e; controls: eig(K-dL)/d %.3f, read by address |[S,M]| %.3f'
        % (mx[0], mx[1], mx[3], mx[2], ctl[0], ctl[1]),
        flush=True,
    )


def wf(p, m, d, located, trials):
    s = Model(p, m, d)
    r = random.Random(6)
    g = np.random.default_rng(6)
    n = nt = over = 0
    mx = 0
    for trial in range(trials):
        w = r.randrange(s.N)
        xi = s.cube[w]
        ctx = (xi, r.randrange(m), [r.choice([(xi[i],), (2, 3), (xi[i], 2)]) for i in range(m)])
        mo = r.choice([['line'], ['line', 'grid'], ['grid'], ['edge', 'line'], ['rand', 'line']])
        u = r.choice([1, 2])
        J = [s.point(r, r.choice(mo), ctx) for _ in range(u)]
        if (w in s.R(J)) != located:
            continue
        G = [s.ev(z) for z in J] + [s.ev(xi)]
        if nullspace(np.array([x.reshape(-1) for x in G]), p):
            continue
        phi = sum(r.randrange(1, p) * s.ev(s.point(r, r.choice(mo), ctx)) for _ in range(r.randrange(1, 4))) % p
        Q = []
        for b in itertools.product(range(p), repeat=u):
            B, psi, _ = s.loc((phi + sum(x * y for x, y in zip(b, G))) % p)
            if w not in B:
                Q.append(b + ((-psi[w]) % p,))
        n += 1
        if len(Q) < 2:
            continue
        nt += 1
        X = np.array(list(itertools.product(range(p), repeat=u + 1)))
        F = np.exp(2j * np.pi * (X @ np.array(Q).T % p) / p) / p ** ((u + 1) / 2)
        best = 0
        for _ in range(4):
            v = g.normal(size=len(Q)) + 1j * g.normal(size=len(Q))
            for _ in range(8):
                y = np.abs(F @ v).reshape(-1, p).argmax(1)
                A = F[np.arange(p**u) * p + y]
                ev, V = np.linalg.eigh(A.conj().T @ A)
                v = V[:, -1]
            best = max(best, ev[-1] * p)
        mx = max(mx, best)
        over += best > 1 + 1e-9
    print(
        'WF',
        'p',
        p,
        'm',
        m,
        'd',
        d,
        'xi in R(J):',
        located,
        'cosets',
        n,
        'with |Q|>1',
        nt,
        'max |WF|^2/eps %.6f' % mx,
        'over',
        over,
        flush=True,
    )


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'cell':
        cell(int(a[1]))
    else:
        wf(int(a[0]), int(a[1]), int(a[2]), a[3] == '1', int(a[4]))
