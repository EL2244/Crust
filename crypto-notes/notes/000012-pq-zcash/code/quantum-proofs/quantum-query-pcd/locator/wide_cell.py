# |W F|^2 <= eps (W: bad challenge, F: empty cell, Q: its labels) for a wide cell (two cube points), Bad = p pairs out of p^2.
# usage: p m d trials; d = 3 is a control
import sys
from labels import *

p, m, d, trials = map(int, sys.argv[1:5])
s = Model(p, m, d)
r = random.Random(9)
g = np.random.default_rng(9)
n = nt = over = 0
mx = 0
for trial in range(trials):
    w, w2 = r.sample(range(s.N), 2)
    xi = s.cube[w]
    ctx = (xi, r.randrange(m), [r.choice([(xi[i],), (2, 3), (xi[i], 2)]) for i in range(m)])
    mo = r.choice([['line'], ['line', 'grid'], ['grid'], ['edge', 'line'], ['rand', 'line']])
    u = r.choice([1, 2]) if p <= 5 else 1
    J = [s.point(r, r.choice(mo), ctx) for _ in range(u)]
    if {w, w2} & s.R(J):
        continue
    phi = sum(r.randrange(1, p) * s.ev(s.point(r, r.choice(mo), ctx)) for _ in range(r.randrange(1, 4))) % p
    G = [s.ev(z) for z in J]
    if nullspace(np.array([x.reshape(-1) for x in G + [s.ev(xi), s.ev(s.cube[w2])]]), p):
        continue
    Q = []
    for b in itertools.product(range(p), repeat=u):
        B, psi, _ = s.loc((phi + sum(x * y for x, y in zip(b, G))) % p)
        if w not in B and w2 not in B:
            Q.append(b + ((-psi[w]) % p, (-psi[w2]) % p))
    n += 1
    if len(Q) < 2:
        continue
    nt += 1
    X = np.array(list(itertools.product(range(p), repeat=u + 2)))
    F = np.exp(2j * np.pi * (X @ np.array(Q).T % p) / p) / p ** ((u + 2) / 2)
    best = 0
    for _ in range(3):
        v = g.normal(size=len(Q)) + 1j * g.normal(size=len(Q))
        for _ in range(6):
            y = np.argsort(-np.abs(F @ v).reshape(-1, p * p), 1)[:, :p]
            A = F[(np.arange(p**u)[:, None] * p * p + y).ravel()]
            ev, V = np.linalg.eigh(A.conj().T @ A)
            v = V[:, -1]
        best = max(best, ev[-1] * p)
    mx = max(mx, best)
    over += best > 1 + 1e-9
print('WF wide', 'p', p, 'm', m, 'd', d, 'cosets', n, 'with |Q|>1', nt, 'max/eps %.6f' % mx, 'over', over)
