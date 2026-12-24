# Recorded calls on a plain oracle: pinching, copying the transcript to the history, hits (Theorem 20); exact state
# vectors.
# usage: seed schedule (q query, c call)
import numpy as np, itertools, sys

Y = 3
BOT = 3
NC = 5  # cells 0,1 class A; cells 2+y last cells with slot (A,y)
rng = np.random.default_rng(int(sys.argv[1]))
sched = sys.argv[2]
Ds = list(itertools.product(range(4), repeat=NC))
idx = {d: i for i, d in enumerate(Ds)}
ND = len(Ds)
E = {(a, t): (int(rng.integers(2, 5)), int(rng.integers(0, Y))) for a in range(2, 5) for t in (0, 1, None)}


def tape(a, d):
    return 0 if d[0] == a - 2 else (1 if d[1] == a - 2 else None)


def col(d):
    return d[0] != BOT and d[0] == d[1]


def cyc(d):
    nx = {}
    for a in range(2, 5):
        if d[a] != BOT:
            b, y = E[(a, tape(a, d))]
            if d[b] == y:
                nx[a] = b
    for a in nx:
        b = a
        for _ in range(4):
            if b not in nx:
                break
            b = nx[b]
            if b == a:
                return True
    return False


def Lset(X, d, mode):
    L = set()
    if X < 2:
        if 'c' in mode and d[1 - X] != BOT:
            L.add(d[1 - X])
        if 's' in mode:
            L |= {a - 2 for a in range(2, 5) if d[a] != BOT}
    else:
        for a in range(2, 5):
            if (a != X and d[a] != BOT and 'e' in mode) or (a == X and 'o' in mode):
                b, y = E[(a, tape(a, d))]
                if b == X:
                    L.add(y)
    return L


av = np.array([1 / np.sqrt(Y)] * Y + [-1.0])
S = np.eye(4) - np.outer(av, av)


def Sop(X, mode):
    M = np.zeros((ND, ND))
    for d in Ds:
        if d[X] != BOT:
            continue
        L = Lset(X, d, mode)
        P = np.diag([1.0 if y in L else 0.0 for y in range(4)])
        Q = np.eye(4) - P
        B = P + Q @ S @ Q
        ii = [idx[d[:X] + (y,) + d[X + 1 :]] for y in range(4)]
        M[np.ix_(ii, ii)] = B
    return M


modes = ['', 'cs', 'cseo', 'ceo', 'cse']
SS = {m: [Sop(X, m) for X in range(NC)] for m in modes}
Darr = np.array(Ds)
bad = np.array([col(d) or cyc(d) for d in Ds])
CY = np.array([cyc(d) for d in Ds])
TP = {a: np.array([{0: 0, 1: 1, None: 2}[tape(a, d)] for d in Ds]) for a in range(2, 5)}
NA = NC * Y
Us = {}


def U(h):
    if h not in Us:
        r = np.random.default_rng(abs(hash(h)) % 2**32 + int(sys.argv[1]))
        A = r.normal(size=(NA, NA)) + 1j * r.normal(size=(NA, NA))
        Us[h] = np.linalg.qr(A)[0]
    return Us[h]


w = np.exp(2j * np.pi / Y)


def query(v, rec, m):
    o = np.zeros_like(v)
    for X in range(NC):
        val = np.where(Darr[:, X] == BOT, 0, Darr[:, X])
        for b in range(Y):
            u = v[X * Y + b]
            if X not in rec:
                u = SS[m][X] @ u
            u = u * w ** (b * val)
            if X not in rec:
                u = SS[m][X] @ u
            o[X * Y + b] = u
    return o


def run(m, copy):
    tot = {'bad': 0, 'cyc': 0, 'nu': 0, 'w': 0}

    def go(v, h, rec, i):
        if np.vdot(v, v).real < 1e-22:
            return
        if i == len(sched):
            p = (abs(v) ** 2).sum(0)
            tot['bad'] += p[bad].sum()
            tot['cyc'] += p[CY].sum()
            tot['w'] += p.sum()
            return
        v = U(h + (i,)) @ v
        if sched[i] == 'q':
            return go(query(v, rec, m), h, rec, i + 1)
        for X in range(NC):
            u = np.zeros_like(v)
            u[X * Y : X * Y + Y] = v[X * Y : X * Y + Y]
            if X in rec:
                go(u, h + ((X, 9),), rec, i + 1)
                continue
            tot['nu'] += (abs(u[:, Darr[:, X] != BOT]) ** 2).sum()
            u = u @ SS[m][X].T
            for y in range(4):
                uy = u * (Darr[:, X] == y)
                if copy and X >= 2 and y != BOT:
                    for t in range(3):
                        go(uy * (TP[X] == t), h + ((X, y),), rec | {X}, i + 1)
                else:
                    go(uy, h + ((X, y),), rec | {X}, i + 1)

    v = np.zeros((NA, ND), complex)
    v[0, idx[(BOT,) * NC]] = 1
    go(v, (), frozenset(), 0)
    return {k: round(float(x), 6) for k, x in tot.items()}


def hits(carry):
    # errors L_hist(S-1) of the first pinch on true states, carried on by 'carry'; count contributors per final history
    res = {'max': 0, 'sum2': 0, 'sq': 0}

    def go(v, es, h, rec, i):
        es = [e for e in es if np.vdot(e, e).real > 1e-20]
        if np.vdot(v, v).real < 1e-22 and not es:
            return
        if i == len(sched):
            res['max'] = max(res['max'], len(es))
            if es:
                s = sum(es)
                res['sum2'] += np.vdot(s, s).real
                res['sq'] += sum(np.vdot(e, e).real for e in es)
            return
        Uh = U(h + (i,))
        v = Uh @ v
        es = [Uh @ e for e in es]
        if sched[i] == 'q':
            return go(query(v, set(rec), ''), [query(e, set(rec), carry) for e in es], h, rec, i + 1)
        for X in range(NC):

            def cut(z):
                u = np.zeros_like(z)
                u[X * Y : X * Y + Y] = z[X * Y : X * Y + Y]
                return u

            u = cut(v)
            ee = [cut(e) for e in es]
            if X in rec:
                go(u, ee, h + ((X, 9),), rec, i + 1)
                continue
            dh = tuple(rec.get(c, BOT) for c in range(NC))
            Lh = Lset(X, dh, 'cs')
            su = u @ SS[''][X].T
            new = (su - u) * np.isin(Darr[:, X], list(Lh))
            ee = [e @ SS[carry][X].T for e in ee] + [new]
            for y in range(4):
                k = Darr[:, X] == y
                r2 = dict(rec)
                r2[X] = y
                go(su * k, [e * k for e in ee], h + ((X, y),), r2, i + 1)

    v = np.zeros((NA, ND), complex)
    v[0, idx[(BOT,) * NC]] = 1
    go(v, [], (), {}, 0)
    return {k: round(float(x), 5) for k, x in res.items()}


print(
    sched,
    'true',
    run('', 0),
    'true+copy',
    run('', 1)['cyc'],
    '| first pinch',
    run('cs', 0),
    'first pinch+copy',
    run('cs', 1)['cyc'],
    '| both pinches',
    run('cseo', 1)['bad'],
    'ctl no slots',
    run('ceo', 0)['bad'],
    'ctl no self',
    run('cse', 1)['bad'],
)
print(' hits pinched', hits('cs'), 'ctl true', hits(''))
