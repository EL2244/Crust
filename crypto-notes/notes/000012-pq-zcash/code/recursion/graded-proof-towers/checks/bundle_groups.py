# look-up run with a bundled cell and a background that is no permutation: the four call parts, their groups, the
# weights b, and the telescoped sum, exactly
import numpy as np, itertools, random, collections as co
from scipy.stats import unitary_group as ug


def go(N, order, plan, seed):
    rs = np.random.RandomState(seed)
    d0, d1, A = N * N + 1, N + 1, 3 * N

    def cell(M):
        a = np.ones(M + 1) / np.sqrt(M)
        a[M] = -1
        return np.eye(M + 1) - np.outer(a, a)

    S0, S1 = cell(N * N), cell(N)

    def S(v, H, only=None):
        if 0 not in H and only in (None, 0):
            v = np.einsum('ab,bcd->acd', S0, v)
        if 1 not in H and only in (None, 1):
            v = np.einsum('ab,cbd->cad', S1, v)
        return v

    val = lambda u, z0, z1: (None if z1 == N else z1) if u == 2 else (None if z0 == N * N else z0 // N**u % N)
    ce = lambda u: 1 if u == 2 else 0
    J = {
        y: np.array(
            [[next((t for t, u in enumerate(order) if val(u, a, b) == y), 3) for b in range(d1)] for a in range(d0)]
        )
        for y in range(N)
    }
    Pi = lambda v, y, f: v * f(J[y])[:, :, None]

    def O(v):
        w = np.zeros_like(v)
        for a in range(d0):
            for b in range(d1):
                for u in range(3):
                    w[a, b, u * N : (u + 1) * N] = np.roll(v[a, b, u * N : (u + 1) * N], val(u, a, b) or 0)
        return w

    Us = {}

    def U(h, v):
        if h not in Us:
            Us[h] = ug.rvs(A, random_state=rs)
        return v @ Us[h].T

    Hs = lambda h: {e[1] for e in h if e[0] == 'r'}

    def rec(v, h, c):  # uncompressed picture: record cell c
        if c in Hs(h):
            return [(h, v)]
        out = []
        for z in range((d0, d1)[c] - 1):
            w = np.zeros_like(v)
            if c == 0:
                w[z] = v[z]
            else:
                w[:, z] = v[:, z]
            if abs(w).max() > 1e-13:
                out.append((h + (('r', c, z),), w))
        return out

    ypick = lambda h: random.Random(str((seed, h))).randrange(N)

    def after(v, h, j):
        h = h + (('j', j, j < 3 and ce(order[j]) not in Hs(h)),)
        return rec(v, h, ce(order[j])) if j < 3 else [(h, v)]

    def exact(v, h, k, out):
        if abs(v).max() < 1e-13:
            return
        if k == len(plan):
            out[h] = out.get(h, 0) + v
            return
        s = plan[k]
        if s == 'q':
            exact(O(U(h + (k,), v)), h, k + 1, out)
        elif s == 'm':
            v = U(h + (k,), v)
            for b in (0, 1):
                exact(v * (np.arange(A) % 2 == b), h + (('m', b),), k + 1, out)
        elif s == 'f':
            for h2, w in rec(v, h, ypick(h) % 2):
                exact(w, h2, k + 1, out)
        else:
            y = ypick(h)
            for j in range(4):
                for h2, w in after(Pi(v, y, lambda t: t == j), h, j):
                    exact(w, h2, k + 1, out)

    parts = [co.defaultdict(list) for _ in range(4)]
    fin = {}
    bs = [0]

    def look(v, h, k):  # v compressed
        if abs(v).max() < 1e-13:
            return
        H = Hs(h)
        if k == len(plan):
            fin[h] = S(v, H)
            return
        s = plan[k]
        if s == 'q':
            look(S(O(S(U(h + (k,), v), H)), H), h, k + 1)
        elif s == 'm':
            v = U(h + (k,), v)
            for b in (0, 1):
                look(v * (np.arange(A) % 2 == b), h + (('m', b),), k + 1)
        elif s == 'f':
            c = ypick(h) % 2
            if c not in H:
                bs[0] += np.linalg.norm(v[:-1] if c == 0 else v[:, :-1]) ** 2
            for h2, w in rec(S(v, H), h, c):
                look(S(w, Hs(h2)), h2, k + 1)
        else:
            y = ypick(h)
            new = sum(1 for e in h if e[0] == 'j' and e[2])
            T = lambda x: sum(Pi(S(Pi(x, y, lambda t: t > u), H), y, lambda t: t == u) for u in range(3))
            Ts = lambda x: sum(Pi(S(Pi(x, y, lambda t: t == u), H), y, lambda t: t > u) for u in range(3))
            for j in range(4):
                P = lambda x: Pi(x, y, lambda t: t == j)
                if j < 3 and ce(order[j]) not in H:
                    bs[0] += np.linalg.norm(P(v)) ** 2
                for n, e in enumerate((P(Ts(v)), -Ts(P(v)), -T(P(v)), P(T(v)))):
                    o = {}
                    for h2, w in after(e, h, j):
                        exact(w, h2, k + 1, o)
                    for hh, w in o.items():
                        parts[n][hh].append((k, new, w))
                for h2, w in after(S(P(v), H), h, j):
                    look(S(w, Hs(h2)), h2, k + 1)

    v = np.zeros((d0, d1, A), complex)
    v[-1, -1, 0] = 1
    look(v, (), 0)
    ex = {}
    exact(S(v, set()), (), 0, ex)
    tele = max(
        abs(ex.get(h, 0) - fin.get(h, 0) - sum(w for p in parts for _, _, w in p.get(h, []))).max()
        for h in set(ex) | set(fin)
    )
    ip = lambda n, f: max(
        [abs(np.vdot(a[2], b[2])) for L in parts[n].values() for a, b in itertools.combinations(L, 2) if f(a, b)] + [0]
    )
    dist = np.sqrt(sum(np.linalg.norm(ex.get(h, 0) - fin.get(h, 0)) ** 2 for h in set(ex) | set(fin)))
    return (
        tele,
        ip(2, lambda a, b: 1),
        ip(3, lambda a, b: a[1] == b[1]),
        ip(3, lambda a, b: 1),
        ip(1, lambda a, b: 1),
        bs[0],
        max([e[1] for L in parts[3].values() for e in L] + [0]),
        dist,
    )


for N, order, plan in [
    (3, (0, 2, 1), 'qmbbb'),
    (3, (2, 0, 1), 'qbqbb'),
    (3, (0, 1, 2), 'qqmbfb'),
    (4, (0, 2, 1), 'qbmbb'),
    (3, (2, 1, 0), 'bbqbb'),
]:
    R = [go(N, order, plan, s) for s in range(3)]
    print(
        N,
        order,
        plan,
        'telescope %.0e  group TPi %.0e  group PiT %.0e (ungrouped %.0e; T*Pi ungrouped %.0e)  sum b %.3f <= q %d  new<= %d  dist %.3f'
        % (
            tuple(max(r[i] for r in R) for i in range(6))
            + (plan.count('q'), max(r[6] for r in R), max(r[7] for r in R))
        ),
    )
