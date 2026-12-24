# End-to-end toy of the first-challenge (E) and last-challenge (L) extractors on the IOP of toy_iop.py. The adversary
# holds planted collisions (several roots a first digest, several columns a position, free later digests limited to J
# preimages), interleaves proofs, and decides by a hidden random function of the history. Draws are true replays on a
# coin tape. Bad sets are computed from the columns seen in at least 400 replays.
import random, hashlib, sys
from functools import lru_cache
from toy_iop import *

AST = 4
E3 = cov(AST - 1)
GB = (1, 0, 1)
DEL = 2
GAM = (AST - DEL) // 2
OM = 1 + AST / (GAM + 1)


class Tape:
    def __init__(s, pre, R):
        s.t = list(pre)
        s.i = 0
        s.R = R

    def __call__(s, n):
        if s.i == len(s.t):
            s.t.append(s.R.randrange(n))
        s.i += 1
        return s.t[s.i - 1]


def F(seed, *a):
    return int.from_bytes(hashlib.blake2b(repr((seed, a)).encode(), digest_size=8).digest(), 'big')


def adv(par, c):
    "returns {node:(round,value,clear prefix,cols,rho3,nodes)} for output proofs, and fork nodes by round"
    seed, n, nr, J, dev, use, honest, tries = par
    st = [dict(i=i, nodes=[]) for i in range(n)]
    forks = []

    def ask(r, size):
        for _ in range(tries):
            if GB[r] == 0 or c(2 ** GB[r]) == 0:
                s = tuple(c.t[: c.i])
                forks.append((r, s))
                return s, c(size)
        return None, None

    for r in range(3):
        for z in st:
            if len(z['nodes']) < r:
                continue
            reps = 1 + F(seed, 'rep', z['i'], r) % 2
            c0 = []
            for _ in range(reps):
                s, rho = ask(r, (p, p, len(RH))[r])
                if s is not None:
                    c0.append((s, rho))
            if c0:
                z['nodes'].append(c0[F(seed, 'pick', c.t[: c.i]) % len(c0)])
    c(4)
    out = {}
    for z in st:
        if len(z['nodes']) < 3 or F(seed, 'use', z['i'], c.t[: c.i]) % 100 >= use:
            continue
        (s1, g), (s2, r2), (s3, r3) = z['nodes']
        pos = RH[r3]
        opts = []
        w = (1 + F(seed, 'w', s1) % 6, F(seed, 'w2', s1) % p)
        X = (w[0] ** 2 % p, w[0] * w[1] % p) if honest else (3, F(seed, 'x', s1) % p)
        for rt in range(nr):
            pc = [
                (
                    (w[0] if honest and j == 0 else F(seed, 'a', s1, rt, j) % p, F(seed, 'b', s1, rt, j) % p),
                    (w[1] if honest and j == 0 else F(seed, 'c', s1, rt, j) % p, F(seed, 'd', s1, rt, j) % p),
                )
                for j in range(2)
            ]
            col = lambda q, v: (lambda P: (TL[P[0]][q], TL[P[1]][q]))(pc[v ^ (F(seed, 'pc', s1, rt, q) % 4 == 0)])
            for j2 in range(J):
                P = pc[F(seed, 'm2', s2, rt, j2) % 2 if j2 or not honest else 0]
                m2 = tuple((P[0][i] + g * P[1][i]) % p for i in (0, 1))
                for j3 in range(J):
                    a, b = P
                    m3 = [
                        (a[0] * a[0] + r2 * a[0] * b[0]) % p,
                        (2 * a[0] * a[1] + r2 * (a[0] * b[1] + a[1] * b[0])) % p,
                        (a[1] * a[1] + r2 * a[1] * b[1]) % p,
                    ]
                    t = (X[0] + r2 * X[1] - m3[0]) % p
                    if t:
                        q1, q2 = RH[F(seed, 'm3', s3, rt, j2, j3) % len(RH)]
                        u, v = Z[q1], Z[q2]
                        k_ = t * pow(u * v, -1, p)
                        m3 = [(m3[0] + t) % p, (m3[1] - k_ * (u + v)) % p, (m3[2] + k_) % p]
                    cp = (X, g, m2, r2, tuple(m3))
                    for vs in product((0, 1), repeat=2):
                        if any(v and F(seed, 'eq', s1, rt, q) % 100 >= dev for v, q in zip(vs, pos)):
                            continue
                        cols = {q: col(q, v) for q, v in zip(pos, vs)}
                        if test(cp) and all(ok(cp, q, cols[q]) for q in pos):
                            opts.append((rt, j2, j3, cp, cols))
        if opts:
            rt, j2, j3, cp, cols = opts[F(seed, 'o', c.t[: c.i], z['i']) % len(opts)]
            for r, s, v in ((0, s1, (rt,)), (1, s2, (rt, cp[2], j2)), (2, s3, (rt, cp[2], j2, cp[4], j3))):
                out[s] = (r, v, cp, cols, pos, (s1, s2, s3))
    return out, forks


b1 = lru_cache(None)(lambda f: B1(list(f), AST))


def trial(par, K, R):
    out, forks = adv(par, Tape([], R))
    tp = {}
    stat = dict(N=[0] * 3, rd=[0] * 3, F=[0] * 3, rE=0, rL=0, rB=0)
    for r, s in forks:
        stat['N'][r] += 1

    def dr(s, j):
        t = tp.setdefault(s, [])
        while len(t) <= j:
            t.append(adv(par, Tape(s, R))[0].get(s))
        return t[j]

    def filt(s, u):
        seen = set()
        j = 0
        while len(seen) < K:
            d = dr(s, j)
            j += 1
            if d and d[1] == u:
                return True, j
            if d:
                seen.add(d[1])
        return False, j

    def cover(s, u, pos):
        okf, j = filt(s, u)
        if not okf:
            return None, j
        tb = {}
        j = 0
        while not all(q in tb for q in pos):
            d = dr(s, j)
            j += 1
            if d and d[1] == u:
                for q, v in d[3].items():
                    tb.setdefault(q, v)
        return tb, j

    fail = failL = coll = collB = unexpl = 0
    for s, o in out.items():
        a, j = filt(s, o[1])
        stat['rd'][o[0]] += j
        stat['F'][o[0]] |= not a
    for s, (r, u, cp, cols, pos, nd) in out.items():
        if r == 0:
            tb, j = cover(s, u, pos)
            stat['rE'] += j
            if tb is None:
                fail = 1
            elif any(tb[q] != cols[q] for q in pos):
                coll = 1
            elif not wit(cp[0], dec(cp, tb)):
                fail = 1
                full = {}
                ch = [set()]
                for j in range(max(j, 400)):
                    d = dr(s, j)
                    if d and d[1] == u:
                        for q, v in d[3].items():
                            full.setdefault(q, v)
                        ch.append(set(full))
                f = [full.get(q, (0, 0)) for q in range(l)]
                A0 = [A for A in ch if len(acc(cp, f, A)) / len(RH) <= E3][-1]
                unexpl += not (
                    cp[1] in b1(tuple(f)) or cp[3] in B2(cp[0], f, cp[1], cp[2], AST) or pos in acc(cp, f, A0)
                )
        if r == 2:
            a, j = filt(s, u)
            held = {}
            gr = []
            if a:
                j = 0
                while len(held) < AST and not all(q in held for q in pos):
                    d = dr(s, j)
                    j += 1
                    if d and d[1] == u and not all(q in held for q in d[4]):
                        q = [q for q in d[4] if q not in held][0]
                        held[q] = d[3][q]
                        gr.append(d)
            stat['rL'] += j
            failL |= not (a and wit(cp[0], decp(cp, held)))
            m = R.randrange(AST)
            H1 = out[s] if R.random() < 1 / OM else (gr[m] if m < len(gr) else None)
            if H1:
                tb, j = cover(nd[0], u[:1], H1[4])
                stat['rB'] += j
                collB |= tb is not None and any(tb[q] != H1[3][q] for q in H1[4])
    stat.update(
        fail=int(fail and not coll), failL=int(failL), collB=int(collB), coll=coll, un=unexpl, any=int(bool(out))
    )
    return stat


if __name__ == '__main__':
    from multiprocessing import get_context

    Pool = get_context('fork').Pool

    def job(a):
        par, K, n = a
        R = random.Random(par[0] * 7 + K)
        S = [trial(par, K, R) for _ in range(n)]
        m = lambda f: sum(f(s) for s in S) / n
        N = [m(lambda s: s['N'][i]) for i in range(3)]
        dl = sum(m(lambda s: s['F'][i]) for i in range(3))
        return (
            par,
            K,
            'out',
            round(m(lambda s: s['any']), 2),
            'failE',
            round(m(lambda s: s['fail']), 3),
            'delta',
            round(dl, 3),
            'unexplained',
            sum(s['un'] for s in S),
            'coll',
            round(m(lambda s: s['coll']), 3),
            'failL',
            round(m(lambda s: s['failL']), 3),
            'om*d0',
            round(OM * m(lambda s: s['collB']), 3),
            'reads/bound: filt',
            [round(m(lambda s: s['rd'][i]) / (K * N[i]), 2) for i in range(3)],
            'E',
            round(m(lambda s: s['rE']) / (K * l * N[0]), 2),
            'L',
            round(m(lambda s: s['rL']) / (K * AST * N[2]), 2),
            'B0',
            round(m(lambda s: s['rB']) / (K * l * N[0]), 2),
            'N',
            [round(x, 2) for x in N],
        )

    js = [
        ((sd, n, nr, J, dev, use, h, 2), K, 1500)
        for sd, (n, nr, J, dev, use, h) in enumerate(
            [
                (1, 1, 1, 0, 100, 1),
                (3, 1, 1, 0, 40, 1),
                (2, 1, 1, 50, 100, 1),
                (2, 2, 1, 30, 60, 1),
                (2, 2, 2, 30, 60, 1),
                (1, 1, 1, 0, 100, 0),
                (3, 1, 2, 0, 100, 0),
                (2, 2, 2, 40, 70, 0),
                (3, 1, 1, 100, 20, 1),
            ]
        )
        for K in (1, 3)
    ]
    print('eps3', E3, 'eps2', 1 / p, 'omega', OM)
    with Pool(2) as P:
        for r in P.imap(job, js):
            print(*r, flush=True)
