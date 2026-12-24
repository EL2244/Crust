# stacks of frames, jobs, lagging cover, V0, Next, waiver rule
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from circuits import *


class Sys:
    def __init__(s, P):
        s.P0, s.L, s.lam = P, P.L, P.lam
        s.Ps = {}
        s.Rs = {}
        s.vc = {}

    def P(s, J):
        if J not in s.Ps:
            s.Ps[J] = s.P0.at(max(J, 1))
        return s.Ps[J]

    def R(s, J, j):  # toy padding: measured Batch messages + measured depth * (m+1)
        if J not in s.Rs:
            P = s.P(J)
            n = {}
            dl = 0
            for i in range(1, J + 1):
                m = i * s.lam
                log = []
                prove_native(P, i, [], [1] * P.s, Q(Circ(m + 2 * P.s, []), 0, 0, False, [(2, 5)] * m), log)
                n[i] = len(log)
                dl = max([dl] + [u.dl for u in log])
            s.Rs[J] = {i: n[i] + dl * (i * s.lam + 1) for i in n}
        return s.Rs[J][j]

    def W(s, J, j=None):
        j = J if j is None else j
        return 1 if j == 0 else (s.R(J, j) + 1) * s.L * s.W(J, j - 1)

    def ver(s, inp, rec, memo):
        J, j, p, c, q = inp
        k = (J, j, p, c, q.key if q else None, rec)
        if max(c + rec[0]) > 1 or (q and q.dl > s.P(J).delstar()):
            return False  # c, c' Boolean; del <= del*
        if memo and k in s.vc:
            return s.vc[k]
        if j == 0:
            c2, y = answer(s.P(J), j * s.lam, p, c, q)
            r = rec == (tuple(c2), tuple(y), ())
        else:
            r = verify(s.P(J), j, p, c, q, rec, s.R(J, j))
        if memo and j:
            s.vc[k] = r
        return r

    def honest(s, inp, **kw):  # the honest record by direct passes, padded
        J, j, p, c, q = inp
        if j == 0:
            c2, y = answer(s.P(J), j * s.lam, p, c, q)
            return (tuple(c2), tuple(y), ())
        ok, r = prove_native(s.P(J), j, list(p), c, q, **kw)
        assert ok
        return r[:2] + (r[2] + ((),) * (s.R(J, j) - len(r[2])),)


class Frame:  # what Prove and V_job derive from an input and the records so far
    def __init__(f, S, inp):
        f.S, f.inp = S, inp
        f.u = 0
        f.q = inp[4]
        f.ys = []
        f.cc = inp[3]
        f.ms = []
        f.g = None
        f.n = 0
        f.sp()

    def sp(f):
        f.ch = split(f.S.P(f.inp[0]), f.q, f.inp[1] * f.S.lam)

    def child(f):
        J, j, p, c, q = f.inp
        d = len(f.ys)
        return (J, j - 1, tuple(d >> i & 1 for i in range(f.S.lam)) + p, f.cc, f.ch)

    def feed(f, rec):
        S = f.S
        J, j, p, c, q = f.inp
        P = S.P(J)
        f.n += 1
        f.ys.append(rec[1])
        f.cc = rec[0]
        if len(f.ys) < S.L:
            return
        a = assemble(P, f.q, j * S.lam, f.ys)
        d = None
        try:
            if f.u == 0:
                f.c2, f.y = f.cc, tuple(a)
                f.g = Pf(Ctx(P, Xenc(P, j, p, c, q, f.c2, a), strict=False), j, p, c, q, f.c2, a)
                d = next(f.g)
            else:
                f.ms.append(tuple(a))
                if f.g:
                    d = f.g.send(a)
        except StopIteration:
            f.g = None
        f.q = query_of(P, d, j * S.lam, len(p)) if d else None
        f.u += 1
        f.ys = []
        f.cc = c
        f.sp()

    def full(f):
        return f.u > f.S.R(f.inp[0], f.inp[1])

    def out(f):
        assert f.g is None
        return (f.c2, f.y, tuple(f.ms))


LIVE = {}


def walk(S, inp, recs, memo):  # verify the records of one frame; returns the derived frame or None
    k = (inp[:4], inp[4].key if inp[4] else None)
    e = LIVE.get((id(S), inp[0], inp[1])) if memo else None
    if (
        e
        and e[0] == k
        and len(e[2]) <= len(recs)
        and (not e[2] or (e[2][-1] is recs[len(e[2]) - 1] and (memo == 2 or all(a is b for a, b in zip(e[2], recs)))))
    ):
        f, seen = e[1], e[2]
    else:
        f, seen = Frame(S, inp), []
    if memo:
        LIVE[(id(S), inp[0], inp[1])] = (k, f, seen)
    for r in recs[len(seen) :]:
        if not S.ver(f.child(), r, memo):
            return None
        f.feed(r)
        seen.append(r)
    return f


def digits(S, J, N):
    return [N // S.W(J, j - 1) % ((S.R(J, j) + 1) * S.L) for j in range(J, 0, -1)]


def Vjob(S, J, c, N, st, memo):
    inp = (J, J, (), c, None)
    if N == S.W(J):
        return st[0] == 'rec' and S.ver(inp, st[1], memo)
    if st[0] != 'fr' or [len(x) for x in st[1]] != digits(S, J, N):
        return False
    for recs in st[1]:
        f = walk(S, inp, recs, memo)
        if not f:
            return False
        inp = f.child()
    return True


# one level-0 call, then pops; reads the state only (assumed accepted)
def jobstep(S, J, c, st, memo=2, sub=None):
    inp = (J, J, (), c, None)
    fs = []
    for recs in st[1]:
        f = walk(S, inp, recs, memo)
        fs.append(f)
        inp = f.child()
    rec = S.honest(inp)
    fr = list(st[1])
    for i in range(len(fr) - 1, -1, -1):
        if sub:
            rec = sub(fs[i].child(), rec)
        if len(fr[i]) + 1 < (S.R(J, J - i) + 1) * S.L:
            fr[i] = fr[i] + (rec,)
            return ('fr', tuple(fr))
        fs[i].feed(rec)
        assert fs[i].full()
        rec = fs[i].out()
        LIVE.pop((id(S), J, J - i), None)
        fr[i] = ()
    return ('rec', rec)


def c0(S, z):
    c = [0] * S.P0.s
    [c.__setitem__(o, v) for o, v in zip(S.P0.outs, z)]
    return tuple(c)


def out(S, c):
    return tuple(c[o] for o in S.P0.outs)


def Nj(S, j, x):
    return x * S.W(j) // S.L**j


def ops(S, t):
    L = S.L
    o = [('app', 0, 1)]
    j = 1
    while L**j <= t:
        o.append(('job', j, Nj(S, j, t % L**j + 1) - Nj(S, j, t % L**j)))
        j += 1
    return o + [('move', 0, 1)]


def shape(S, t, i):  # boundaries b_j, calls N_j, next op, after i operations of step t
    L = S.L
    b = {0: t}
    N = {}
    j = 1
    while L**j <= t:
        b[j] = (t // L**j - 1) * L**j
        N[j] = Nj(S, j, t % L**j)
        j += 1
    for k, j, n in ops(S, t):
        if i < n:
            if k == 'job':
                N[j] += i
            return b, N, (k, j)
        i -= n
        if k == 'app':
            b[0] += 1
        elif k == 'job':
            N[j] += n
    return None


def chain(S, z0, sig, b, memo, check=True):
    c = c0(S, z0)
    at = {}
    for j in range(max(b), -1, -1):
        for r in sig[2][j]:
            if check and not S.ver((j, j, (), c, None), r, memo):
                return None
            c = r[0]
        at[j] = c
    return at


def V0(S, z0, sig, memo=2):  # sig = (t,i,cover,jobs)
    t, i, cov, jobs = sig
    sh = shape(S, t, i)
    if not sh:
        return False
    b, N, _ = sh
    if set(cov) != set(b) or set(jobs) != set(N) or any(len(cov[j]) * S.L**j != b[j] - b.get(j + 1, 0) for j in b):
        return False
    at = chain(S, z0, sig, b, memo)
    return bool(at) and all(Vjob(S, j, at[j], N[j], jobs[j], memo) for j in N)


def Next(S, z0, sig, memo=2, sub=None):
    t, i, cov, jobs = sig
    b, N, (k, j) = shape(S, t, i)
    at = chain(S, z0, sig, b, 0, False)
    cov = dict(cov)
    jobs = dict(jobs)
    if k == 'app':
        cov[0] += (S.honest((0, 0, (), at[0], None)),)
    elif k == 'job':
        jobs[j] = jobstep(S, j, at[j], jobs[j], memo, sub)
    else:
        j = 1
        while (t + 1) % S.L**j == 0:
            if j in jobs:
                cov[j] += (jobs[j][1],)
                cov[j - 1] = cov[j - 1][S.L :]
            else:
                cov[j] = ()
            jobs[j] = ('fr', ((),) * j)
            j += 1
    return (t, i + 1, cov, jobs) if shape(S, t, i + 1) else (t + 1, 0, cov, jobs)


EMPTY = (0, 0, {0: ()}, {})


def V(S, z0, z, t, Pi, memo=1):
    if Pi[0] == 'waiver':
        g = Pi[1]
        return g[0] < t and V0(S, z0, g, memo) and not V0(S, z0, Next(S, z0, g, memo), memo)
    return Pi[:2] == (t, 0) and V0(S, z0, Pi, memo) and tuple(z) == out(S, Pi[2][0][-1][0] if t else c0(S, z0))


def U(S, z0, z, t, Pi, sub=None, see=None):
    if Pi[0] == 'waiver':
        return Pi
    while Pi[0] == t:
        n = Next(S, z0, Pi, 2, sub)
        if not V0(S, z0, n):
            return ('waiver', Pi)
        Pi = n
        if see:
            see(Pi)
    return Pi
