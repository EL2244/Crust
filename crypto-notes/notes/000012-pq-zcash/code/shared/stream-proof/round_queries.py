# the messages of round_prover.py as stream queries on the rows (index bits t | row_t)
from round_prover import *


def undo(B, P, tb, t):
    lam = P.lam
    cur = t[tb['j'] * lam :]
    y = cur
    fl = []
    for i, mp in enumerate(tb['maps']):
        cur = B.amap(mp, 1, cur, lam)
        if mp[0] == 'q':
            off = len(cur) - mp[1]
            fl += [neg(f) for f in cur[off : off + lam]]
            cur = cur[:off] + cur[off + lam :]
        if i + 1 == tb['upto']:
            y = cur
    return y, fl


def cols_of(B, P, tb, m):
    s, lam, L = P.s, P.lam, P.L
    t = [{i: 1} for i in range(m)]
    row = [{m + i: 1} for i in range(2 * s)]
    j = tb['j']
    tau = L**j
    sel = lambda v: B.mat(B.tree([f if v >> i & 1 else neg(f) for i, f in enumerate(t[: j * lam])]))
    ml = lambda S, fs: [B.mat(B.tree([S, f])) for f in fs]
    if tb['src'][0] == 'M':
        c = sum((ml(sel(d * tau // L), row[:s]) for d in range(L)), []) + ml(sel(tau - 1), row[s:])
    else:
        c = ml(sel(0), row[:s]) + ml(sel(tau - 1), row[s:]) if j else row
    if tb.get('cf'):
        e = ({}, {})
        for k_, f in zip(tens(eqt(tb['cf'])), c):
            eadd(e, k_, ({}, f))
        c = [e[1]]
    return [{ONE: 1}] + c if tb['z'] else c


def qof(P, d, m):
    tb = d['tab']
    lam = P.lam
    scb = d['t'] in ('scb', 'pt')
    if d['t'] == 'pt' and '_C' in tb:
        return Q(tb['_C'], len(tb['_C'].ls) - 1, 0, False, d['th'])
    if scb and '_C' in tb:
        return Q(tb['_C'], len(tb['_C'].ls), d['i'], True, d['th'])
    n0 = m + 2 * P.s
    B = Bld(n0)
    y, fl = undo(B, P, tb, [{i: 1} for i in range(m)])
    cols = cols_of(B, P, tb, m)
    A = B.mat(B.tree(fl + [tf((1 ^ c, c), f) for c, f in zip(tb['folds'], y)]))
    y = y[len(tb['folds']) :]
    if scb:
        tb['_C'] = Circ(n0, B.layers([B.tree([A, f]) for f in cols]) + d['q'].ls[: d.get('dl', 1)])
        return qof(P, d, m)
    k = d['w']
    if k[0] == 'all':
        Ws = B.onehot(y)
    elif k[0] == 'ten':
        Ws = [B.mat(B.tree([tf(a, f) for a, f in zip(k[1], y)]))]
    elif k[0] == 'syn':
        g = k[1]
        l = [B.lc(y[g:], c) for c in range(P.lgD)]
        pws = [B.mat(B.tree([l[c] for c in range(P.lgD) if b >> c & 1])) for b in range(P.Del)]
        Ws = [B.mat(B.tree([o, p])) for o in B.onehot(y[:g]) for p in pws]
    else:
        W, r = k[1], k[2]
        i = len(r)
        E = B.mat(B.tree([tf((1 ^ c, c), f) for c, f in zip(r, y)]))
        Ws = []
        for X in range(P.D + 2):
            pt = [{ONE: c} for c in r] + [{ONE: X}] + y[i + 1 :]
            mpt = B.amap(W.mp, W.dr, pt, lam) if W.mp else pt
            e = ({}, {})
            for c, kind, mapped, dt in W.terms:
                p = mpt if mapped else pt
                eadd(
                    e,
                    c,
                    B.tree(
                        [tf(a, f) for a, f in zip(dt, p)]
                        if kind == 't'
                        else [neg(sc(pw(dt, 1 << u), B.lc(p, u))) for u in range(P.lgD)]
                    ),
                )
            Ws.append(B.mat(B.tree([B.mat(e) or {ONE: 0}, E, tf((1 ^ X, X), y[i])])))
    outs = []
    for Wk in Ws:
        WA = B.mat(B.tree([Wk, A]))
        outs += [B.tree([WA, f]) for f in cols]
    ls = B.layers(outs)
    return Q(Circ(n0, ls), len(ls), 0, False, [(1, 1)] * m)


class Seg:  # the true run of 2^m steps from c, stored as rows that a query reads once
    def __init__(s, P, m, c):
        s.m = m
        s.tr = tr = P.run(c, 1 << m)
        s.V = [v for t in range(1 << m) for v in [t >> i & 1 for i in range(m)] + tr[t] + tr[t + 1]]
        s.rows = H(s.V)

    def ans(s, q):
        assert len(q.th) == s.m and q.b <= s.m and q.C.n[0] << s.m == len(s.V)
        o = H([0] * q.len)
        lib.stream_rows(
            q.C.ptr, q.dl, q.b, int(q.line), H([v for t in q.th for v in t]), s.m, q.C.n[0], s.rows, o, max(q.C.n) + 8
        )
        return o[: q.len]
