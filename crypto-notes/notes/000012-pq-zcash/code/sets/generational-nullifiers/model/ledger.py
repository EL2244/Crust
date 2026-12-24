"""Segment relation, consensus, aggregates. Proofs are idealised: proving runs the checker and returns a token for exactly that statement."""

from prim import *
from types import SimpleNamespace as NS


# switches that remove one binding, to show the attack it stops
class V:
    ctr = id = sched = flJ = floor = pad = srt = bmax = True


def pos(e, b, i):
    return e << 36 | b << 24 | i


def epoch_of(p):
    return p >> 36


with scope('setup'):
    EMPTY_BM = H('bm', Z, Z)


def cmap():
    return SMT('cmn', P.CM, EMPTY_BM)


def Hst(id, nxt, croot, bal, bl, ctr, fl):
    return H('st', id, nxt, croot, bl, u(bal), u(ctr, 4), u(fl, 1))


def newbl(rho, x):
    bk, _ = xrho(rho)
    return blof(bk, x.anchor, x.sighash, x)


def blof(bk, an, sh, x):
    return H('bl', bk, H('ctx', an, sh, x.label, u(x.fee % 2**64), u(x.cls, 4), u(1, 1), u(P.KAPPA, 2)) if V.pad else Z)


def Hid(nxt, beta, fl):
    return H('id', nxt, u(beta), u(fl, 1))


# the signed message
def Hmsg(sh, nf, nxt2, rho2, fl2, fm, bm, ex):
    return H('msg', sh, nf, nxt2, rho2, u(fl2, 1), u(fm), u(bm), u(ex, 4))


def lsalt(salt, p):
    return H('ls', salt, u(p >> 8))


def gkeys(mk, id, ctr):
    o = H('nf', mk, id if V.id else Z, u(ctr if V.ctr else 0), out=64)
    return o[:32], o[32:]


def Pj(j, h):
    return h // P.HJ[j] if j < len(P.HJ) else 0


def endj(j, p):
    return (p + 1) * P.HJ[j] if j < len(P.HJ) else 10**18


def Aj(j, h):
    return max(Pj(j, h) - 1, 0) * P.HJ[j] if j < len(P.HJ) else 0


def lab(lk, j, p):
    return H('lab', lk, u(j), u(p))[: P.LB]


def tkey(l, nf):
    return (l + nf)[:32]


# start/end recomputed: periods are regular here
def grec(j, p, d, root):
    return H('grec', u(j, 1), u(p, 4), u(endj(j, p - 1), 4), u(endj(j, p), 4), u(P.LB, 1), u(d, 1), root)


def sched(h):  # per class (P, A, l, phi*(2^24-1), sur)
    n = len(P.HJ) + 1
    ph = [0] + list(P.PHI or []) + [0] * n
    return [(Pj(j, h), Aj(j, h), P.LB, int(ph[j] * (2**24 - 1)), (P.SUR or [0] * n)[j]) for j in range(n)]


def Hsch(sc):
    return (
        H('sch', u(len(sc), 1), *[u(p, 3) + u(a, 4) + u(l, 1) + u(f, 3) + u(s, 4) for p, a, l, f, s in sc])
        if V.sched
        else Z
    )


def gclass(lk, br, fl, c, sc):
    x = int.from_bytes(H('lot', lk, br or Z)[:3], 'little')
    kap = sum(x < z[3] for z in sc) if br else 0
    return max(fl, min(j for j, z in enumerate(sc) if c >= z[1]), kap), kap


def gburn(fl, c, sc):
    return sc[min(max(fl, min(j for j, z in enumerate(sc) if c >= z[1])), len(sc) - 1)][4]


def gneed(c, h, k, fl=0):
    return [(j, p, j >= fl and p <= Pj(j, h) - 2) for j in range(k) for p in (Pj(j, c), Pj(j, c) + 1)]


def class_rel(x, w, c, lk, br):
    c *= P.EPOCH
    k = x.cls
    sc = w.sched
    need(0 <= k < len(sc) and len(w.slots) == 2 * k, 'class')
    need(c >= sc[k][1], 'age')
    need(k >= w.fl or not V.floor, 'floor')
    # PHI None: class free (stronger attacker)
    with scope('label,lottery'):
        need(x.label == lab(lk, k, sc[k][0]), 'label')
        kk, kap = gclass(lk, br, w.fl, c, sc)
        need(k == kk or P.PHI is None, 'lottery')
    with scope('tables'):
        for n, s in enumerate(w.slots):
            j = n // 2
            dm = P.DJ[j] if P.DJ else P.DMAX
            if n % 2 == 0:
                cur = c
            need((s is not None) == (j >= w.fl and cur < sc[j][1]), 'slot flag')
            if s is None:
                pad(4 + P.RT + dm)
                continue
            jj, p, d, root, ri, rp, g = s
            need(jj == j, 'slot class')
            need(endj(jj, p - 1) <= cur < endj(jj, p), 'slot period')
            need(len(rp) == P.RT and climb('rtn', grec(jj, p, d, root), ri, rp) == w.rt, 'table not registered')
            check_gap(tkey(lab(lk, jj, p), x.nf), d, root, g, dm)
            cur = endj(jj, p)
    return gburn(w.fl, c, sc)


def recpt(croot, bal, fl, p0, ps):
    return croot + u(bal % 2**51 | fl << 51 | sum(p << 54 + 50 * i for i, p in enumerate([p0] + ps)), reclen() - 32)


def recun(pt):
    n = int.from_bytes(pt[32:], 'little')
    return pt[:32], n % 2**51, n >> 51 & 7, [n >> 54 + 50 * i & 2**50 - 1 for i in range(1 + P.KAPPA)]


def recpad(rho, scm):
    return H('rec', rho, scm, out=reclen())


def anc(ct, rt, h, sc=None):
    return H('anc', ct, rt, Hsch(sched(h) if sc is None else sc), u(h))


PUB = 'anchor h cls label nf outs vbal fee scm rec sighash'.split()


def relation(x, w):
    need(plain([*vars(w).values(), *seg_stm(x)]) and 1 <= len(x.outs) <= P.MMAX, 'form')
    with scope('anchor'):
        need(anc(w.ct, w.rt, x.h, w.sched) == x.anchor, 'anchor')
    with scope('state'):
        if w.gen:
            need(Hid(w.nxt, w.beta, w.fl) == w.id, 'id')
            pad(3 + P.CT, 2 + P.CT)
            need(
                w.croot == cmap().root() and w.bal == 0 and w.ctr == 0 and w.p0 == 0 and w.beta <= x.h // P.EPOCH,
                'genesis',
            )
            c = w.beta
            br = None
        else:
            pad(1)
            br = climb('ctn', Hst(w.id, w.nxt, w.croot, w.bal, w.bl, w.ctr, w.fl), w.p0 % 2**24, w.path[:24])
            need(len(w.path) == P.CT and climb('ctn', br, w.p0 >> 24, w.path[24:]) == w.ct, 'state not in CT')
            c = epoch_of(w.p0)
    with scope('keys'):
        need(H('nxt', w.pk, w.mk) == w.nxt, 'nxt')
        nf, lk = gkeys(w.mk, w.id, w.ctr)
        need(nf == x.nf, 'nf')
    with scope('message'):
        mu = Hmsg(x.sighash, x.nf, w.nxt2, w.rho2, w.fl2, w.feemax, w.bmax, w.expiry)
    with scope('signature'):
        verify(w.pk, mu, w.sig)
    need(len(w.claims) == P.KAPPA and len(x.outs) == len(w.outs), 'shape')
    with scope('successor'):
        bk, salt = xrho(w.rho2)
        bl = blof(bk, x.anchor, x.sighash, x)
    with scope('claims'):
        cr = w.croot
        tot = 0
        ps = []
        for cl in w.claims:
            if cl is None:
                pad(3 + P.CT + 3 + 2 * P.CM)
                ps.append(0)
                continue
            r, rcm, v, p, path, bm, osalt, cp = cl
            need(len(path) == P.CT and len(cp) == P.CM and 0 <= v <= MAX, 'claim shape')
            b1 = climb('ctn', H('note', H('own', H('addr', w.id, r), rcm), u(v)), p % 2**24, path[:24])
            need(climb('ctn', b1, p >> 24, path[24:]) == w.ct, 'note not in CT')
            if w.gen and not ps:
                br = b1
            need(not ps or ps[-1] > p or not V.srt, 'claims sorted')
            need(climb('cmn', H('bm', u(bm, 32), osalt), p >> 8, cp) == cr, 'claim map path')
            need(not bm >> (p & 255) & 1, 'already claimed')
            cr = climb('cmn', H('bm', u(bm | 1 << (p & 255), 32), lsalt(salt, p)), p >> 8, cp)
            tot += v
            ps.append(p)
    burn = class_rel(x, w, c, lk, br)
    with scope('outputs'):
        for cm, (k, v) in zip(x.outs, w.outs):
            need(0 <= v <= MAX, 'range')
            need(H('note', k, u(v)) == cm, 'out')
            tot -= v
    bal = w.bal + tot - x.vbal - x.fee - burn
    need(0 <= bal <= MAX and abs(x.vbal) <= MAX, 'balance')
    need(0 <= x.fee <= w.feemax <= MAX, 'fee above max')
    need(x.h <= w.expiry, 'expiry')
    need(burn <= w.bmax or not V.bmax, 'burn above max')
    with scope('successor'):
        need(w.fl2 < len(w.sched) or not V.flJ, 'fl above J')
        need(Hst(w.id, w.nxt2, cr, bal, bl, w.ctr + 1, w.fl2) == x.scm, 'successor')
    with scope('restore'):
        need(xor(recpt(cr, bal, w.fl2, w.p0, ps), recpad(w.rho2, x.scm)) == x.rec, 'rec')
    with scope('generator branch'):
        pad(1, 2)
    return NS(
        burn=burn,
        sched=w.sched,
        id=w.id,
        inst=('g', w.id) if w.gen else w.p0,
        bal=bal,
        ps=[p for p in ps if p],
        outs=[v for _, v in w.outs],
    )


class Tok:
    def __init__(s, kind, stm, ext=None):
        s.kind, s.stm, s.ext = kind, stm, ext


def seg_stm(x):
    return tuple(tuple(v) if isinstance(v, list) else v for v in (getattr(x, k) for k in PUB))


def prove_seg(x, w):
    return Tok('seg', seg_stm(x), relation(x, w))


def eff(s):
    return s.nf, u(len(s.outs)), *s.outs, s64(s.vbal), s.memo


def sighash(segs):
    return H('sighash', *[H('eff', *eff(s)) for s in segs])


def check_own(s, anchor, sh):
    x = NS(**vars(s))
    x.anchor, x.sighash = anchor, sh
    need(s.pi.kind == 'seg' and s.pi.stm == seg_stm(x), 'proof')


def Xstm(s, anchor, sh):
    return H(
        'stm',
        anchor,
        s.label.ljust(32, b'\0'),
        s.nf,
        H('outs', *s.outs),
        s.scm,
        sh,
        s.rec,
        u(s.h, 4),
        u(s.cls, 4),
        s64(s.vbal),
        u(s.fee),
    )


def strip(s):
    t = NS(**vars(s))
    t.pi = None
    t.ghost = s.pi.ext
    return t


def troot(t):
    return t if isinstance(t, bytes) else H('agg', troot(t[0]), troot(t[1]))


def mk(l):
    return l[0] if len(l) == 1 else (mk(l[: len(l) // 2]), mk(l[len(l) // 2 :]))


def agg1(txs, anchors):
    xs = []
    for tx in txs:
        sh = sighash(tx)
        for s in tx:
            check_own(s, anchors[s.h], sh)
            xs.append(Xstm(strip(s), anchors[s.h], sh))
    t = mk(xs)
    return NS(tree=t, pi=Tok('A', (1, troot(t))))


def aggl(l, ch):
    need(l <= P.LMAX, 'level')
    for c in ch:
        need(c.pi.kind == 'A' and c.pi.stm[0] < l and c.pi.stm[1] == troot(c.tree), 'child')
    t = mk([c.tree for c in ch])
    return NS(tree=t, pi=Tok('A', (l, troot(t))))


def prune(t, keep):
    """keep: X -> index of stripped segment in the block; ints are references, bytes are given hashes"""
    if isinstance(t, bytes):
        return keep.get(t, t)
    a, b = prune(t[0], keep), prune(t[1], keep)
    return H('agg', a, b) if isinstance(a, bytes) and isinstance(b, bytes) else (a, b)


class Ledger:
    def __init__(s):
        # tables = archive, not validator state
        s.ct = SMT('ctn', P.CT)
        s.rt = SMT('rtn', P.RT)
        s.meta = []
        s.key = []
        s.tables = []
        s.ret = {}
        s.tab = {}
        s.h = 0
        s.pool = 0
        s.anchors = {0: anc(s.ct.root(), s.rt.root(), 0)}
        s.log = []
        s.where = {}
        # ghost state from extracted witnesses
        s.burned = 0
        s.at = {}
        s.spent = set()
        s.live = {}
        s.notes = {}
        s.txids = set()
        s.dup_txid = 0

    def e(s):
        return s.h // P.EPOCH

    def register(s, j, p, tb):
        s.tab[j, p] = len(s.meta)
        s.key.append(p << 4 | sum(m[1] == p for m in s.meta))  # next free slot
        s.rt.set(s.key[-1], grec(j, p, tb.d, tb.root))
        s.meta.append((j, p, tb.d, tb.root))
        s.tables.append(tb)

    def check_block(s, txs, aggs=()):
        h = s.h + 1
        new = []
        seen = set()
        X = []
        pool = s.pool
        need(all(txs) and sum(1 + len(g.outs) for tx in txs for g in tx) <= 1 << 24, 'block shape')
        for tx in txs:
            sh = sighash(tx)
            for g in tx:
                need(plain([getattr(g, k) for k in PUB if k not in ('anchor', 'sighash')]), 'form')
                need(g.h in s.anchors, 'unknown anchor')
                need(g.cls <= len(P.HJ), 'k above J')
                need(len(g.label) == P.LB, 'label length')
                if g.pi:
                    check_own(g, s.anchors[g.h], sh)
                    need(V.sched or g.pi.ext.sched == sched(g.h), 'schedule as native input')
                else:
                    X.append(Xstm(g, s.anchors[g.h], sh))
                pool -= g.vbal + g.fee
                need(pool >= 0, 'pool counter')
                need(h - P.G <= g.h, 'anchor age')
                need(all(v.get(g.nf, (0, -1))[1] < Aj(g.cls, g.h) for v in s.ret.values()), 'retained nf')
                need(g.nf not in seen, 'nf twice in block')
                seen.add(g.nf)
                new.append(g)
        cov = set()

        def ev(t):
            if isinstance(t, int):
                need(0 <= t < len(X), 'aggregate index')
                cov.add(t)
                return X[t]
            return t if isinstance(t, bytes) else H('agg', ev(t[0]), ev(t[1]))

        for pr, pi in aggs:
            need(pi.kind == 'A' and pi.stm[1] == ev(pr), 'aggregate')
        need(len(cov) == len(X), 'segment not covered')
        return new, pool

    def block(s, txs=(), aggs=()):
        # height 0 is empty: position 0 is never used
        new, s.pool = s.check_block(txs, aggs)
        s.h += 1
        e, b = divmod(s.h, P.EPOCH)
        i = 0
        for g in new:
            s.ret.setdefault((g.cls, Pj(g.cls, g.h)), {})[g.nf] = (g.label, g.h)
        for tx in txs:
            t = sighash(tx)
            s.dup_txid += t in s.txids
            s.txids.add(t)
            for g in tx:
                x = g.pi.ext if g.pi else g.ghost
                ps = []
                for c in [g.scm, *g.outs]:
                    p = pos(e, b, i)
                    i += 1
                    s.ct.set(p, c)
                    s.where.setdefault(c, []).append(p)
                    ps.append(p)
                s.log.append((g, ps))
                s.at[ps[0]] = (g, t)
                assert x.inst not in s.spent, 'DOUBLE SPEND'
                s.spent.add(x.inst)
                assert (s.live.pop(x.id, (None,))[0] == x.inst) or (x.inst == ('g', x.id)), 'FORK'
                s.live[x.id] = (ps[0], x.bal)
                s.burned += x.burn
                for p in x.ps:
                    del s.notes[p]  # KeyError = double claim
                s.notes.update(zip(ps[1:], x.outs))
        for j, Hj in enumerate(P.HJ):
            q, o = divmod(s.h - P.G - P.DELTA, Hj)
            if o == 0 and q > 0:
                s.register(j, q - 1, Table([tkey(l, n) for n, (l, _) in s.ret.get((j, q - 1), {}).items()]))
        for k in [k for k in s.ret if s.h + 1 >= endj(k[0], k[1] + 1) + P.G]:
            del s.ret[k]
        s.anchors[s.h] = anc(s.ct.root(), s.rt.root(), s.h)
        assert s.pool == sum(b for _, b in s.live.values()) + sum(s.notes.values()) + s.burned, 'BALANCE'

    def slot(s, i, t):
        return (*s.meta[i], s.key[i], s.rt.path(s.key[i]), s.tables[i].gap(t))

    def pack(s, txs, ag):
        st = [[strip(g) for g in tx] for tx in txs]
        keep = {}
        for tx in st:
            for g in tx:
                keep[Xstm(g, s.anchors[g.h], sighash(tx))] = len(keep)
        return st, [(prune(a.tree, keep), a.pi) for a in ag]
