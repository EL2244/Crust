"""Wallet: drafting, signing, witnesses, replay and head restore."""

from ledger import *


class Wallet:
    def __init__(s, L, vk, dev, beta, mkf=None, cyc=None, fl=0):
        s.L, s.vk, s.dev, s.beta = L, vk, dev, beta
        s.cyc = cyc or (lambda j: j)
        s.mk = mkf or (lambda j: PRF(vk, 'mk', s.cyc(j)))
        s.fl = s.fl0 = fl
        s.bl = Z
        s.id = Hid(s.nxt(0), beta, fl)
        s.j = 0
        s.bal = 0
        s.p0 = 0
        s.cm = cmap()
        s.leaf = {}
        s.croot = s.cm.root()
        s.inbox = []
        s.na = 0
        s.scan = 0
        s.full = True

    def rho(s, j):
        return PRF(s.vk, 'rho', s.cyc(j))

    def nxt(s, j):
        return H('nxt', s.dev.pk, s.mk(j))

    def nf(s, j):
        return gkeys(s.mk(j), s.id, j)[0]

    def addr(s):
        s.na += 1
        r = PRF(s.vk, 'addr', s.na)
        return H('addr', s.id, r), r

    def birth(s):
        return epoch_of(s.p0) if s.j else s.beta

    def claimed(s, p):
        return s.leaf.get(p >> 8, (0,))[0] >> (p & 255) & 1

    def claimable(s):
        o = []
        for r, rcm, v, cm in s.inbox:
            o += [(r, rcm, v, p) for p in s.L.where.get(cm, []) if not s.claimed(p)]
        return list(dict.fromkeys(o))

    def setbit(s, cm, leaf, p, salt):
        bm = leaf.get(p >> 8, (0, Z))[0] | 1 << (p & 255)
        salt = lsalt(salt, p)
        leaf[p >> 8] = (bm, salt)
        cm.set(p >> 8, H('bm', u(bm, 32), salt))

    def apply(s, g, ps):
        "decrypt rec of own mined segment j; returns False if it is not ours"
        r2 = s.rho(s.j + 1)
        pt = xor(g.rec, recpad(r2, g.scm))
        _, bal, fl, f = recun(pt)
        sh = s.L.at[ps[0]][1]
        bl = blof(xrho(r2)[0], s.L.anchors[g.h], sh, g)
        if Hst(s.id, s.nxt(s.j + 1), pt[:32], bal, bl, s.j + 1, fl) != g.scm:
            return False
        if s.full:
            for p in f[1:]:
                if p:
                    s.setbit(s.cm, s.leaf, p, xrho(r2)[1])
            assert s.cm.root() == pt[:32]
        s.croot, s.bal, s.p0, s.j = pt[:32], bal, ps[0], s.j + 1
        s.fl, s.bl = fl, bl
        return True

    def sync(s):  # also the replay restore
        d = s.nf(s.j)
        for g, ps in s.L.log[s.scan :]:
            if g.nf == d and s.apply(g, ps):
                d = s.nf(s.j)
        s.scan = len(s.L.log)

    def restore_head(s):  # O(log j) lookups nf -> segment; no claim map, balance spendable
        db = {g.nf: (g, ps) for g, ps in s.L.log}
        n = 1
        q = 1
        if s.nf(0) not in db:
            return q
        while s.nf(n) in db:
            n *= 2
            q += 1
        lo, hi = n // 2, n
        while hi - lo > 1:
            m = (lo + hi) // 2
            q += 1
            if s.nf(m) in db:
                lo = m
            else:
                hi = m
        s.full = False
        s.j = lo
        need(s.apply(*db[s.nf(lo)]), 'restore fails')
        s.scan = len(s.L.log)
        return q + 1

    def draft(s, outs, vbal=0, feemax=10, expiry=10**6, fl=None, j=None, bmax=99):
        "effecting part and caps: what the device recomputes and signs. outs=[(addr,rcm,v)]"
        j = s.j if j is None else j
        ks = [(H('own', a, r), v) for a, r, v in outs]
        return NS(
            _j=j,
            _bm=bmax,
            nf=s.nf(j),
            outs=[H('note', k, u(v)) for k, v in ks],
            vbal=vbal,
            memo=Z,
            _ks=ks,
            _fm=feemax,
            _ex=expiry,
            _fl=s.fl if fl is None else fl,
            _sig=None,
            pi=None,
        )

    def msg(s, g, sh):
        return Hmsg(sh, g.nf, s.nxt(g._j + 1), s.rho(g._j + 1), g._fl, g._fm, g._bm, g._ex)

    def sign(s, g, sh):
        g._sig = s.dev.sign(s.msg(g, sh))

    def witness(s, g, sh, fee, claims=(), cls=None, sc=None, srt=-1):
        L = s.L
        c = s.birth()
        mk = s.mk(s.j)
        sc = sc or sched(L.h)
        fl2 = g._fl
        claims = sorted(claims, key=lambda y: srt * y[3])
        kk, kap = gclass(
            gkeys(mk, s.id, s.j)[1],
            L.ct.get(24, s.p0 >> 24) if s.j else L.ct.get(24, claims[0][3] >> 24) if claims else None,
            s.fl,
            c * P.EPOCH,
            sc,
        )
        if cls is None:
            cls = kk
        need(cls < len(sc), 'no such class')
        burn = gburn(s.fl, c * P.EPOCH, sc)
        nf, lk = gkeys(mk, s.id, s.j)
        gs = [
            L.slot(L.tab[j, p], tkey(lab(lk, j, p), nf)) if on else None
            for j, p, on in gneed(c * P.EPOCH, L.h, cls, s.fl)
        ]
        r2 = s.rho(s.j + 1)
        cm, lf = s.cm.copy(), dict(s.leaf)
        cl = []
        for r, rcm, v, p in claims:
            cl.append((r, rcm, v, p, L.ct.path(p), *lf.get(p >> 8, (0, Z)), cm.path(p >> 8)))
            s.setbit(cm, lf, p, xrho(r2)[1])
        cr = cm.root() if claims else s.croot
        bal = s.bal + sum(x[2] for x in claims) - sum(v for _, v in g._ks) - g.vbal - fee - burn
        w = NS(
            ct=L.ct.root(),
            rt=L.rt.root(),
            gen=s.j == 0,
            id=s.id,
            nxt=s.nxt(s.j),
            beta=s.beta,
            croot=s.croot,
            bal=s.bal,
            bl=s.bl,
            fl=s.fl,
            fl2=fl2,
            bmax=g._bm,
            sched=sc,
            expiry=g._ex,
            pk=s.dev.pk,
            sig=g._sig,
            ctr=s.j,
            p0=s.p0,
            path=L.ct.path(s.p0),
            mk=mk,
            slots=gs,
            claims=cl + [None] * (P.KAPPA - len(cl)),
            outs=g._ks,
            feemax=g._fm,
            nxt2=s.nxt(s.j + 1),
            rho2=r2,
        )
        x = NS(**vars(g))
        x.h, x.cls, x.label, x.fee = L.h, cls, lab(lk, cls, sc[cls][0]), fee
        x.anchor, x.sighash = L.anchors[L.h], sh
        x.scm = Hst(s.id, w.nxt2, cr, bal % 2**56, newbl(r2, x), s.j + 1, fl2)
        x.rec = xor(recpt(cr, bal, fl2, s.p0, [y[3] for y in claims] + [0] * (P.KAPPA - len(cl))), recpad(r2, x.scm))
        return x, w

    def prove(s, g, sh, fee, mut=None, **k):
        x, w = s.witness(g, sh, fee, **k)
        if mut:
            mut(x, w)
        x.pi = prove_seg(x, w)
        return x

    def pay(s, to, v, rcm, vbal=0, fee=1, d={}, **k):
        a, r = to.addr()
        g = s.draft([(a, rcm, v)], vbal, **d)
        to.inbox.append((r, rcm, v, g.outs[0]))
        sh = sighash([g])
        s.sign(g, sh)
        return [s.prove(g, sh, fee, **k)]
