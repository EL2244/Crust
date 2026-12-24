"""Executable protocol model. Ideal proofs, ideal signatures, ideal inclusion and exclusion; real hashes.
The ledger around the stamps and ladders is a toy. A transaction has parts, each with its own proof, fee ladder and signing keys (rows).
A part balances exactly, by a closed sum at a random point, by a masked sum shared with other parts (open; row tokens let one
signature cover several parts) or through ports, hidden values that two parts match. X holds public coins, mints (notes of public
value), payer tags and needs (a transaction that the block must also hold). A direct slot spends an output of its own block; a
covenant note is spent by its key or by one message fixed in its address (a plan); a melt merges bodies into one unordered body, from which groups
can be dropped. Cfg.aux is the length of an epoch tag beside each nullifier.
Every check goes through chk(name, cond), apart from ten on the form of inputs and on public coins, which always refuse; OFF holds the names deleted by a mutation test.
Two switches are read from the environment:
RECORD=1: one public record per (cm, height), the record is the note's name, repeated records are rejected
          (default: notes are named by position and tolls are recorded per occurrence);
BASE=1:   the fee base is hashed into the start of the ladder."""

import hashlib, random, copy, os
from collections import Counter
from dataclasses import dataclass, field
import bus

OFF = set()
SEEN = set()


class Reject(Exception):
    pass


def chk(name, cond):
    SEEN.add(name)
    if not cond and name not in OFF:
        raise Reject(name)


def on(name):
    SEEN.add(name)
    return name not in OFF


RECORD = os.environ.get('RECORD') == '1'
BASE = os.environ.get('BASE') == '1'


class Cfg:
    n = 32
    aux = 0
    K = 8
    D = 6
    EL = 4
    grid = 1
    branch = 1
    maxslots = 8192


T = [100, 141, 200, 283, 400, 566, 800, 1131, 1600]
CODES = {}


def setcodes():
    CODES.update({1: bus.A(), 2: bus.B(), 3: bus.C(), 4: bus.D()})


setcodes()
CNT = Counter()
WHERE = ['native']


class scope:
    def __init__(s, w):
        s.w = w

    def __enter__(s):
        WHERE.append(s.w)

    def __exit__(s, *a):
        WHERE.pop()


def H(tag, *p):
    m = b''.join(p)
    CNT[WHERE[-1]] += max(1, -(-len(m) // 64))
    CNT[(WHERE[-1], tag)] += max(1, -(-len(m) // 64))
    t = tag.encode() if on('tags') else b''
    return (
        hashlib.blake2s(m, person=t).digest()
        if Cfg.n == 32
        else hashlib.blake2b(m, person=t, digest_size=Cfg.n).digest()
    )


u = lambda x, k: (x % (1 << 8 * k)).to_bytes(k, 'little')
# H joins its arguments and u wraps, so an encoding is injective only where these two tests hold
wide = lambda *xs, n=None: all(type(x) is bytes and len(x) == (n or Cfg.n) for x in xs)
fits = lambda x, k: isinstance(x, int) and 0 <= x < 1 << 8 * k
R = random.Random(1)
rb = lambda: R.randbytes(Cfg.n)
PROOFS = {}
SIGS = set()
CTX = {}
CMO = {}
CO = {}
KEYS = {}
POL = {}
DIR = {}
SK = {}
NC = {}
CERT = set()
FREEK = set()


def reset(seed=1):
    for d in (PROOFS, CTX, CMO, CO, KEYS, POL, DIR, SK, NC, CERT, FREEK):
        d.clear()
    SIGS.clear()
    R.seed(seed)
    CNT.clear()
    setcodes()
    Cfg.branch = 1


fee = lambda base, j: base * T[j]
DED, PUB = 0, 1
NUL = (0xFFFFFFFF, 0xFFFFFFFF)
EX, PHI, OPEN = 0, 1, 2
V63 = 1 << 63
blk = lambda x: max(1, -(-x // 64))


def hpk(nk, ak, cv):
    return H('pkc', nk, ak, cv) if cv else H('pk', nk, ak)


def mkpk(nk, ak, cv=None):
    pk = hpk(nk, ak, cv)
    KEYS[pk] = (nk, ak, cv)
    return pk


def mkcov(m):
    sa = rb()
    cv = H('cov', sa, m)
    POL[cv] = (sa, m)
    return cv


def secret(ak):
    return SK.get(ak)


def hdir(c, w, j):
    d = H('dir', c, w + u(j, 2) if on('dir.parent') else b'')
    DIR[d] = c
    return d


@dataclass
class Out:
    pk: bytes
    v: int
    a: int = 0
    rcm: bytes = field(default_factory=rb)
    b: int = 0

    def cm(s):
        c = H('cm', u(s.b if on('cm.b') else 0, 1), s.rcm, s.pk, u(s.a, Cfg.n), u(s.v, 8))
        if c not in CMO:
            CMO[c] = copy.copy(s)
        return c


# ideal channel: carries the opening; AD (w0,j) unless meltable (w0 is not on chain in a melt)
def memo(cm, w0, j, melt):
    with scope('free'):
        return H('enc', cm, b'' if melt and on('wallet.meltAD') else w0 + u(j, 2))


def adj(cm, mode, amt, ht=0):
    c = H('adj', cm, u(mode, 1), u(amt, 8), u(ht if on('adj.ht') else 0, 4) if RECORD else b'')
    CO[c] = (cm, mode, amt)
    return c


def nid(c, pos):
    return c if RECORD else H('id', c, u(pos[0], 4), u(pos[1], 4)) if on('id.pos') else H('id', c)


@dataclass
class In:
    nk: bytes
    ak: bytes
    cv: bytes
    v: int
    a: int
    rcm: bytes
    mode: int = DED
    amt: int = 0
    pos: tuple = NUL
    # kinds: R real, D dummy, X direct
    kind: str = 'R'
    cov: bool = False
    b: int = 0
    par: tuple = None
    pk_override: bytes = None
    mk_override: bytes = None

    def calc(s, mk=True):
        pk = hpk(s.nk, s.ak, s.cv)
        if s.pk_override is not None:
            chk('in.pk', pk == s.pk_override)
            pk = s.pk_override
        c = adj(Out(pk, s.v, s.a, s.rcm, s.b).cm(), s.mode, s.amt, s.pos[0] if s.mode == PUB else 0)
        i = hdir(c, *s.par) if s.kind == 'X' else nid(c, s.pos)
        if s.kind == 'X' or not mk:
            return c, i, None
        return c, i, H('mk', s.nk, s.rcm, i)

    def val(s):
        return (s.a, s.v - s.amt) if s.mode == DED else (0, s.amt)

    def pin(s, i=None):
        return (
            b'D' + u(0, Cfg.n + 8)
            if s.kind == 'D'
            else (
                b'C' + (u(s.val()[0], Cfg.n) + u(s.val()[1], 8) if on('cov.pinval') else b'')
                if s.cov
                else s.kind.encode() + (i or s.calc(False)[1]) + u(0, 8)
            )
        )


def dummy():
    return In(None, None, None, 0, 0, None, kind='D')


def hole(v, a=0):
    return In(b'', b'', None, v, a, b'', cov=True)  # covenant input before its note exists


def slot(mk, epoch):
    with scope('nul'):
        return H('nf', mk) + hashlib.shake_128(mk + u(epoch, 4)).digest(Cfg.aux)


def dumkey(th, w0, l):
    return H('dum', th, w0 if on('dum.w0') else b'', u(l, 2))


def bind(th, w0, j):
    return H('bind', th, w0, u(j, 2))


def encvec(v):
    return b''.join(u(a, Cfg.n) + u(x, 8) for a, x in sorted(v.items()))


@dataclass
class Port:
    sign: int
    vec: dict
    r: bytes = field(default_factory=rb)

    def p(s):
        return H('port', s.r, encvec(s.vec))


@dataclass
class Wit:
    # rows (ak,t,lead)
    ins: list
    outs: list
    rows: list
    k: int = 0
    theta: bytes = field(default_factory=rb)
    rho: int = None
    ports: list = field(default_factory=list)
    klen: int = None
    phi: tuple = None


def E_of(w, p, pins):
    o = p.sum == OPEN
    rows = b''.join(ak + u(t, 3) + u(l, 2) for ak, t, l in w.rows)
    rho = u(w.rho, CODES[p.code].size) if o and on('E.rho') else b''
    return H(
        'E',
        w.theta,
        u(w.k, 1),
        u(p.base, 2) if BASE else b'',
        u(len(pins), 2),
        u(len(w.rows), 1),
        u(len(rho), 1),
        rho,
        b''.join(pins) if on('E.pins') else b'',
        rows if on('E.rows') else b'',
    )


def down(wj, j, to=0):
    for l in range(j - 1, to - 1, -1):
        wj = H('lad', u(l, 1), wj)
    return wj


@dataclass
class Part:
    solo: bool = False
    sum: int = EX
    code: int = 0
    exp: bool = False
    melt: bool = False
    nd: int = 0
    base: int = 0
    pub: dict = field(default_factory=dict)
    cms: list = None
    ports: list = field(default_factory=list)
    kappas: list = field(default_factory=list)
    memos: list = None
    expiry: int = 10**6
    sigma: int = 0
    # last nd slots are direct; sig None = covered
    anchor: int = 0
    slots: list = None
    j: int = 0
    wj: bytes = None
    z: int = None
    sig: list = None
    open = property(lambda s: s.sum == OPEN)

    def flags(s):
        return u(s.solo | s.sum << 1 | max(s.code - 1, 0) << 3 | s.exp << 5 | s.melt << 6, 1)

    def w0(s):
        return down(s.wj, s.j)

    def nslots(s):
        return s.slots[: s.sigma - s.nd]

    def dslots(s):
        return s.slots[s.sigma - s.nd :]

    def pubb(s):
        return (
            u(s.pub.get(0, 0), 8) + u(len([a for a in s.pub if a]), 1) + encvec({a: x for a, x in s.pub.items() if a})
        )

    def common(s, w0):
        return b''.join(
            [
                s.flags(),
                u(s.nd, 2),
                u(s.sigma, 2),
                u(len(s.cms), 2),
                u(len(s.ports), 2),
                u(len(s.kappas), 1),
                w0,
                u(s.base, 2),
                s.pubb(),
            ]
            + s.cms
            + [u(g > 0, 1) + p for g, p in s.ports]
            + s.kappas
        )

    def eff(s, w0, md=None):
        md = md or [H('memo', m) for m in s.memos]
        q = copy.copy(s)
        for n, f, v in (
            ('cms', 'cms', []),
            ('pub', 'pub', {}),
            ('ports', 'ports', []),
            ('base', 'base', 0),
            ('flags', 'melt', False),
            ('kappas', 'kappas', []),
        ):
            if not on('eff.' + n):
                setattr(q, f, v)
        return H(
            'eff',
            q.common(w0 if on('eff.w0') else b''),
            u(s.expiry, 4) if on('eff.expiry') else b'',
            *(md if on('eff.memo') else []),
        )


@dataclass
class Tx:  # X: tin (outpoint,v,key,payer), tout (v,key,payer), mints (cm,amt,payer), needs
    parts: list
    tin: list = field(default_factory=list)
    tout: list = field(default_factory=list)
    mints: list = field(default_factory=list)
    needs: bytes = b''

    def hasX(s):
        return bool(s.tin or s.tout or s.mints or s.needs)

    def idsf(s, effs, br=None):
        np = lambda l: l if on('txid.payer') else [x[:-1] for x in l]
        X = (
            H(
                'X',
                repr(
                    (
                        np(s.tin),
                        np(s.tout) if on('txid.tout') else 0,
                        np(s.mints) if on('txid.mints') else 0,
                        s.needs if on('txid.needs') else b'',
                    )
                ).encode(),
            )
            if s.hasX() or not on('txid.needs')
            else b''
        )
        txid = H('tx', u(len(effs), 2), *effs, X)
        return txid, H('sig', txid, brn(br))

    def ids(s, mds=None, br=None):
        w0 = [p.w0() for p in s.parts]
        effs = [p.eff(w, mds and mds[i]) for i, (p, w) in enumerate(zip(s.parts, w0))]
        return w0, effs, *s.idsf(effs, br)

    def stmts(s, ctxs=None, mds=None, br=None):
        w0, effs, txid, sh = s.ids(mds, br)
        out = []
        for i, p in enumerate(s.parts):
            m = msg(p.solo, sh, i, effs[i], br)
            out.append(Stmt(p, ctxs[i] if ctxs else b'', w0[i], m, gam(p, sh, m, effs[i]), i))
        return out

    def wtxid(s):
        return s.ids()[2] + H('auth', repr([(p.anchor, p.slots, p.j, p.wj, p.z, p.sig) for p in s.parts]).encode())

    def fee(s):
        return sum(fee(p.base, p.j) for p in s.parts)


def brn(br):
    return u((Cfg.branch if br is None else br) if on('sig.branch') else 0, 4)


def msg(solo, sh, i, eff, br=None):
    return H('solo', eff, brn(br)) if solo else H('msg', sh, u(i if on('msg.index') else 0, 2))


def rowmsg(m, ak):
    return H('row', m, ak) if on('row.name') else m


def gam(p, sh, m, eff):
    if p.sum == EX:
        return None
    src = m if p.solo else (sh if on('gamma.common') else eff)
    return CODES[p.code].gamma(int.from_bytes(H('G', src if on('gamma.late') else b'fixed'), 'little'))


def xsig(o, sh, op):
    return (o, sh, op if on('X.perinput') else 0)


def sigma(k, m):
    return hashlib.sha256(k + m).digest()


def authP(p, m, sig):
    return len(sig) == len(p.kappas) and all(s == sigma(k, m) and (k, m) in SIGS for k, s in zip(p.kappas, sig))


class Stmt:
    def __init__(s, p, ctx, w0, m, g, i):
        s.p, s.ctx, s.w0, s.m, s.g, s.i = p, ctx, w0, m, g, i

    def d(s, covered=None):
        p = s.p
        f = lambda n, c, v: v() if c and on('x.' + n) else b''
        x = (
            f('ctx', 1, lambda: s.ctx)
            + p.common(s.w0)
            + f('slots', 1, lambda: b''.join(p.slots))
            + f('msg', not p.exp, lambda: s.m)
            + f('gamma', p.sum != EX, lambda: u(s.g, Cfg.n))
            + f('i', p.open, lambda: u(s.i, 2))
            + f('z', p.open, lambda: u(p.z, CODES[p.code].size))
        )
        if not p.exp:
            return H('leaf', x)
        if covered is None:
            covered = p.sig is None
        return H('leaf1', x, f('msg1', 1, lambda: s.m)) if covered else H('leaf0', x)


def tok(ak, lead):
    return (1 << 254) | (int.from_bytes(H('tok', ak, u(lead if on('tok.lead') else 0, 2)), 'little') % (1 << 254))


def net_of(p, w):
    n = Counter()

    def emb(a):
        if not on('asset.tag'):
            return a % (1 << 255)
        chk('asset.range', 0 <= a < 1 << 254)
        return a % (1 << 254)

    for i in w.ins:
        a, v = i.val()
        n[emb(a)] += v
    for o in w.outs:
        n[emb(o.a)] -= o.v
    for q in w.ports:
        for a, x in q.vec.items():
            n[emb(a)] += q.sign * x
    for a, x in p.pub.items():
        n[emb(a)] -= x
    if p.open:
        for ak, t, l in w.rows:
            n[tok(ak, l)] += t
    return {a: x for a, x in n.items() if x}


def flags_fit(p):
    return (
        p.sum in (EX, PHI, OPEN)
        and p.code in range(5)
        and (p.code > 0) == (p.sum != EX)
        and all(f in (0, 1) for f in (p.solo, p.exp, p.melt))
    )


def counts_fit(p):
    return (
        all(fits(c, 2) for c in (p.nd, p.sigma, len(p.cms), len(p.ports)))
        and fits(len(p.kappas), 1)
        and fits(len(p.pub), 1)
        and all(g in (1, -1) for g, _ in p.ports)
    )


def stmt_fits(x):
    """The statement has one reading: every count, number and string has the width of its field."""
    p = x.p
    return (
        flags_fit(p)
        and counts_fit(p)
        and p.nd <= p.sigma == len(p.slots)
        and fits(p.base, 2)
        and fits(x.i, 2)
        and wide(x.ctx, x.w0, x.m, *p.cms, *p.kappas, *p.dslots(), *(q for _, q in p.ports))
        and wide(*p.nslots(), n=Cfg.n + Cfg.aux)
        and all(abs(v) < V63 and fits(a, Cfg.n) for a, v in p.pub.items())
        and (p.sum == EX or fits(x.g, Cfg.n))
        and (not p.open or fits(p.z, CODES[p.code].size))
    )


def R_part(x, w, tag1=False):
    p = x.p
    st = CTX[x.ctx]
    aks = [r[0] for r in w.rows]
    pins = []
    n = Cfg.n
    C = WHERE[-1]
    if not (len(w.ins) == len(p.slots) == p.sigma and len(w.outs) == len(p.cms) and len(w.ports) == len(p.ports)):
        raise Reject('len')
    chk('stmt.fields', stmt_fits(x))
    chk('wit.kinds', all(i.kind in ('R', 'D', 'X') for i in w.ins))
    for l, (i, s) in enumerate(zip(w.ins, p.slots)):
        chk('in.kind', (i.kind == 'X') == (l >= p.sigma - p.nd))
        c0 = CNT[C]
        if i.kind == 'D':
            mk = dumkey(w.theta, x.w0, l)
            if i.mk_override:
                chk('dum.key', mk == i.mk_override)
                mk = i.mk_override
            chk('in.slot', s == slot(mk, st.epoch()))
            chk('dum.zero', i.val()[1] == 0)
            pins.append(i.pin())
        else:
            chk('in.width', wide(i.nk, i.ak, i.rcm, *filter(None, [i.cv])) and i.mode in (DED, PUB))
            c, d, mk = i.calc()
            pins.append(i.pin(d))
            chk('in.val', 0 <= i.val()[1] < V63)
            chk('in.pubzero', i.mode == DED or i.a == i.v == i.b == 0)
            if i.cov:
                chk('cov.inline', not p.exp)
                chk('cov.exact', p.sum == EX)
                chk('cov.nonsolo', not p.solo)
                chk('cov.real', i.kind == 'R')
                chk('cov.msg', H('cov', POL.get(i.cv, (b'',))[0], x.m) == i.cv)
            else:
                chk('in.row', i.ak in aks)
            if i.kind == 'X':
                chk('dir.id', s == d)
                chk('dir.mode', i.mode == DED)
            else:
                chk('in.slot', s == slot(mk, st.epoch()))
                chk('in.incl', d in st.ids)
                chk(
                    'in.excl',
                    not any(h // Cfg.EL < st.epoch() and h >= st.ids.get(d, 0) for h in st.nfs.get(s[:n], ())),
                )
        # uniform: pk cm adj id mk|dum cov
        CNT[C] = (
            c0
            + blk(3 * n)
            + blk(3 * n + 9)
            + blk(n + 9)
            + (
                blk(2 * n + 2)
                if i.kind == 'X'
                else blk(n + 8) + blk(3 * n) + (not (p.exp or p.solo or p.sum)) * blk(2 * n)
            )
        )
    for j, (o, cm) in enumerate(zip(w.outs, p.cms)):
        chk('out.width', wide(o.pk, o.rcm))
        chk('out.cm', o.cm() == cm)
        chk('out.range', 0 <= o.v < V63)
        chk('out.b', o.b == p.melt)
        if p.melt:
            chk('out.bind', o.rcm == bind(w.theta, x.w0, j))
    chk('slot0.asset', w.outs[0].a == 0)
    chk('wit.width', wide(w.theta, *aks, *(q.r for q in w.ports)) and all(fits(l, 2) for *_, l in w.rows))
    chk('wit.rho', not p.open or fits(w.rho, CODES[p.code].size))
    chk('k<=K', 0 <= w.k <= Cfg.K)
    chk('slot0.cap', fee(p.base, w.k) <= w.outs[0].v)
    kl = w.k if w.klen is None else w.klen
    # the ladder is charged K calls, the trapdoor branch 2
    chk('ladder.len', kl == w.k)
    chk('ladder.w0', down(E_of(w, p, pins), kl) == x.w0)
    CNT[C] += max(0, Cfg.K - kl) + 2
    chk('row.count', 1 <= len(w.rows) <= 4)
    ks = list(p.kappas)
    if p.exp:
        chk('exp.kappa', len(ks) == sum(t >= 0 for _, t, _ in w.rows))
    for ak, t, l in w.rows:
        chk('row.range', -1 <= t < 1 << 16)
        if not p.open:
            chk('closed.t0', t == 0)
        if t < 0:
            CNT[C] += (not p.exp) * blk(2 * n)
            continue
        if p.open:
            chk('row.lead', l == x.i)
        if p.exp and ks:
            chk('exp.cert', (ak, ks.pop(0)) in CERT)
        else:
            chk('auth', (secret(ak), rowmsg(x.m, ak)) in SIGS)
    for q, (g, pp) in zip(w.ports, p.ports):
        chk('port.open', q.p() == pp)
        chk('port.sign', q.sign == g)
        chk('port.range', len(q.vec) <= 2 and all(abs(v) < V63 for v in q.vec.values()))
    chk('pub.range', len(p.pub) <= 2 and all(abs(v) < V63 for v in p.pub.values()))
    nt = net_of(p, w)
    chk('class.flags', w.phi is None)
    if p.sum != EX and p.code == 4:
        CNT[C] += len(w.ins) + len(w.outs) + len(w.rows) * p.open + 2 * len(w.ports)
    if w.phi:
        c = CODES[w.phi[0]]
        chk('bal.phi', c.phi(w.phi[1], nt) == c.zero)
    elif p.open:
        if p.code == 1:
            chk('codeA.single', set(nt) <= {0} and all(t == 0 for _, t, _ in w.rows))
        c = CODES[p.code]
        chk('bal.open', p.z == c.add(w.rho, c.phi(x.g, nt)))
    elif p.sum == PHI:
        chk('phi.notA', p.code != 1)
        c = CODES[p.code]
        chk('bal.phi', c.phi(x.g, nt) == c.zero)
    else:
        chk('bal.exact', not nt)
    chk('lvl0.tag', not tag1)
    return x.d(tag1)


@dataclass
class Stamp:
    level: int
    root: bytes
    proof: bytes


def _issue(l, root):
    pr = rb()
    PROOFS[pr] = (l, root)
    return Stamp(l, root, pr)


def verify(s, root):
    return PROOFS.get(s.proof) == (s.level, root)


def prove(x, w, tag1=False):
    with scope('part'):
        return _issue(0, R_part(x, w, tag1))


# trees: ('L',d) ('N',a,b) ('T',cm,(rate,level),a) ('C',h)
def root(t):
    return (
        t[1]
        if t[0] in 'LC'
        else (
            H('node', root(t[1]), root(t[2]))
            if t[0] == 'N'
            else H('toll', t[1], u(t[2][0], 8), u(t[2][1], 1), root(t[3]))
        )
    )


def tree_fits(t):
    if t[0] == 'N':
        return tree_fits(t[1]) and tree_fits(t[2])
    return t[0] in ('L', 'C', 'T') and wide(t[1]) and (t[0] != 'T' or tree_fits(t[3]))


def leaves(t):
    return (
        [t[1]] if t[0] == 'L' else [] if t[0] == 'C' else leaves(t[3]) if t[0] == 'T' else leaves(t[1]) + leaves(t[2])
    )


def prune(t, keep):
    """Project: no proving. keep is a set that is consumed, so repeats are cut."""
    if t[0] == 'C':
        return t
    if t[0] == 'L':
        if t[1] in keep:
            keep.discard(t[1])
            return t
        return ('C', t[1])
    if t[0] == 'T':
        a = prune(t[3], keep)
        r = ('T', t[1], t[2], a)
        return ('C', root(r)) if a[0] == 'C' else r
    a, b = prune(t[1], keep), prune(t[2], keep)
    return ('C', root(('N', a, b))) if a[0] == b[0] == 'C' else ('N', a, b)


def summed(tl):
    if not (RECORD and on('toll.sum')):
        return tl
    d = {}
    for cm, a in tl:
        d[cm] = d.get(cm, 0) + a
    return list(d.items())


def tolls(t, lf, up=99):
    if t[0] in 'LC':
        return []
    if t[0] == 'N':
        return tolls(t[1], lf, up) + tolls(t[2], lf, up)
    r, l = t[2]
    chk('stamp.rate', 0 <= r < V63)
    chk('stamp.level1', l >= 1)
    chk('stamp.levels', l < up)
    a = sum(min(r, lf.get(d, 0) // (2 * Cfg.D)) if on('stamp.cap') else r for d in leaves(t[3]))
    return ([(t[1], a)] if a or not on('stamp.zero') else []) + tolls(t[3], lf, l)


def trim(t, addr, side):
    if not addr:
        chk('trim.node', t[0] == 'N')
        return t[1 + side] if t[0] == 'N' else t[3]
    if t[0] == 'T':
        return t[:3] + (trim(t[3], addr[1:], side),)
    return ('N', trim(t[1], addr[1:], side), t[2]) if addr[0] == 0 else ('N', t[1], trim(t[2], addr[1:], side))


def derive(e, level):
    k = e[0]
    if k == 'use':
        chk('agg.child', verify(e[1], e[1].root))
        chk('agg.level', e[1].level < level)
        return e[1].root
    if k == 'join':
        return H('node', derive(e[1], level), derive(e[2], level))
    if k == 'toll':
        chk('toll.width', wide(e[1]))
        chk('toll.level', e[2][1] == level)
        return H('toll', e[1], u(e[2][0], 8), u(e[2][1], 1), derive(e[3], level))
    if k == 'trim':
        chk('trim.width', tree_fits(e[2]))
        chk('trim.root', derive(e[1], level) == root(e[2]))
        return root(trim(e[2], e[3], e[4]))
    if k == 'sig':
        x = e[2]
        chk('sig.fields', stmt_fits(x))
        chk('sig.leaf0', derive(e[1], level) == x.d(False))
        chk('sig.auth', authP(x.p, x.m, e[3]))
        return x.d(True)
    if k == 'melt':
        return R_melt(e[1], e[2], level)


def aggregate(e, level):
    chk('agg.depth', level <= Cfg.D)
    with scope('agg'):
        return _issue(level, derive(e, level))


def merge(items, toll=None):
    """items: [(stamp,tree)] -> (stamp,tree), balanced join"""

    def go(l):
        if len(l) == 1:
            return ('use', l[0][0]), l[0][1]
        a, b = go(l[: len(l) // 2]), go(l[len(l) // 2 :])
        return ('join', a[0], b[0]), ('N', a[1], b[1])

    e, t = go(items)
    lv = 1 + max(s.level for s, _ in items)
    if toll:
        q = (toll[0], (toll[1], lv))
        e, t = ('toll', *q, e), ('T', *q, t)
    return aggregate(e, lv), t


def pm(ps):
    return Counter(q for p in ps for g, q in p.ports if g > 0) == Counter(q for p in ps for g, q in p.ports if g < 0)


def stateless(tx, pre, xs):
    ps = tx.parts
    op = [p for p in ps if p.open]
    pub = Counter()
    for p, x in zip(ps, xs):
        if not (
            p.cms
            and flags_fit(p)
            and 0 <= p.base < 65536
            and 0 <= p.nd <= p.sigma == len(p.slots)
            and (p.exp or not p.kappas)
            and len(p.memos) == len(p.cms)
        ):
            raise Reject('enc')
        chk(pre + '.counts', counts_fit(p))
        chk(pre + '.j0', p.j >= 0)
        chk(pre + '.jK', p.j <= Cfg.K)
        chk(
            pre + '.width',
            wide(p.wj, *p.cms, *p.kappas, *p.dslots(), *(q for _, q in p.ports))
            and wide(*p.nslots(), n=Cfg.n + Cfg.aux),
        )
        chk(pre + '.expiry32', fits(p.expiry, 4))
        chk(pre + '.zrange', not p.open or fits(p.z, CODES[p.code].size))
        chk(pre + '.pubrange', all(abs(v) < V63 and fits(a, Cfg.n) for a, v in p.pub.items()))
        chk(pre + '.shape', p.sigma > p.nd)
        chk(pre + '.solo-open', not (p.solo and p.open))
        pub.update(p.pub)
        if p.exp and p.sig is not None:
            chk(pre + '.authP', authP(p, x.m, p.sig))
    chk(pre + '.count', len(ps) <= 1024 and sum(p.sigma + len(p.cms) + len(p.ports) for p in ps) <= Cfg.maxslots)
    if op:
        chk(pre + '.samecode', len({p.code for p in op}) == 1)
        c = CODES[op[0].code]
        chk(pre + '.znz', op[0].code != 3 or all(p.z for p in op))
        chk(pre + '.zsum', bus.total(c, [p.z for p in op]) == c.zero)
    if pre == 'tx' or on('melt.closed'):
        chk(pre + '.ports', pm(ps))
    chk(pre + '.pubasset', not any(v for a, v in pub.items() if a))
    return pub


def outs_c(p):
    return [adj(cm, DED, fee(p.base, p.j) if l == 0 and on('block.deduct') else 0) for l, cm in enumerate(p.cms)]


# ---- melt. R-tree: ('n',a,b) | ('S',salt,ents,fee,info) | ('U',D,fee,R,inner Melter)
def ent_s(s):
    return H('entS', s) if on('melt.enttag') else H('entO', s[: Cfg.n], H('memo', s[Cfg.n :]))


def ent_o(c, md):
    return H('entO', c, md)


hsum = lambda sa, e, f: H('msum', sa, uf(f), *e)
hsub = lambda D, f, Rr: H('msub', D, uf(f), Rr)
hD = lambda e: H('D', *sorted(e))


def mroot(t):
    return H('mnode', mroot(t[1]), mroot(t[2])) if t[0] == 'n' else hsum(*t[1:4]) if t[0] == 'S' else hsub(*t[1:4])


def bal(l):
    return l[0] if len(l) == 1 else ('n', bal(l[: len(l) // 2]), bal(l[len(l) // 2 :]))


def mleaf(br, ctx, exp, f, D, Rr):
    return H(
        'melt', u(br, 4) if on('melt.x.branch') else b'', ctx, u(exp, 4), uf(f) if on('melt.x.fee') else b'', D, Rr
    )


@dataclass
class Melted:
    branch: int
    anchor: int
    expiry: int
    fee: int
    R: bytes
    slots: list
    outs: list
    dropped: list = field(default_factory=list)
    live: list = field(default_factory=list)
    dead: list = field(default_factory=list)  # bookkeeping only

    def ents(s):
        return [ent_s(x) for x in s.slots] + [ent_o(c, H('memo', m)) for c, m in s.outs]

    def d(s, ctx):
        # path from the root: (bit,sib) or ('u',D,fee)
        e = s.ents()
        fs = [s.fee] + [o[3] for _, o in s.dropped] + [x[2] for path, _ in s.dropped for x in path if x[0] == 'u']
        chk('melt.fields', fits(s.expiry, 4) and all(fits(x, 8) for f in fs for x in f))
        chk('drop.width', all(wide(o[1], *o[2], *o[4:5], *(x[1] for x in path)) for path, o in s.dropped))
        ad = [tuple(x[0] for x in path) for path, _ in s.dropped]
        chk('drop.distinct', len(set(ad)) == len(ad))
        chk('drop.prefix', not any(len(a) < len(b) and b[: len(a)] == a for a in ad for b in ad))
        for path, o in s.dropped:
            if o[0] == 'S':
                h = hsum(*o[1:4])
            else:
                chk('drop.subD', hD(o[2]) == o[1])
                h = hsub(o[1], o[3], o[4])  # ('U',D,ents,fee,R)
            for x in reversed(path):
                if x[0] == 'u':
                    h = hsub(x[1], x[2], h)
                else:
                    chk('drop.canon', x[0] in (0, 1))
                    h = H('mnode', x[1], h) if x[0] & 1 else H('mnode', h, x[1])
            chk('drop.path', h == s.R)
            e = e + list(o[2])
        return mleaf(s.branch, ctx, s.expiry, s.fee, hD(e), s.R)

    def netfee(s):
        return s.fee - sum([o[3] for _, o in s.dropped if on('drop.fee')], FP((0, 0)))


def pref(t, p):
    with scope('free'):
        return [x.m for x in t.stmts() if x.p is p][0] if on('dir.msg') else p.w0()


def hdirf(y):
    with scope('free'):
        return hdir(y[0], pref(*y[2]), y[3])


class FP(tuple):  # (fee, f0)
    __add__ = lambda a, b: FP((a[0] + b[0], a[1] + b[1]))
    __sub__ = lambda a, b: FP((a[0] - b[0], a[1] - b[1]))
    __radd__ = lambda a, b: a


uf = lambda f: u(f[0], 8) + u(f[1], 8)


def groups_entries(gs):
    res = []
    for txs in gs:
        o = []
        res.append(
            (
                [q for t in txs for p in t.parts for q in p.nslots()],
                o,
                FP((sum(t.fee() for t in txs), sum(fee(p.base, 0) for t in txs for p in t.parts))),
            )
        )
        for t in txs:
            for p in t.parts:
                for c in p.dslots():
                    k = [
                        (l, y) for l in ([o] if on('melt.closed') else [r[1] for r in res]) for y in l if hdirf(y) == c
                    ]
                    chk('melt.dir', bool(k))
                    if k:
                        k[0][0].remove(k[0][1])
                o += [(c, m, (t, p), j) for j, (c, m) in enumerate(zip(outs_c(p), p.memos))]
                CNT[WHERE[-1]] += p.nd * blk(2 * Cfg.n + 2)

    def md(m):
        with scope('free'):
            return H('memo', m)

    return [
        (sl, [y[:2] for y in o], f, sorted([ent_s(q) for q in sl] + [ent_o(y[0], md(y[1])) for y in o]))
        for sl, o, f in res
    ]


def R_melt(y, w, level):
    br, ctx, exp, f, D, Rr = y
    good = set()
    st = CTX[ctx]
    chk('melt.branch', w['br'] == br)
    chk(
        'melt.witness',
        fits(exp, 4)
        and all(
            wide(g[1]) if g[0] == 'S' else wide(*g[2]) and fits(g[1][2], 4) and all(fits(v, 8) for v in g[1][3])
            for g in w['in']
        ),
    )
    C = WHERE[-1]
    for s, P in w['stamps']:
        r = derive(('use', s), level)
        good |= {r} if on('melt.bare') else set(leaves(P))

    def under(c, e, k):
        chk(k + '.ancestor', c in st.anc)
        chk(k + '.epoch', CTX[c].epoch() == st.epoch())
        chk(k + '.expiry', e >= exp)

    gs = [g for g in w['in'] if g[0] == 'S']
    for _, salt, txs in gs:
        for t, cx in txs:
            with scope('free'):
                md = [[H('memo', m) for m in p.memos] for p in t.parts]
            xs = t.stmts(cx, md, w['br'])
            pub = stateless(t, 'melt', xs)
            chk('melt.X', not t.hasX())
            chk('melt.pub', not pub[0])
            for p, x in zip(t.parts, xs):
                CNT[C] += Cfg.K - p.j
                chk('melt.flag', p.melt)
                chk('melt.covered', x.d() in good)
                under(x.ctx, p.expiry, 'melt')
    if not on('melt.closed'):
        chk('melt.ports', pm([p for g in gs for t, _ in g[2] for p in t.parts]))
    ge = iter(groups_entries([[t for t, _ in g[2]] for g in gs]))
    ls = []
    allE = []
    ft = 0
    for g in w['in']:
        if g[0] == 'S':
            _, _, pf, e = next(ge)
            ls.append(('S', g[1], e, pf))
        else:
            _, iy, e = g
            chk('sub.covered', mleaf(*iy) in good)
            chk('sub.branch', iy[0] == br)
            under(iy[1], iy[2], 'sub')
            chk('sub.D', hD(e) == iy[4])
            pf = iy[3]
            ls.append(('U', iy[4], pf, iy[5]))
        allE += e
        ft += pf
    chk('melt.R', mroot(bal(ls)) == Rr)
    chk('melt.D', hD(allE) == D)
    chk('melt.fee', f == ft)
    CNT[C] += 2
    return mleaf(*y)


class Melter:
    """inputs: groups (lists of Tx) or inner Melters"""

    def __init__(s, L, inputs, stamps, anchor=None, expiry=None, ctxs=None, tamper=None, br=None):
        a = L.h if anchor is None else anchor
        W = []
        s.ls = []
        stamps = list(stamps)
        s.txs = []
        sl = []
        ou = []
        ex = []
        ge = iter(groups_entries([g for g in inputs if isinstance(g, list)]))
        for g in inputs:
            if isinstance(g, list):
                a_, o, f, e = next(ge)
                sa = rb()
                s.ls.append(('S', sa, e, f, (a_, o, g)))
                W.append(('S', sa, [(t, [(ctxs or L.ctx)(p.anchor) for p in t.parts]) for t in g]))
                s.txs += g
                ex += [p.expiry for t in g for p in t.parts]
            else:
                b = g.body
                a_, o = b.slots, b.outs
                s.ls.append(('U', g.y[4], g.y[3], g.y[5], g))
                W.append(('U', g.y, b.ents()))
                s.txs += g.txs
                ex.append(b.expiry)
                if g.stamp:
                    stamps.append((g.stamp, g.tree))
            sl += a_
            ou += o
        s.body = Melted(
            Cfg.branch,
            a,
            expiry or min(ex),
            sum(x[3] if x[0] == 'S' else x[2] for x in s.ls),
            mroot(bal(s.ls)),
            sorted(sl),
            sorted(ou),
            [],
            list(s.txs),
        )
        if tamper:
            tamper(s)
        b = s.body
        s.y = (b.branch, L.ctx(a), b.expiry, b.fee, hD(b.ents()), b.R)
        s.stamp = aggregate(
            ('melt', s.y, {'stamps': stamps, 'in': W, 'br': br or Cfg.branch}),
            1 + max([x.level for x, _ in stamps] + [0]),
        )
        s.tree = ('L', s.stamp.root)
        s.g = (s.stamp, s.tree)

    def nodes(s):
        """all droppable (path, opening, slots, outs, txs)"""
        r = []

        def go(t, path):
            if t[0] == 'n':
                go(t[1], path + [(0, mroot(t[2]))])
                go(t[2], path + [(1, mroot(t[1]))])
            elif t[0] == 'S':
                r.append((path, t[:4], *t[4]))
            else:
                g = t[4]
                r.append((path, ('U', t[1], g.body.ents(), t[2], t[3]), g.body.slots, g.body.outs, g.txs))
                go(bal(g.ls), path + [('u', t[1], t[2])])

        go(bal(s.ls), [])
        return r

    def drop(s, idx):
        b = copy.copy(s.body)
        b.slots = list(b.slots)
        b.outs = list(b.outs)
        b.dropped = []
        b.dead = []
        nd = s.nodes()
        for i in idx:
            path, o, sl, ou, txs = nd[i] if isinstance(i, int) else i
            try:
                for x in sl:
                    b.slots.remove(x)
                for x in ou:
                    b.outs.remove(x)
            except ValueError:
                raise Reject('drop.sub')
            b.dropped.append((path, o))
            b.dead += txs
            live = list(b.live)
            for t in txs:
                k = [n for n, y in enumerate(live) if y is t]
                if k:
                    live.pop(k[0])
            b.live = live
        return b


# ---- ledger
@dataclass
class Block:
    bodies: list
    stamps: list
    claim: int = 0
    cbmints: list = field(default_factory=list)

    def header(s):
        f = lambda n, v: v if on('hdr.' + n) else 0
        with scope('free'):
            return H(
                'hdr',
                repr(
                    (
                        [
                            (
                                (b.wtxid() if on('hdr.wtxid') else b.ids()[2])
                                if isinstance(b, Tx)
                                else (
                                    b.branch,
                                    b.anchor,
                                    b.expiry,
                                    b.fee,
                                    b.R,
                                    sorted(b.ents() + [e for _, o in b.dropped for e in o[2]]),
                                    f('drops', b.dropped),
                                )
                            )
                            for b in s.bodies
                        ],
                        [(x.level, x.root, x.proof, f('trees', P)) for x, P in s.stamps],
                        s.claim,
                        s.cbmints,
                    )
                ).encode(),
            )


class State:
    def __init__(s):
        s.h = 0
        s.ids = {}
        s.nfs = {}
        s.pool = Counter()
        s.utxo = {}
        s.anc = set()
        s.notes = []
        s.exe = Counter()
        s.touts = []
        s.used = []
        s.claimed = 0
        s.burn = 0
        s.hash = b''

    def epoch(s):
        return s.h // Cfg.EL

    def clone(s):
        t = copy.copy(s)
        for k in ('ids', 'nfs', 'pool', 'utxo', 'anc', 'notes', 'exe', 'touts', 'used'):
            setattr(t, k, copy.copy(getattr(s, k)))
        return t


class Ledger:
    def __init__(s):
        s.ch = []
        s._push(State(), b'g')

    def issue(s, utxo, outs):  # ideal issuance: one block that creates public coins and notes
        g = s.st.clone()
        g.h += 1
        g.utxo.update(utxo)
        for i, o in enumerate(outs):
            c = adj(o.cm(), DED, 0)
            d = nid(c, (g.h, i))
            g.ids[d] = g.h
            g.notes.append((d, c, (g.h, i), True, 'issue'))
            g.pool[o.a] += o.v
        s._push(g, rb())

    def _push(s, st, d):
        st.hash = H('ctx', st.hash, d)
        st.anc.add(st.hash)
        CTX[st.hash] = st
        s.ch.append(st)

    h = property(lambda s: s.ch[-1].h)
    st = property(lambda s: s.ch[-1])

    def ctx(s, a):
        return s.ch[a].hash

    def reorg(s, k):
        del s.ch[len(s.ch) - k :]

    def empty(s, k=1):
        for _ in range(k):
            s.apply(Block([], []))

    def apply(s, B, dry=False):
        # new: (c, memo ok, source, matchable)
        st = s.st.clone()
        st.h += 1
        e = st.epoch()
        need = Counter()
        lf = {}
        fees = xf = 0
        sl = []
        new = []
        tids = set()

        def ctx(a):
            if not 0 <= a < st.h:
                raise Reject('anchor.range')
            chk('anchor.grid', a % Cfg.grid == 0)
            chk('anchor.epoch', a // Cfg.EL >= e - 1)
            return s.ctx(a)

        def leaf(d, f):
            need[d] += 1
            lf[d] = min(lf.get(d, f), f)

        for b in B.bodies:
            if isinstance(b, Melted):
                leaf(b.d(ctx(b.anchor)), (b.netfee() if on('stamp.postdrop') else b.fee)[on('melt.f0')])
                chk('tx.expiry', st.h <= b.expiry)
                chk('block.branch', b.branch == Cfg.branch)
                fees += b.netfee()[0]
                sl += b.slots
                with scope('free'):
                    src = {}
                    for t in b.live:
                        st.exe[t.ids()[3]] += 1
                        for p, x in zip(t.parts, t.stmts()):
                            st.exe[x.m] += 1
                            st.used += p.dslots()
                            for c in outs_c(p):
                                src[c] = x.m
                    new += [(c, c in CO and m == memo(CO[c][0], b'', 0, 1), src.get(c), False) for c, m in b.outs]
                    if not on('nf.unmelted'):
                        new += [
                            (c, 0, 'ghost', (pref(t, p), j))
                            for t in b.dead
                            for p in t.parts
                            for j, c in enumerate(outs_c(p))
                        ]
                    if not on('tx.needs.unmelted'):
                        tids |= {t.ids()[2] for t in b.live + b.dead}
                continue
            xs = b.stmts([ctx(p.anchor) for p in b.parts])
            pub = stateless(b, 'tx', xs)
            with scope('free'):
                _, _, txid, sh = b.ids()
            tids.add(txid)
            bl = pub[0]
            st.exe[sh] += 1
            if not b.parts and not b.tin:
                raise Reject('empty')
            for op, v, o, _ in b.tin:
                if op not in st.utxo:
                    raise Reject('utxo')
                v0, o0 = st.utxo.pop(op)
                chk('X.amt', (v0, o0) == (v, o))
                bl += v0
                chk('X.sig', xsig(o0, sh, op) in SIGS)
            for k, (v, o, py) in enumerate(b.tout):
                if v < 0:
                    raise Reject('tout')
                chk('tx.overwrite', (txid, k) not in st.utxo)
                bl -= v
                st.utxo[(txid, k)] = (v, o)
                st.touts.append((v, o, (sh, py)))
            for a, v in pub.items():
                st.pool[a] -= v
            for p, x in zip(b.parts, xs):
                leaf(x.d(), fee(p.base, 0 if on('stamp.f0') else p.j))
                chk('tx.expiry', st.h <= p.expiry)
                sl += p.nslots()
                st.exe[x.m] += 1
                for c in p.dslots():
                    k = [i for i, y in enumerate(new) if y[3] and hdir(y[0], *y[3][:2]) == c]
                    chk('nf.dir', bool(k))
                    st.used.append(c)
                    if k and on('nf.divert'):
                        new.pop(k[0])
                new += [
                    (c, m == memo(cm, x.w0, j, p.melt), x.m, (x.m if on('dir.msg') else x.w0, j, x.w0))
                    for j, (c, cm, m) in enumerate(zip(outs_c(p), p.cms, p.memos))
                ]
            for cm, a, py in b.mints:
                chk('tx.mintrange', 0 <= a < V63)
                bl -= a
                st.pool[0] += a
                new.append((adj(cm, PUB, a, st.h), None, (sh, py), False))
            chk('tx.xbal', bl >= 0)
            fees += b.fee()
            xf += max(bl, 0)
        for b in B.bodies:
            chk('tx.needs', not getattr(b, 'needs', b'') or b.needs in tids)
        act = Counter()
        tl = []
        for sp, P in B.stamps:
            chk('stamp.width', tree_fits(P))
            chk('stamp.verify', verify(sp, root(P)))
            act.update(leaves(P))
            chk('stamp.resolve', all(d in need for d in leaves(P)))
            if on('block.toll'):
                tl += tolls(P, lf, sp.level + 1)
        chk('stamp.cover', all(act[d] >= 1 for d in need))
        chk('stamp.once', all(act[d] <= need[d] for d in need))
        for q in sl:
            nf = q[: Cfg.n]
            old = st.nfs.get(nf, ())
            chk('nf.inblock', st.h not in old)
            chk('nf.window', not any(h // Cfg.EL == e and h != st.h for h in old))
            chk('nf.prev', not any(h // Cfg.EL == e - 1 for h in old))
            st.nfs[nf] = old + (st.h,)
        ts = sum(a for _, a in tl)
        cb = sum(a for _, a in B.cbmints)
        chk('cb.range', all(0 <= a < V63 for _, a in B.cbmints))
        new = [x for x in new if x[2] != 'ghost'] + [
            (adj(cm, PUB, a, st.h), None, 'toll', False) for cm, a in summed(tl) + B.cbmints
        ]
        with scope('nul'):
            for i, (c, m, sr, k) in enumerate(new):
                # mutant: a wallet accepts one note per (w0, index)
                if k and m and not on('wallet.keep'):
                    m = k[1:] not in st.exe
                    st.exe[k[1:]] += 1
                d = nid(c, (st.h, i))
                if RECORD:
                    chk('block.repeat', d not in st.ids)
                st.ids.setdefault(d, st.h)
                st.notes.append((d, c, (st.h, i), m, sr))
        st.pool[0] += ts + cb - fees
        chk('value.counter', all(v >= 0 for v in st.pool.values()))
        av = fees + xf - ts
        chk('value.claim0', B.claim >= 0)
        chk('value.claim', B.claim + cb <= av)
        st.claimed += B.claim
        st.burn += av - cb - B.claim
        if dry:
            s.dryst = st
        else:
            with scope('free'):
                s._push(st, B.header() + rb())
        return av


# ---- parties
class Device:
    """Stateless: shown/cov/ok are test logs never read by approve(). Accounts 0,1 share one signing secret, 2 has its own."""

    def __init__(s, name, honest=True):
        s.honest = honest
        s.seed = rb()
        s.aks = [rb() for _ in range(3)]
        s.ak = s.aks[0]
        s.t = [name + '0', name + '1']
        SK.update(zip(s.aks, (name + 'k', name + 'k', name + 'k2')))
        s.nks = [H('nkd', s.seed, u(i, 4)) for i in range(4)]
        s.rc = set()
        s.mac = set()
        s.shown = {}
        s.cov = set()
        s.ok = set()

    def nk(s, i=0):
        return s.nks[i]

    def addr(s, i=0, acct=0):
        return mkpk(s.nks[i], s.aks[acct])

    def mint(s, i=0):
        o = Out(s.addr(i), 0)
        s.rc.add(o.rcm)
        o.cm()
        return o  # seed-derived rcm (ideal)

    def owns(s, ak):
        return ak in s.aks

    def kappa(s, ak):
        assert s.owns(ak)
        k = rb()
        CERT.add((ak, k))
        return k

    def _open(s, p, w, eff, why):
        real = [x for x in w.ins if x.kind != 'D' and not x.cov]
        chk(
            'dev.fields',
            all(x.kind in ('R', 'D', 'X') and 0 <= x.val()[1] < V63 and fits(x.a, Cfg.n) for x in w.ins)
            and all(wide(x.nk, x.ak, x.rcm, *filter(None, [x.cv])) and x.mode in (DED, PUB) for x in real)
            and all(wide(o.pk, o.rcm) and 0 <= o.v < V63 and fits(o.a, Cfg.n) for o in w.outs)
            and wide(w.theta, *(r[0] for r in w.rows))
            and all(-1 <= t < 1 << 16 and fits(l, 2) for _, t, l in w.rows)
            and 0 <= w.k <= Cfg.K
            and len(p.memos) == len(w.outs),
        )
        w0 = down(E_of(w, p, [x.pin() for x in w.ins]), w.k)
        q = copy.copy(p)
        q.cms = [o.cm() for o in w.outs]
        q.ports = [(x.sign, x.p()) for x in w.ports]
        chk(why, q.eff(w0) == eff)
        return w0

    def approve(s, tx, lead, opened, plans={}, foreign=()):
        with scope('free'):
            effs = tx.ids()[1]
        with scope('device'):
            txid, sh = tx.idsf(effs)
            P = tx.parts
            loss = Counter()
            pend = {}
            cov = set()
            ok = set()
            chk('dev.index', 0 <= lead and all(0 <= i < len(P) for i in opened))
            ms = {i: msg(P[i].solo, sh, i, effs[i]) for i in opened}
            chk('dev.pay.virtual', (lead < len(P)) == (lead in opened))
            mac = set()
            solo = lead in opened and P[lead].solo

            def credit(p, w, w0, plan=False):
                for j, o in enumerate(w.outs):
                    chk('dev.out.memo', p.memos[j] == memo(p.cms[j], w0, j, p.melt))
                    nk, ak, cv = KEYS.get(o.pk, (0, 0, 0))
                    f = lambda k: fee(p.base, k) if j == 0 else 0
                    own = (nk in s.nks or not on('dev.out.nk')) and (ak in s.aks or cv and not on('dev.plan.ak'))
                    if plan and j == 0:
                        chk('dev.plan.change', own and (not cv or not on('dev.plan.slot0')))
                    if not own:
                        continue
                    hpk(nk, ak, cv)
                    if cv and POL[cv][1] in plans and (j or not on('dev.plan.slot0')):
                        m = POL[cv][1]
                        mac.add(cv)
                        chk('dev.plan.unique', m not in pend)
                        pend.setdefault(m, []).append((o.a, o.v - f(0)))
                    elif not cv or not on('dev.out.nocov'):
                        loss[o.a] -= o.v - f(w.k if on('dev.pay.cap') else 0)

            for i, w in opened.items():
                p = P[i]
                w0 = s._open(p, w, effs[i], 'dev.eff')
                ak_ = [r[0] for r in w.rows]
                cov.add(ms[i])
                if i != lead:
                    chk('dev.row.consumer', not solo and p.open and all(t == -1 for _, t, _ in w.rows))
                chk('dev.own.keys', all(s.owns(a) and a not in foreign for a in ak_))
                chk('dev.own.distinct', len(set(ak_)) == len(ak_))
                if p.open:
                    chk('dev.own.lead', all(l == lead for *_, l in w.rows))
                chk('dev.own.nocov', not any(x.cov for x in w.ins))
                for x in w.ins:
                    if x.kind != 'D' and not x.cov and s.owns(x.ak) and x.ak not in foreign:
                        a, v = x.val()
                        loss[a] += v
                        with scope('free'):
                            ok.add(x.calc()[1])
                credit(p, w, w0)
            rows = opened[lead].rows if lead in opened else []
            for ak, t, l in rows:
                chk(
                    'dev.row.count',
                    t == sum(1 for i, w in opened.items() if i != lead for r in w.rows if r[0] == ak and r[1] == -1),
                )
            sx = set()
            if not solo or not on('dev.pay.solo'):
                mine = lambda py: py == lead or not on('dev.pay.payer')
                cov.add((sh, lead))
                for op, v, o, py in tx.tin:
                    if py == lead:
                        chk('dev.pay.allown', o in s.t and o not in foreign)
                        if o in s.t and o not in foreign:
                            loss[0] += v
                            sx.add(xsig(o, sh, op))
                for v, o, py in tx.tout:
                    if mine(py) and o in s.t:
                        loss[0] -= v
                for cm, a, py in tx.mints:
                    o = CMO.get(cm)
                    nk, ak, cv = KEYS.get(o and o.pk, (0, 0, 0))
                    if (
                        mine(py)
                        and nk in s.nks
                        and ak in s.aks
                        and (not cv or not on('dev.out.mintcov'))
                        and (o.rcm in s.rc or not on('dev.out.mintrcm'))
                        and (o.a == o.v == o.b == 0 or not on('dev.out.mintav'))
                    ):
                        loss[0] -= a
            ki = {x.kind for w in opened.values() for x in w.ins if not x.cov}
            chk('dev.direct', 'X' not in ki or 'R' in ki or bool(sx))
            done = {}
            while set(pend) - set(done):
                m = min(set(pend) - set(done))
                t, w = done[m] = plans[m]
                chk('dev.plan.one', len(t.parts) == 1)
                p = t.parts[0]
                chk('dev.plan.one', p.sum == EX and not (p.exp or p.solo))
                chk('dev.plan.X', not t.hasX())
                chk('dev.plan.pub', not any(p.pub.values()))
                chk('dev.plan.ports', not p.ports)
                x = t.stmts()[0]
                chk('dev.plan.msg', x.m == m)
                credit(p, w, s._open(p, w, t.ids()[1][0], 'dev.plan.eff'), True)
                cov.add(m)
                if not on('dev.plan.X'):
                    loss[0] -= sum(a for cm, a, _ in t.mints if CMO[cm].rcm in s.rc)
            for m, (t, w) in done.items():
                chk('dev.plan.value', [x.val() for x in w.ins if x.cov] == pend[m][:1])
                chk('dev.plan.balance', not net_of(t.parts[0], w) and all(0 <= o.v < V63 for o in w.outs))
                chk('dev.plan.dummy', all(x.cov or x.kind == 'D' for x in w.ins))
            sg = []
            ks = list(P[lead].kappas) if rows else []
            for ak, t, l in rows:
                k = ks.pop(0) if ks and t >= 0 else None
                if t >= 0 and s.owns(ak) and ak not in foreign:
                    sg.append((k, ms[lead]) if P[lead].exp else (secret(ak), rowmsg(ms[lead], ak)))
            if rows and P[lead].exp:
                chk('dev.kappa', [(r[0], k) in CERT for r, k in zip(rows, P[lead].kappas)] == [True] * len(rows))
            sg += sx
            SIGS.update(sg)
            s.cov |= cov
            s.mac |= mac
            s.ok |= ok
            key = (ms[lead] if solo else sh, 0 if solo else lead, frozenset(sg))
            o = s.shown.get(key)
            s.shown[key] = loss if o is None else Counter({a: min(o[a], loss[a]) for a in set(o) | set(loss)})
            return loss

    def blind(s, tx, ws):
        assert not s.honest
        SIGS.update(xsig(o, tx.ids()[3], op) for op, _, o, _ in tx.tin if o in s.t)
        for x, w in zip(tx.stmts(), ws):
            for ak, _, _ in (w.rows if w else []):
                if s.owns(ak):
                    SIGS.add((secret(ak), rowmsg(x.m, ak)))
            for k in x.p.kappas:
                if k in FREEK or any((a, k) in CERT for a in s.aks):
                    SIGS.add((k, x.m))


def notes(L, D=None, unspent=True):
    """Test view: appended notes with known opening. With D: those D recovers from its seed and the chain."""
    r = []
    for d, c, pos, mok, src in L.st.notes:
        i = NC.get((c, pos))
        if i is None:
            cm, mode, amt = CO.get(c, (None, 0, 0))
            o = CMO.get(cm)
            if o is None or o.pk not in KEYS:
                continue
            i = NC[c, pos] = In(*KEYS[o.pk], o.v % (1 << 64), o.a, o.rcm, mode, amt, pos, b=o.b)
            i.id = d
            with scope('free'):
                i.nf = slot(i.calc()[2], 0)[: Cfg.n]
        i = copy.copy(i)
        i.src = src
        i.spent = any(h >= L.st.ids[d] for h in L.st.nfs.get(i.nf, ()))
        if (
            D is None
            or D.owns(i.ak)
            and (
                not D.honest
                or i.nk in D.nks
                and (mok if i.mode == DED else i.rcm in D.rc and i.a == i.v == i.b == 0)
                and (not i.cv or i.cv in D.mac or not on('wallet.mac'))
            )
        ) and not (unspent and i.spent):
            r.append(i)
    return r


def tot(ns):
    s = Counter()
    for i in ns:
        a, v = i.val()
        if 0 < v < V63:
            s[a] += v
    return s


owed = lambda L: tot(notes(L))


def insolvent(L):
    return any(L.st.pool[a] < v for a, v in owed(L).items()) or any(v < 0 for v in L.st.pool.values()) or L.st.burn < 0


def supply(L):
    s = Counter(L.st.pool)
    s[0] += L.st.claimed + L.st.burn + sum(v for v, _ in L.st.utxo.values())
    return +s


def wealth(L, D):
    s = tot(notes(L, D))
    s[0] += sum(v for v, o in L.st.utxo.values() if o in D.t)
    return s


def stolen(L, D):  # spend or burn of a note that no approval pinned (covenant notes: see overloss)
    with scope('free'):
        if any(i.spent and i.val()[1] > 0 and i.id not in D.ok and not i.cv for i in notes(L, D, False)):
            return True
        return any(
            c in CO
            and CO[c][0] in CMO
            and KEYS.get(CMO[CO[c][0]].pk, (0, 0))[1] in D.aks
            and CMO[CO[c][0]].v
            and d not in D.ok
            for d in L.st.used
            for c in [DIR.get(d)]
        )


def overloss(L, D):  # real loss - sum of losses shown by executed approvals, gifts excluded
    x = Counter(D.w0)
    x.subtract(wealth(L, D))
    x.update(
        tot(
            i
            for i in notes(L, D, False)
            if i.src != 'issue' and i.src not in D.cov and (not i.cv or not on('wallet.covgift'))
        )
    )
    x[0] += sum(v for v, o, sr in L.st.touts if o in D.t and sr not in D.cov)
    for k, l in D.shown.items():
        if L.st.exe[k[0]]:
            x.subtract(l)
    return {a: v for a, v in x.items() if v > 0}


def mkpart(L, ins, outs, rows, k=0, j=0, anchor=None, rho=None, ports=(), theta=None, code=0, **kw):
    ins = sorted(ins, key=lambda i: i.kind == 'X')
    w = Wit(
        ins,
        [copy.copy(o) for o in outs],
        [r if isinstance(r, tuple) else (r, 0, 0) for r in rows],
        k,
        theta or rb(),
        rho,
        list(ports),
    )
    p = Part(
        sum=OPEN if rho is not None else PHI if code else EX,
        code=code,
        nd=sum(i.kind == 'X' for i in ins),
        sigma=len(ins),
        **kw,
    )
    p.ports = [(q.sign, q.p()) for q in ports]
    setlevel(p, w, j)
    setouts(p, w)
    reanchor(L, p, w, anchor)
    return p, w


def setouts(p, w, bnd=None):
    w0 = p.w0()
    for j, o in enumerate(w.outs):
        o.b = int(p.melt or bool(bnd))
        if o.b:
            o.rcm = bind(w.theta, w0, j)
    p.cms = [o.cm() for o in w.outs]
    p.memos = [memo(c, w0, j, p.melt or bnd) for j, c in enumerate(p.cms)]


def setlevel(p, w, j):
    p.j = j
    p.wj = down(E_of(w, p, [x.pin() for x in w.ins]), w.k if w.klen is None else w.klen, j)


def reanchor(L, p, w, a=None):
    p.anchor = L.h // Cfg.grid * Cfg.grid if a is None else a
    e = p.anchor // Cfg.EL
    w0 = p.w0()
    p.slots = [
        (
            slot(i.mk_override or dumkey(w.theta, w0, l), e)
            if i.kind == 'D'
            else i.calc()[1] if i.kind == 'X' else slot(i.calc()[2], e)
        )
        for l, i in enumerate(w.ins)
    ]


def proveall(L, tx, ws, setz=True, tamper=None, tag1=False):
    xs = tx.stmts([L.ctx(p.anchor) for p in tx.parts])
    r = []
    for p, w, x in zip(tx.parts, ws, xs):
        if p.exp and not tag1:
            p.sig = [sigma(k, x.m) for k in p.kappas]
        if w is None:
            continue
        if tamper:
            tamper(x)
        if p.open and setz:
            c = CODES[p.code]
            p.z = c.add(w.rho, c.phi(x.g, net_of(p, w)))
        s = prove(x, w, tag1)
        r.append((s, ('L', s.root)))
    return r


def cover(L, tx, sts, ctxs=None):
    """Upgrade rule ('sig') on every part whose signature is in the clear; strips sigma from the body."""
    r = []
    for p, x, g in zip(tx.parts, tx.stmts([(ctxs or L.ctx)(p.anchor) for p in tx.parts]), sts):
        if p.exp and p.sig is not None:
            s = aggregate(('sig', ('use', g[0]), x, p.sig), g[0].level + 1)
            p.sig = None
            g = (s, ('L', s.root))
        r.append(g)
    return r


def direct(t, p, w, j, cov=False):
    o = w.outs[j]
    return In(*KEYS[o.pk], o.v, o.a, o.rcm, DED, fee(p.base, p.j) if j == 0 else 0, NUL, 'X', cov, o.b, (pref(t, p), j))


class Mempool:
    """Policy: cheap checks first; bad cache keyed on proof; one entry per txid at the highest level; conflict replaced only by higher fee."""

    def __init__(s, L, minfee=100):
        s.L = L
        s.tx = {}
        s.bad = set()
        s.minfee = minfee
        s.verified = 0

    tf = staticmethod(lambda t: sum(fee(p.base, p.j) for p in t.parts))

    def add(s, t, stamps):
        txid = t.ids()[2]
        f = s.tf(t)
        key = tuple(x.proof for x, _ in stamps) + (t.wtxid(),)
        if f < s.minfee or key in s.bad:
            return False
        nf = {q[: Cfg.n] for p in t.parts for q in p.nslots()}
        con = [k for k, (o, _) in s.tx.items() if nf & {q[: Cfg.n] for p in o.parts for q in p.nslots()}]
        if con and f <= sum(s.tf(s.tx[k][0]) for k in con):
            return False
        s.verified += 1
        try:
            s.L.apply(Block([t], stamps), dry=True)
        except Reject:
            s.bad.add(key)
            return False
        for k in con:
            del s.tx[k]
        s.tx[txid] = (t, stamps)
        return True


# ---- wire format of one part (expiry in the tx header; memos and sigma excluded from counts; ext only if needed)
def vi(x):
    return u(x, 1) if x < 253 else b'\xfd' + u(x, 2)


def ser(p, h):
    e = (
        bool(p.ports)
        | bool(p.nd) << 1
        | any(p.pub.keys()) << 2
        | max(len(p.kappas) - p.exp, 0) << 3
        | (p.exp and not p.kappas) << 5
    )
    b = (
        u(p.flags()[0] | bool(e) << 7, 1)
        + vi(p.sigma)
        + vi(len(p.cms))
        + (u(e, 1) if e else b'')
        + (vi(p.nd) if p.nd else b'')
        + u(p.pub.get(0, 0), 8)
        + u(p.base, 2)
        + u(p.j, 1)
        + p.wj
        + u(h - p.anchor, 2)
        + u(len(p.memos[0]), 2)
        + b''.join(p.slots + p.cms + p.memos + p.kappas)
    )
    if p.open:
        b += u(p.z, CODES[p.code].size)
    if e & 4:
        b += p.pubb()[8:]
    if e & 1:
        b += vi(len(p.ports)) + b''.join(u(g > 0, 1) + q for g, q in p.ports)
    return b


size = lambda p: len(ser(p, p.anchor)) - sum(map(len, p.memos))


def de(b, h, expiry):
    o = [0]
    n = Cfg.n

    def t(k):
        x = b[o[0] : o[0] + k]
        o[0] += k
        if len(x) != k:
            raise Reject('short')
        return x

    I = lambda k, s=False: int.from_bytes(t(k), 'little', signed=s)

    def V():
        x = I(1)
        return I(2) if x == 253 else x

    f = I(1)
    sm = f >> 1 & 3
    p = Part(bool(f & 1), sm, (f >> 3 & 3) + 1 if sm else 0, bool(f & 32), bool(f & 64), expiry=expiry)
    p.sigma = V()
    w = V()
    e = I(1) if f >> 7 else 0
    p.nd = V() if e & 2 else 0
    if sm > 2 or p.nd > p.sigma or not w:
        raise Reject('flags')
    v = I(8, True)
    p.pub = {0: v} if v else {}
    p.base = I(2)
    p.j = I(1)
    p.wj = t(n)
    p.anchor = h - I(2)
    ml = I(2)
    p.slots = [t(n + Cfg.aux * (l < p.sigma - p.nd)) for l in range(p.sigma)]
    p.cms = [t(n) for _ in range(w)]
    p.memos = [t(ml) for _ in range(w)]
    p.kappas = [t(n) for _ in range((e >> 3 & 3) + 1 if p.exp and not e & 32 else 0)]
    if p.open:
        p.z = I(CODES[p.code].size)
    if e & 4:
        for _ in range(I(1)):
            a = I(n)
            p.pub[a] = I(8, True)
    if e & 1:
        p.ports = [(1 if I(1) else -1, t(n)) for _ in range(V())]
    if ser(p, h) != b:
        raise Reject('noncanonical')
    return p
