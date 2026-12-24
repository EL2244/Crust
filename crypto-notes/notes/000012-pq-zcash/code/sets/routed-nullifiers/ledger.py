"""Entry format, relation, consensus state (with reorgs), builder, wallet."""

from tile import *
from schedule import Schedule
import copy


class Fmt:
    def __init__(s, idlen, Wi, Ki, K, bits, E, G, D, B, dtile, dblk, ddir=8, dglo=8, chunk=8, shard=1):
        s.__dict__.update(locals())
        del s.__dict__["s"]
        s.S = Schedule(Wi, Ki)
        assert len(bits) == s.S.W and sum(bits) % 8 == 0 and bits[-1] == 0
        s.llen = sum(bits) // 8
        s.depo = depth(E)

    def eid(s, mk, x):
        "id under which the note is filed in epoch x: one per era"
        return H(mk, ERA, x // s.S.P, b"", s.idlen)

    def bridged(s, e):
        return e % s.S.P >= s.S.P - s.B

    def elen(s, e):
        return s.idlen * (1 + s.bridged(e)) + s.llen

    def pub(s, mk, e):
        return s.enc(s.eid(mk, e), s.labels(mk, e)) + (s.eid(mk, e + s.S.P) if s.bridged(e) else b"")

    def key(s, mk, r, ids):
        "ids: era ids shared by the inner tiles of one cover (at most two)"
        j = r.a // s.S.P
        if not r.bits:
            return tkey(0, 0, s.eid(mk, r.a))
        if j not in ids:
            ids[j] = s.eid(mk, r.a)
        return tkey(s.label(mk, r.v, r.bits), r.bits, ids[j])

    def enc(s, ident, lab):
        x = 0
        for l, b in zip(lab, s.bits):
            x = x << b | l
        return ident + Bt(x, s.llen)

    def parse(s, raw):
        x = I(raw[s.idlen : s.idlen + s.llen])
        lab = []
        for b in s.bits[::-1]:
            lab.append(x & (1 << b) - 1)
            x >>= b
        return raw[: s.idlen], lab[::-1]

    def label(s, mk, v, bits):
        return I(H(mk, LBL, v, b"", 8)) >> (64 - bits) if bits else 0

    def labels(s, mk, e):
        "one compression per inner slot: slot j uses its node in A(e), or a pad tweak if the slot is idle (public wiring)"
        A = {n.slot: n.id for n in s.S.A(e)}
        return [
            s.label(mk, A[j], b) if j in A else I(H(mk, PAD, e << 4 | j, b"", 8)) >> (64 - b)
            for j, b in enumerate(s.bits)
        ]


Note = namedtuple("Note", "pk v rcm")


def cm_of(n):
    return H(n.rcm, CM, 0, n.pk + Bt(n.v, 8))


def ck_of(ctr, c, mk):
    return H(mk, CK, c, Bt(ctr, 8))


def lam_of(x, pos, mode=0, amt=0):
    "forest leaf, computed natively by consensus; mode 0 = output of a proof, with a public deduction amt; mode 1 = coinbase output, which carries no proof and has value amt"
    return H(x, LEAF, 0, Bt(mode, 1) + Bt(amt, 8) + Bt(pos, 8))


def mk_of(nk, n, lam):
    return H(nk, MK, 0, n.rcm + lam)


def dum(r):
    return H(r, DUM, 0, b"")


PB = 26  # pos = height << PB | index
LV = 3  # leaves per bottom block
# cur, glo, dir: roots of the current epoch, the past epochs and the cover list
Anchor = namedtuple("Anchor", "h hash e f cur glo dir")


def included(f, A, leaf, w):
    ht, i, other, sb, b, se, er, sg = w
    if not words(other, LV - 1) or not words([b, er], 2):
        return False
    o = list(other)
    o.insert(i % LV, leaf)
    ok = climb(BLK, hn(BLK, 0, b"".join(o)), i // LV, sb, f.dblk, f.dblk) == b
    x, j = divmod(ht, f.E)
    ok &= climb(EPO, b, j, se, f.depo, f.depo) == er
    if sg is None:
        return ok and er == A.cur
    return ok and climb(GLO, er, x, sg, f.dglo, f.dglo) == A.glo


def cover_leaf(recs):  # K compressions
    acc = bytes(32)
    for i, r in enumerate(recs):
        acc = H(acc, COV, i, r.enc())
    return acc


def note_fits(n):
    return words([n.pk, n.rcm], 2) and fits(n.v, 64)


def plain(v):
    "built from integers and bytes by lists and tuples, so that every reading of it agrees"
    return all(map(plain, v)) if type(v) in (list, tuple, Note, Rec) else v is None or type(v) in (int, bytes)


def input_fits(w):
    "every value of the witness that enters a hash has the width of its field"
    if w["mode"] not in ("spend", "ckpt", "dummy") or not all(plain(v) for k, v in w.items() if k != "mode"):
        return False
    ok = w["mode"] == "spend" or words([w["r"]], 1)
    if w["mode"] == "dummy":
        return ok
    ck = lambda c: len(c) == 2 and fits(c[0], 64) and fits(c[1], 52)
    ok &= note_fits(w["note"]) and words([w["nk"], w["auth"]], 2)
    ok &= fits(w["pos"], 64) and fits(w["mu"], 1) and fits(w["amt"], 64)
    ok &= not w["ck"] or ck(w["ck"]) and fits(w["ckpos"], 64)
    ok &= w["mode"] == "spend" or ck(w["new"])
    return ok and all(type(r) is Rec and r.fits() for r in w["cover"][1])


def rel_input(f, A, entry, w, prev, mut=()):
    """one input slot. Returns (ok, value, checkpoint leaf or None). Same compression count in every mode."""
    if not input_fits(w) and "fits" not in mut:
        return False, 0, None
    c0 = Ctr.n
    mode = w["mode"]
    ok = True
    val = 0
    out = None
    if mode != "dummy":
        n, nk, pos = w["note"], w["nk"], w["pos"]
        ok &= H(nk, PK, 0, w["auth"]) == n.pk
        cm = cm_of(n)
        leaf = lam_of(cm, pos, w["mu"], w["amt"])
        mk = mk_of(nk, n, leaf)
        p = (pos >> PB) // f.E
        ids = {}
        if w["ck"]:
            x, p = ck_of(*w["ck"], mk), w["ck"][1]
        if w["inc"] is None:
            ok &= bool(w["ck"]) and x == prev
        else:
            ok &= included(f, A, lam_of(x, w["ckpos"], int("ck_mode" in mut)) if w["ck"] else leaf, w["inc"])
        j, recs, sib, wits = w["cover"]
        if any(wits):
            ok &= len(recs) == f.K and climb(DIR, cover_leaf(recs), j, sib, f.ddir, f.ddir) == A.dir
        for r, x in zip(recs, wits):
            if x:
                ok &= r.a <= p and check_absent(r, f.key(mk, r, ids), x, f.dtile)
                p = max(p, r.b)
        ok &= len(ids) <= 2
        if mode == "spend":
            ok &= p >= A.f
            val = w["amt"] if w["mu"] else n.v - w["amt"]
        else:
            ok &= w["new"][1] <= p
            out = ck_of(*w["new"], mk)
    if mode != "spend":
        mk = dum(w["r"])
    ok &= entry == f.pub(mk, A.e)
    # A circuit has a fixed size: check that this slot made at most cost_input(f) hash calls, then charge it that many.
    full = cost_input(f)
    assert Ctr.n - c0 <= full
    Ctr.n = c0 + full
    return ok, val, out


# pk cm lam mk ck_in lam_ck ck_out dummy | inclusion | cover | labels and id | lookups | two shared ids, bridge
def cost_input(f):
    return 8 + (1 + f.dblk + f.depo + f.dglo) + (f.K + f.ddir) + (f.K + f.S.W) + f.K * (1 + f.dtile) + 3


def rel_tx(f, A, pub, wit, mut=()):
    "pub = (entries, outputs); an output is (string, deduction)"
    ins, outs = pub
    ok = plain(pub) and len(ins) == len(wit[0]) and len(outs) == len(wit[1])
    bal = 0
    prev = None
    cks = []
    for e, w in zip(ins, wit[0]):
        o, v, prev = rel_input(f, A, e, w, prev, mut)
        ok &= o
        bal += v
        cks.append(prev)
    for (o, amt), w in zip(outs, wit[1]):
        if isinstance(w, int):
            ok &= 0 <= w < len(cks) and cks[w] is not None and o == cks[w] and amt == 0
            Ctr.n += 1
            continue
        if not (note_fits(w) and fits(amt, 64)) and "fits" not in mut:
            return False
        ok &= o == cm_of(w) and amt <= w.v
        bal -= w.v
    return ok and bal == 0


def prove_tx(f, A, pub, wit, mut=()):
    return dict(h=A.h, pub=pub, pi=Ideal.prove("tx", rel_tx(f, A, pub, wit, mut), (A, pub)))


class Chain:
    "validator state plus an archive (self.ar) that validation never reads"

    def __init__(s, f):
        s.f = f
        s.t = -1
        s.hash = []
        s.F = []
        s.anch = {}
        s.win = {}
        s.open = {}
        s.streams = {}
        s.tiles = {}
        s.covers = []
        s.cset = set()
        s.brecs = []
        s.erecs = []
        s.dir = s.glo = None
        s.ar = dict(ent={}, leaves=[], outs=[], amt={}, bt=[], et={}, tile={})
        s.block([], [])

    def fr(s, h):
        h -= s.f.D
        return s.F[h] if h >= 0 else 0

    def closeh(s, x):
        return (x + 1) * s.f.E - 1 + s.f.G

    def marks(s, e, x):
        "window index: (inserted, looked up) for the adjacent-era rule"
        f = s.f
        j = e // f.S.P
        return [((0, j, x[: f.idlen]), (1, j, x[: f.idlen]))] + (
            [((1, j + 1, x[-f.idlen :]), (0, j + 1, x[-f.idlen :]))] if f.bridged(e) else []
        )

    def conflict(s, e, ident, lab):
        for e2, l2 in s.win.get(ident, []):
            if e // s.f.S.P != e2 // s.f.S.P:
                continue
            A2 = {n.id for n in s.f.S.A(e2)}
            if all(lab[n.slot] == l2[n.slot] for n in s.f.S.A(e) if n.id in A2):
                return True

    def chunks(s, x, ent):
        c = s.f.chunk
        out = []
        for j in range(0, len(ent), c):
            g = ent[j : j + c]
            raw = b"".join(g)
            out.append((x, chain(Bt(x, 16) + Bt(len(g), 16), STR, raw), raw))
        return out

    def lane(s, F, t, unit):
        act = [
            r
            for r in s.tiles.values()
            if t > s.closeh(s.f.S.node(r.v).b - 1) and r.b <= F and (not unit or r.v == s.f.S.unit(r.a).id)
        ]
        out = []
        p = F
        while p > 0:
            r = min((r for r in act if r.a < p <= r.b), key=lambda r: (r.a, -r.b, r.v))
            out.append(r)
            p = r.a
        return out[::-1]

    def block(s, txs, certs, nonce=b"", public=()):
        "public: coinbase outputs (string, value). Returns the accepted items; anything invalid is left out"
        f = s.f
        t = s.t + 1
        F = s.F[-1] if s.F else 0
        leaves = []
        acc = []
        low = s.fr(t - f.G)
        s.win = {k: w for k, v in s.win.items() if (w := [y for y in v if y[0] >= low])}
        for c in certs:
            r = c["rec"]
            n = f.S.node(r.v) if r.v > 0 else None
            if (
                not n
                or n.id != r.v
                or not n.a <= r.a < r.b <= n.b
                or t <= s.closeh(r.b - 1)
                or (r.v, r.a, r.b) in s.tiles
            ):
                continue
            if not check_cert(c, n.slot, f.bits[n.slot], s.hash[s.closeh(r.b - 1)], s.streams, f.shard):
                continue
            s.tiles[r.v, r.a, r.b] = r
            acc.append(c)
        while (f.S.unit(F).id, F, F + 1) in s.tiles:
            F += 1
        for tx in txs:
            h = tx["h"]
            if not t - f.G <= h < t or h < 0 or not Ideal.verify("tx", (s.anch[h], tx["pub"]), tx["pi"]):
                continue
            e = h // f.E
            ent = list(tx["pub"][0])
            add = []
            for x in ent:
                i, l = f.parse(x)
                if s.conflict(e, i, l) or any(s.win.get(q) for _, q in s.marks(e, x)):
                    break
                for k in [i] + [p for p, _ in s.marks(e, x)]:
                    s.win.setdefault(k, []).append((e, l))
                    add.append(k)
            else:
                s.open.setdefault(e, []).extend(ent)
                acc.append(tx)
                leaves += tx["pub"][1]
                continue
            for i in add:
                s.win[i].pop()
        s.t = t
        s.F.append(F)
        bh = RO(s.hash[-1:], [x.get("pub") or x["rec"] for x in acc], [x.get("h") for x in acc], nonce, public)
        s.hash.append(bh)
        x = (t + 1 - f.G) // f.E - 1
        if x >= 0 and s.closeh(x) == t:
            ent = s.open.pop(x, [])
            s.ar["ent"][x] = ent
            s.streams[x] = (RO([(d, len(r) // f.elen(x)) for _, d, r in s.chunks(x, ent)]), len(ent))
        outs = [y for y, _ in [*leaves, *public]]
        ma = [(0, a) for _, a in leaves] + [(1, a) for _, a in public]
        leaves = [lam_of(y, t << PB | i, *ma[i]) for i, y in enumerate(outs)]
        s.ar["amt"].update({(t, i): x for i, x in enumerate(ma)})
        nl = max(1, -(-len(leaves) // LV))
        L = up(BLK, [hn(BLK, 0, b"".join(leaves[LV * j : LV * j + LV])) for j in range(nl)], f.dblk)
        s.ar["leaves"].append(leaves)
        s.ar["outs"].append(outs)
        s.ar["bt"].append((L[-1][0], L))
        if t % f.E == 0:
            if t:
                s.erecs.append(s.cur[0])
                s.ar["et"][t // f.E - 1] = s.cur
            s.brecs = []
            s.glo = s.tree(GLO, s.erecs, f.dglo)
        s.brecs.append(L[-1][0])
        s.cur = s.tree(EPO, s.brecs, f.depo)
        n0 = len(s.covers)
        for unit in (True, False):
            ln = s.lane(F, t, unit)
            for j in range(max(1, len(ln) - f.K + 1)):
                c = tuple((ln[j : j + f.K] + [NULL] * f.K)[: f.K])
                if c not in s.cset:
                    s.cset.add(c)
                    s.covers.append(c)
        if len(s.covers) > n0:
            s.dir = s.tree(DIR, [cover_leaf(c) for c in s.covers], f.ddir)
        s.anch[t] = Anchor(t, bh, t // f.E, max(s.fr(t), t // f.E // f.S.P * f.S.P - f.B), s.cur[0], s.glo[0], s.dir[0])
        s.anch.pop(t - f.G - 1, None)
        return acc

    def tree(s, dom, recs, d):
        L = up(dom, recs or [pad(dom, 0)], d)
        return L[-1][0], L

    def fork(s):
        return copy.deepcopy(s, {id(s.f): s.f})

    # ---- untrusted services over the archive ----
    def build(s, v, a, b, tamper=None):
        f = s.f
        n = f.S.node(v)
        ent = [x for e in range(a, b) for x in s.ar["ent"][e]]
        it = [(l[n.slot], i) for i, l in map(f.parse, ent)]
        t = Tile(v, a, b, f.bits[n.slot], s.hash[s.closeh(b - 1)], it, tamper)
        if not tamper:
            s.ar["tile"][v, a, b] = t
        return make_cert(t, n.slot, [c for e in range(a, b) for c in s.chunks(e, s.ar["ent"][e])], f, f.shard)

    def due(s, whole=True):
        out = []
        for v in range(1, s.t // s.f.E + 2):
            if s.closeh(v - 1) <= s.t:
                for n in {s.f.S.unit(v - 1), s.f.S.node(v) if whole else s.f.S.unit(v - 1)}:
                    if (n.id, n.a, v) not in s.tiles:
                        out.append(s.build(n.id, n.a, v))
        return out

    def find(s, leaf):
        for ht, l in enumerate(s.ar["outs"]):
            if leaf in l:
                return ht, l.index(leaf)

    def incl(s, ht, i):
        "witness against the tip anchor"
        b, L = s.ar["bt"][ht]
        l = s.ar["leaves"][ht] + [bytes(32)] * LV
        x, j = divmod(ht, s.f.E)
        er, EL = s.cur if x == s.t // s.f.E else s.ar["et"][x]
        return (
            ht,
            i,
            [l[y] for y in range(i - i % LV, i - i % LV + LV) if y != i],
            path(L, i // LV),
            b,
            path(EL, j),
            er,
            path(s.glo[1], x) if x < len(s.erecs) else None,
        )


class Wallet:
    def __init__(s, f):
        s.f = f
        s.nk, s.auth = os.urandom(32), os.urandom(32)
        s.pk = H(s.nk, PK, 0, s.auth)
        s.Q = {}
        s.log = []

    def note(s, v):
        return Note(s.pk, v, os.urandom(32))

    def dummy(s, e):
        r = os.urandom(32)
        return s.f.pub(dum(r), e), dict(mode="dummy", r=r)

    def plan(s, ch, p, goal):
        "cover and slots that reach goal with fewest lookups, else reach furthest"
        best = (p, 0, 0, [])
        for j, c in enumerate(ch.covers):
            q = p
            use = []
            for i, r in enumerate(c):
                if r.a <= q < min(r.b, goal):
                    use.append(i)
                    q = r.b
            if (min(q, goal), -len(use)) > (min(best[0], goal), -best[1]):
                best = (q, len(use), j, use)
        return best

    def inputs(s, ch, n, ck=None, final="spend", where=None, slots=99):
        "chain of input slots ending in a spend (or a checkpoint); None if the note is spent or the local rule forbids"
        f = s.f
        A = ch.anch[ch.t]
        cm = cm_of(n)
        at = where or ch.find(cm)
        pos = at[0] << PB | at[1]
        mu, amt = ch.ar["amt"].get(at, (0, 0))
        mk = mk_of(s.nk, n, lam_of(cm, pos, mu, amt))
        Q = s.Q.setdefault(mk, set())
        shown = {x.id for x in f.S.A(A.e)} | ({(A.e // f.S.P + 2) * f.S.P} if f.bridged(A.e) else set())
        if final == "spend" and Q & shown:
            return None
        p = ck[1] if ck else at[0] // f.E
        at2 = ch.find(ck_of(*ck, mk)) if ck else at
        inc = ch.incl(*at2)
        res = []
        while True:
            q, _, j, use = s.plan(ch, p, A.f)
            wits = [None] * f.K
            for i in use:
                r = ch.covers[j][i]
                k = f.key(mk, r, {})
                pb = r.bits or f.bits[-2] + 1
                l = k >> KB - pb
                Q.add(r.v)
                s.log.append((r.v, l))
                resp = ch.ar["tile"][r.v, r.a, r.b].serve(l, pb)
                wits[i] = client_open(r, l, pb, resp, k)
                if wits[i] is None:
                    return None
            w = dict(
                note=n,
                nk=s.nk,
                auth=s.auth,
                pos=pos,
                mu=mu,
                amt=amt,
                ck=ck,
                ckpos=at2[0] << PB | at2[1],
                mk=mk,
                inc=inc,
                cover=(j, ch.covers[j], path(ch.dir[1], j), wits),
            )
            if q >= A.f and final == "spend":
                return res + [(f.pub(mk, A.e), dict(w, mode="spend"))]
            new = (ch.t, q)
            e, d = s.dummy(A.e)
            res.append((e, dict(w, mode="ckpt", new=new, r=d["r"])))
            if q >= A.f or len(res) == slots:
                return res
            if q == p:
                return None  # required frontier not certified yet
            ck, inc, p = new, None, q
