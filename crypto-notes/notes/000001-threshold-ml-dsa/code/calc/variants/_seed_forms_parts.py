"""Parts for seed_forms_inputs.py: values, the view of the adversary, ideal parts, and the steps of Table A in proofs/seed-forms.md.

A value is a tuple ("v", number, form). Parties compute on the number, and hashes and signatures read the number only.
The form says how the number depends on hidden draws. The judge of a play reads it to decide what the view of the adversary fixes.
"""
from itertools import combinations

from _inputs_kit import *


class Field:
    """The prime field of 2^61 - 1 elements."""
    size = 2 ** 61 - 1
    def add(k, a, b): return (a + b) % k.size
    def neg(k, a): return -a % k.size
    def mul(k, a, b): return a * b % k.size
    def inv(k, a): return pow(a, -1, k.size)


class Binary(Field):
    """GF(2^16), for plays that need characteristic 2."""
    size = 2 ** 16
    exp, log = [0] * 131070, [0] * 65536
    x = 1
    for i in range(65535):
        exp[i] = exp[i + 65535] = x
        log[x] = i
        x = x << 1 ^ (0x1100B if x & 0x8000 else 0)
    def add(k, a, b): return a ^ b
    def neg(k, a): return a
    def mul(k, a, b): return k.exp[k.log[a] + k.log[b]] if a and b else 0
    def inv(k, a): return k.exp[65535 - k.log[a]]


def isval(x): return isinstance(x, tuple) and len(x) == 3 and x[0] == "v"
def bare(x):
    """x with numbers in place of values."""
    if isval(x):
        return x[1]
    if isinstance(x, dict):
        return {bare(k): bare(v) for k, v in x.items()}
    return type(x)(bare(y) for y in x) if isinstance(x, (list, tuple, set, frozenset)) else x
def Hv(*a): return H(*bare(a))
def same(a, b): return bare(a) == bare(b)


class World(Net):
    """N places with the corrupt set C, one chain, and the ideal parts. has() serves rules that change how all parties form a name."""

    def __init__(w, seed=0, drop=(), K=None):
        super().__init__(seed, drop)
        w.K, w.vals, w.src, w.hashed, w.proofs, w.shared, w.once, w.final = K or Field(), [], {}, [], {}, {}, {}, []

    def has(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    # values
    def const(w, c): return ("v", c % w.K.size, ())
    def draw(w, key, *label):
        """The value that a key gives under a label. It is hidden while the key is."""
        at = (key, repr(plain(bare(label))))
        return ("v", int.from_bytes(flow(16, "draw", *at), "big") % w.K.size, ((w.src.setdefault(at, len(w.src)), 1),))
    def add(w, *xs):
        n, f = 0, {}
        for _, a, g in xs:
            n = w.K.add(n, a)
            for v, c in g:
                f[v] = w.K.add(f.get(v, 0), c)
        return ("v", n, tuple(sorted((v, c) for v, c in f.items() if c)))
    def times(w, c, x): return ("v", w.K.mul(c, x[1]), tuple((v, w.K.mul(c, a)) for v, a in x[2] if c))
    def sub(w, a, b): return w.add(a, w.times(w.K.neg(1), b))
    def power(w, x, l): return 1 if l == 0 else w.K.mul(x, w.power(x, l - 1))
    def poly(w, coef, x): return w.add(*[w.times(w.power(x, l), c) for l, c in enumerate(coef)])
    def read(w, pts, x):
        """The value at x of the polynomial through pts, a dict from points to values."""
        K, out = w.K, []
        for i, v in pts.items():
            c = 1
            for j in pts:
                if j != i:
                    c = K.mul(c, K.mul(K.add(x, K.neg(j)), K.inv(K.add(i, K.neg(j)))))
            out.append(w.times(c, v))
        return w.add(*out)
    def fits(w, pts, degree):
        base = dict(list(pts.items())[:degree + 1])
        return all(same(w.read(base, x), v) for x, v in pts.items())
    def decode(w, pts, degree, need):
        """Points of need places on one polynomial of this degree, or None. A search over subsets stands for the decoder."""
        return next((q for S in combinations(pts, need) for q in [{i: pts[i] for i in S}] if w.fits(q, degree)), None)
    def number(w, *a): return int.from_bytes(Hv(*a), "big") % w.K.size or 1
    def wellformed(w, x, count): return isinstance(x, (list, tuple)) and len(x) == count and all(isval(y) and 0 <= y[1] < w.K.size for y in x)

    # the view
    def key(w, *a):
        """A hash of values and byte strings, which the adversary knows once it knows all of them."""
        out, vals, keys = Hv(*a), [], []
        def walk(x):
            if isval(x): vals.append(x)
            elif isinstance(x, bytes): keys.append(x)
            elif isinstance(x, (list, tuple)): [walk(y) for y in x]
        walk(a)
        w.hashed.append((vals, keys, out))
        return out
    def show(w, x):
        if isval(x): w.vals.append(x)
        elif isinstance(x, bytes): w.known.add(x)
        elif isinstance(x, dict): w.show(list(x.keys()) + list(x.values()))
        elif isinstance(x, (list, tuple, set, frozenset)): [w.show(y) for y in x]
        return x
    def span(w):
        """Pivots of the shown forms on hidden draws, after all that follows has been added to the view."""
        K = w.K
        while True:
            known = w.close()
            hidden, piv = {v for (k, _), v in w.src.items() if k not in known}, {}
            def cut(form):
                r = {v: c for v, c in form if v in hidden}
                while r and max(r) in piv:
                    t, p = r[max(r)], piv[max(r)]
                    r = {v: c for v in r.keys() | p.keys() for c in [K.add(r.get(v, 0), K.neg(K.mul(t, p.get(v, 0))))] if c}
                return r
            for x in w.vals:
                if r := cut(x[2]):
                    i = K.inv(r[max(r)])
                    piv[max(r)] = {v: K.mul(c, i) for v, c in r.items()}
            new = [o for vals, keys, o in w.hashed if o not in known and all(k in known for k in keys) and not any(cut(x[2]) for x in vals)]
            if not new:
                return cut
            w.known.update(new)
    def knows(w, *xs):
        """True if the view fixes all these values and byte strings."""
        cut = w.span()
        def one(x):
            if isval(x): return not cut(x[2])
            if isinstance(x, bytes): return x in w.known
            return all(one(y) for y in (x.values() if isinstance(x, dict) else x)) if isinstance(x, (dict, list, tuple)) else True
        return one(xs)

    # ideal parts
    def sign(w, sk, *m): return super().sign(sk, *bare(m))
    def encaps(w, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in w.sks:
            w.rule((w.sks[ek], ct), coins)      # the holder of the key recovers the coins, as in FIPS 203
        return ct, ss
    def prove(w, who, relation, statement, witness):
        """A proof exists for a true statement only, and a cheater must know the witness."""
        if not relation(statement, witness) or who.corrupt and not w.knows(witness):
            return None
        token = who.fresh()
        w.proofs[token] = (relation.__name__, bare(statement))
        return token
    def proved(w, token, relation, statement): return w.proofs.get(token) == (relation.__name__, bare(statement))
    def share(w, name, dealer, f, count, values=None):
        """Premise (S). It gives the digest. ended(digest, place) gives the points, once the adversary lets the sharing end there."""
        k = dealer.fresh()
        coef = [[values[e] if values and l == 0 else w.draw(k, e, l) for l in range(f + 1)] for e in range(count)]
        w.shared[d := Hv("sharing", name, k)] = (name, coef, (dealer.dsc, dealer.i))
        return d
    def ended(w, digest, name, place):
        if digest not in w.shared or w.shared[digest][0] != name or w.has("S one digest") and w.once.setdefault(w.shared[digest][2], digest) != digest:
            return None
        return [w.poly(c, place) for c in w.shared[digest][1]]
    def link(w, a, b, msg): return w.show(msg) if a.corrupt or b.corrupt else msg      # private and authenticated: the receiver gets peer=a.i beside it
    def public(w, msg): return w.show(msg)


class Group:
    """One description with its places. Keys can be taken over from an earlier group, as a committee that serves two epochs does."""

    def __init__(g, w, cls, N, C, V=3, epoch=1, old=None, form=None):
        g.w, g.N, g.f, g.V, g.C = w, N, (N - 1) // 3, V, set(C)
        g.T, g.all = N - g.f, list(range(1, N + 1))
        g.good = [i for i in g.all if i not in g.C]
        g.p = {i: cls(w, i, i in g.C, old.p[i] if old else None) for i in g.all}
        desc = dict(epoch=epoch, form=form or cls.__name__, N=N, V=V, keys={i: (p.vk, p.ek) for i, p in g.p.items()})
        [p.describe(w.show(desc)) for p in g.p.values()]
        g.dsc = g.p[1].dsc

    def finalize(g, block, voters=None, slow=()):
        """A block is final with votes of T places. Cheaters vote for anything. The nodes of the places in slow lack this block for now, and report it."""
        if sum(i in g.C or bool(g.p[i].vote_list(**block)) for i in voters or g.all) < g.T:
            return False
        g.w.final.append((g.dsc, block))
        [p.see() if i not in slow else setattr(p, "behind", True) for i, p in g.p.items()]
        return True

    def bring(g, source, dealings):
        """Honest places fetch from this place what a proposed list names."""
        for p in (g.p[i] for i in g.good):
            for place, digest in dealings:
                if p.holds(place, digest) is None and (m := g.p[source].serve(kind="dealing", place=place, digest=digest)):
                    p.fetch(digest=digest, post=m)
                if m := g.p[source].serve(kind="acks", place=place, digest=digest):
                    p.see_acks(dealer=place, digest=digest, acks=m)

    def lead(g, offers, rounds=3):
        """Each honest leader in turn names a list, and cheaters cast no vote. offers(i) gives the dealings in the order in which they reach leader i."""
        for i in g.good * rounds:
            if L := g.p[i].propose(offers=offers(i)):
                g.bring(i, L)
                if g.finalize(dict(dealings=L), g.good):
                    return True
        return False

    def run(g, u, voters=None, kind="notarize"):
        """Votes of these places on view u. All that leaves is public. A certificate lets all places enter the next view."""
        votes = [v for i in voters or g.all for v in [g.w.public(g.p[i].cast(kind=kind, view=u, block=b"b"))] if v]
        [p.enter(votes=votes[:g.T]) for p in g.p.values()]
        return votes

    def fetch(g, kind, wanted):
        """Honest places fetch from honest places the posts that they lack. wanted holds pairs of place and digest."""
        for p in (g.p[i] for i in g.good):
            for place, digest in wanted:
                if (kind, place, digest) not in p.held:
                    next((p.fetch(digest=digest, post=m) for i in g.good for m in [g.p[i].serve(kind=kind, place=place, digest=digest)] if m), None)

    def seeds(g, *certs, reader=None):
        """The seeds that an honest reader takes from these certificates."""
        return {s for c in certs for s in [g.p[reader or g.good[0]].certificate(votes=c)] if s}


class Node(Party):
    """Table A. A form gives size(), dealing(place, body), field(view), passes(place, view, field) and opened(view, fields)."""

    def __init__(s, w, i, corrupt, old=None):
        super().__init__(w, i, corrupt)
        s.w, s.i, s.disk, s.mem = w, i, {}, {}
        (s.sk, s.vk), (s.dk, s.ek), s.secret = ((old.sk, old.vk), (old.dk, old.ek), old.secret) if old else (w.pair("sig"), w.pair("kem"), s.fresh())
        if corrupt:
            w.tell(s.sk, s.dk, s.secret)

    def describe(s, desc):
        s.desc, s.dsc, s.N, s.V, s.keys = desc, Hv("dsc", desc), desc["N"], desc["V"], desc["keys"]
        s.f = (s.N - 1) // 3
        s.T, s.D, s.lists, s.at, s.held, s.whole, s.behind = s.N - s.f, None, [], 0, {}, {}, False
        s.w.show(s.dsc)

    def tag(s): return s.dsc if s.w.has("A names dsc") else b""
    def restart(s): s.mem = {}
    def read_disk(s): s.w.show([s.sk, s.dk, s.secret, s.disk])      # a late read
    def signs(s, kind, *m): return s.w.sign(s.sk, kind, s.tag(), s.i, *m)
    def signed(s, place, sig, kind, *m): return place in s.keys and s.w.valid(s.keys[place][0], sig, kind, s.tag(), place, *m)
    def quorum(s, sigs, count, kind, *m, rule="distinct"):
        """sigs is a list of pairs of place and signature."""
        ok = [i for i, x in sigs if s.signed(i, x, kind, *m)]
        return len(set(ok) if s.keeps(rule) else ok) >= count

    def post(s, kind, make):
        """Makes a post once, stores it and sends it again as stored."""
        if not s.keeps("A stored post") or ("post", kind) not in s.disk:
            body = make()
            s.disk["post", kind] = dict(place=s.i, kind=kind, body=body, sig=s.signs(kind, body)) if body is not None else None
        return s.w.public(s.disk["post", kind])

    @step("place", "kind", "body", "sig")
    def take(s, place, kind, body, sig):
        s.need(A_post_signature=lambda: s.signed(place, sig, kind, body))
        out = s.took(place, kind, body)
        s.held[kind, place, Hv(body)] = body
        s.whole[kind, place, Hv(body)] = dict(place=place, kind=kind, body=body, sig=sig)
        return out

    @step("kind", "place", "digest")
    def serve(s, kind, place, digest):
        if kind in ("dealing", "acks") and (place, digest) not in (s.D or ()) and not ((place, digest) in s.disk.get("backed", ()) and s.keeps("A serve proposed")):
            return None
        if kind == "acks":
            return s.held.get((kind, place, digest)) if s.keeps("A serve acknowledgements") else None
        return s.whole.get((kind, place, digest)) if s.keeps("A serve") else None

    @step("offers")
    def propose(s, offers):
        """A leader names the first dealings that pass its own tests."""
        out = {}
        for d, x in offers:
            try:
                if d not in out and not s.size(len(out)) and s.holds(d, x) is not None and (not s.keeps("A leader tests") or s.dealing(d, s.holds(d, x))):
                    out[d] = x
            except Refused:
                pass
        s.disk.setdefault("backed", set()).update(out.items())
        return sorted(out.items())

    @step("digest", "post")
    def fetch(s, digest, post):
        s.need(A_fetch=Hv(post["body"]) == digest)
        return s.take(**post)

    def took(s, place, kind, body): return True
    def size(s, n): return n == s.f + 1
    def holds(s, place, digest): return s.held.get(("dealing", place, digest))

    @step("dealings")
    def vote_list(s, dealings):
        """dealings is a list of pairs of place and digest."""
        places = [d for d, _ in dealings]
        s.need(A_first_list=s.D is None, A_list_distinct=rising(places), A_list_size=s.size(len(places)), A_list_places=all(d in s.keys for d in places),
               A_list_held=lambda: all(s.holds(*d) is not None for d in dealings))
        if all(s.holds(*d) is None or s.dealing(d[0], s.holds(*d)) for d in dealings):
            s.disk.setdefault("backed", set()).update(map(tuple, dealings))
            return True

    def see(s):
        s.behind = False
        s.lists = [b["dealings"] for dsc, b in s.w.final if (dsc == s.dsc or not s.keeps("A list names dsc")) and "dealings" in b]
        if s.lists:
            s.D = s.lists[-1 if s.corrupt else 0]

    @step("votes")
    def enter(s, votes):
        if s.certificate(votes=votes) is not None:
            s.at = max(s.at, votes[0]["view"])

    @step("kind", "view", "block", "shown?", "other?")
    def cast(s, kind, view, block, shown=None, other=None):
        """Kind, view and block come from the engine. shown is a view, and other a list, final or not, that a message would have the field read."""
        s.need(E_all_final=not s.behind, E_no_early_vote=view <= s.at + 1, A_vote_kind=kind in ("notarize", "nullify"))
        if s.D is None and s.w.has("A no list") or view > s.V and s.w.has("A past V"):
            return s.vote(kind, view, block, None)
        final, s.D = s.D, s.D if other is None or s.keeps("A first list read" if other in s.lists else "A counted") else other
        try:
            field = s.D and s.field(view if s.keeps("A field view") or shown is None else shown)
        finally:
            s.D = final
        return None if field is None else s.vote(kind, view, block, field)

    def words(s, kind, view, block, field): return (kind, view if s.w.has("A vote names view") else 0, block, field if s.w.has("A vote signs field") else 0)
    def vote(s, kind, view, block, field): return dict(place=s.i, kind=kind, view=view, block=block, field=field, sig=s.signs("vote", *s.words(kind, view, block, field)))

    @step("votes")
    def certificate(s, votes):
        """Gives the seed, b"none" for a certificate of a view with no seed, or None."""
        v0, places = votes[0] if votes else dict(kind=0, view=0, block=0), [v["place"] for v in votes]
        s.need(E_all_final=not s.behind, A_quorum=len(votes) == s.T, A_signers_distinct=len(set(places)) == len(places),
               A_one_view=all((v["kind"], v["view"], v["block"]) == (v0["kind"], v0["view"], v0["block"]) for v in votes),
               A_vote_signature=lambda: all(s.signed(v["place"], v["sig"], "vote", *s.words(v["kind"], v["view"], v["block"], v["field"])) for v in votes))
        if v0["view"] > s.V and s.w.has("A past V") or votes and s.D is None:      # no seed, and with no list a certificate only under its rule
            return b"none" if (s.D or s.w.has("A no list")) and all(v["field"] is None for v in votes) else None
        got = [(v["place"], s.passes(v["place"], v["view"], v["field"])) for v in votes] if s.D and votes else [(0, None)]
        if any(x is None for _, x in got):
            return None
        values = s.opened(v0["view"], got)
        return None if values is None else s.w.key("seed", s.tag(), v0["view"], values)


def again(g, dealings, some):
    """A block with this list has the votes of the places in some and of the cheaters, and is proposed again. True if it then lacks T honest votes."""
    assert all(g.p[i].vote_list(dealings=dealings) for i in some)
    g.bring(some[0], dealings)
    return not g.finalize(dict(dealings=dealings), g.good)


def sizes(play, *a, **k):
    """The play among four and among seven, with cheaters at low and at high places."""
    return [lambda w, N=N, C=C: play(w, N, C, *a, **k) for N, C in ((4, {1}), (4, {4}), (7, {1, 2}), (7, {3, 7}))]
