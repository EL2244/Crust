"""Tables C and D of proofs/seed-forms.md: dealings opened one by one, dealers in turn, publicly verifiable dealing, the table of proved share hashes and the summed key."""
from math import comb

from _seed_forms_parts import *

EMPTY = "empty"


def form(ok):
    if not ok:
        raise Refused("form")      # counts and lengths, as the general rule asks


def lay(w, pads, f):
    """The polynomial through the pads of all places but the f highest, and corrections for these."""
    low = dict(list(pads.items())[:len(pads) - f])
    return [w.sub(w.read(low, j), pads[j]) for j in list(pads)[len(pads) - f:]]


class Filed(Node):
    """A fetched post is filed under the digest that was asked."""
    @step("digest", "post")
    def fetch(s, digest, post):
        s.need(A_fetch=Hv(post["body"]) == digest)
        if s.take(**post):
            s.held[post["kind"], post["place"], digest] = post["body"]
            return True

    def body(s, d, g):
        form(s.holds(d, g) is not None)      # a step that reads a value which the party does not hold
        return s.holds(d, g)


class Opened(Filed):
    def dealers(s, view): return s.D
    def key_of(s, u): return s.w.F(s.secret, "field", s.tag(), s.i, u if s.w.has("C field names view") else 0)
    def pad(s, key, i, d, t, u): return s.w.draw(key, "pad", s.tag(), i, d if s.w.has("C pad names dealer") else 0, t if s.w.has("C pad names try") else 0, u)
    def commit(s, i, d, t, u, x): return Hv("commit", s.tag(), i, d, t, u, x)
    def views(s): return range(1, s.V + 1)

    @step("peer", "t", "place?")
    def answer(s, peer, t, place=None):
        d = peer if s.keeps("C link place") or place is None else place
        s.need(C_try_range=t in (1, 2), C_before_list=s.D is None)
        pads = [s.pad(s.key_of(u), s.i, d, t, u) for u in s.views()]
        coms = [s.commit(s.i, d, t, u, x) for u, x in zip(s.views(), pads)]
        return dict(pads=pads, coms=coms, receipt=s.signs("receipt", d, t, coms))

    @step("peer", "t", "pads", "receipt", "coms?")
    def take_answer(s, peer, t, pads, receipt, coms=None):
        form(s.w.wellformed(pads, s.V))
        if s.keeps("C forms commitments") or coms is None:
            coms = [s.commit(peer, s.i, t, u, x) for u, x in zip(s.views(), pads)]
        s.need(C_receipt=lambda: s.signed(peer, receipt, "receipt", s.i, t, coms))
        s.mem.setdefault(t, {})[peer] = (pads, coms, receipt)
        return True

    @step("t")
    def deal(s, t):
        if ("dealt", t) in s.disk and s.keeps("A stored post"):
            return s.w.public(s.disk["dealt", t])
        got = dict(sorted(s.mem.pop(t, {}).items()))
        s.need(C_answers=len(got) >= s.T)
        body = dict(t=t, places=list(got), coms=[c for _, c, _ in got.values()], receipts=[r for *_, r in got.values()],
                    cor=[lay(s.w, {i: a[0][u] for i, a in got.items()}, s.f) for u in range(s.V)])
        if not s.keeps("C erase"):
            s.disk["pads", t] = [a[0] for a in got.values()]
        s.disk["dealt", t] = s.wrap(body)
        return s.w.public(s.disk["dealt", t])

    def wrap(s, body, place=None): return dict(place=place or s.i, kind="dealing", body=body, sig=s.signs("dealing", body))

    def dealing(s, d, b):
        n = len(b["places"])
        form(len(b["coms"]) == len(b["receipts"]) == n > s.f and all(len(c) == s.V for c in b["coms"]) and len(b["cor"]) == s.V and all(s.w.wellformed(c, s.f) for c in b["cor"]))
        s.need(C_list_size=n >= s.T, C_list_distinct=rising(b["places"]),
               C_receipts=lambda: all(s.signed(i, r, "receipt", d, b["t"], c) for i, c, r in zip(b["places"], b["coms"], b["receipts"])))
        return True

    def field(s, view): return s.key_of(view)

    def passes(s, place, view, field):
        form(isinstance(field, bytes) and len(field) == 32)
        for d, g in s.dealers(view):
            b = s.body(d, g)
            s.need(C_field_opens=lambda: all(c[view - 1] == s.commit(place, d, b["t"], view, s.pad(field, place, d, b["t"], view)) for i, c in zip(b["places"], b["coms"]) if i == place))
        return field

    def opened(s, view, got):
        out = []
        for d, g in s.dealers(view):
            b = s.body(d, g)
            n = len(b["places"])
            cor = dict(zip(b["places"][n - s.f:], b["cor"][view - 1]))
            off = lambda i: cor.get(i, s.w.const(0))
            pts = {i: s.w.add(s.pad(k, i, d, b["t"], view), off(i)) for i, k in got if i in b["places"]}
            if len(pts) < n - s.f:
                return None
            pts = dict(list(pts.items())[:n - s.f])
            ok = not s.keeps("C recheck") or all(c[view - 1] == s.commit(i, d, b["t"], view, s.w.sub(s.w.read(pts, i), off(i))) for i, c in zip(b["places"], b["coms"]))
            out.append(s.w.read(pts, 0) if ok else EMPTY)
        return out


class Turns(Opened):
    """Dealers in turn, with m = f. A post holds all views, and those of the turns of its dealer count. w.prior is the seed of the first order, and old is this party in the epoch before."""
    named = source = None
    def __init__(s, w, i, corrupt, old=None):
        super().__init__(w, i, corrupt, old)
        s.old = old
    def size(s, n): return n >= s.T
    def expected(s): return s.old.disk.get("full" if s.keeps("C order full window") else "first", s.old.source) if s.old else s.w.prior
    def turn(s, seed, u): return sorted(s.keys, key=lambda i: Hv("turn", s.tag(), seed, u, i))[:s.f]
    def order(s, u):
        if s.named and not s.w.has("C order"):
            return s.named
        return s.turn(s.source if s.source and (s.corrupt or s.keeps("C order from block")) else s.expected(), u)
    def dealers(s, view): return [x for x in s.D if x[0] in s.order(view)]

    @step("dealings", "seed", "order?")
    def vote_list(s, dealings, seed, order=None):
        s.need(C_order_seed=seed == s.expected())
        return Node.vote_list(s, dealings=dealings)

    def see(s):
        super().see()
        s.named, s.source = next(((b.get("order"), b["seed"]) for dsc, b in s.w.final if dsc == s.dsc and "dealings" in b), (None, None))

    def start(s, view): return next((a for a in range(view, 0, -1) if len({d for u in range(a, view + 1) for d, _ in s.dealers(u)}) > s.f), 1)

    @step("view", "certs", "earlier?")
    def window(s, view, certs, earlier=None):
        """The seed of a view, from certificates of the views of its window. earlier holds seeds of the views before, as a message would bring them."""
        views = [c[0]["view"] for c in certs]
        form(s.D is not None and bool(certs) and views == list(range(views[0], view + 1)))
        s.need(C_window=views[0] == s.start(view))
        parts = [s.certificate(votes=c) for c in certs]
        if earlier and not s.keeps("C window certificates"):
            parts = earlier + parts[-1:]
        if None in parts or b"none" in parts:
            return None
        seed = s.w.key("window", s.tag(), view, parts)
        full = next((v for v in s.views() if len({d for u in range(1, v + 1) for d, _ in s.dealers(u)}) > s.f), None)
        s.disk.update({k: seed for k, v in (("first", 1), ("full", full)) if v == view})
        return seed


def ask(g, d, who, t=1, lie=None):
    """Dealer d asks these places. lie changes the answer of a cheater."""
    for i in who:
        a = g.p[i].answer(peer=d, t=t)
        if a:
            a = g.w.link(g.p[i], g.p[d], lie(g.p[i], a) if lie and i in g.C else a)
            g.p[d].take_answer(peer=i, t=t, **a)


def spread(g, post): return [p.take(**post) for p in g.p.values()] and (post["place"], Hv(post["body"]))
def counted(g, honest=1): return sorted(sorted(g.C)[:g.f + 1 - honest] + g.good[:honest])      # f + 1 dealers with so many honest ones


def dealt(w, N, C, dealers=None, who=None, lie=None, cls=Opened, **k):
    w.tell(b"")
    g = Group(w, cls, N, C, **k)
    D = []
    for d in dealers(g) if dealers else counted(g):
        ask(g, d, who(g, d) if who else g.all, lie=lie)
        if post := g.p[d].deal(t=1):
            D.append(spread(g, post))
    return g, D


def values(g, u):
    """The values that the fields of all places open. The judge reads them, and no party does."""
    r = g.p[g.good[0]]
    return r.opened(u, [(i, p.field(u)) for i, p in g.p.items()])


def known(g, u): return (v := values(g, u)) is not None and g.w.knows(v)
def few(g, u, skip=()): return g.run(u, [i for i in g.good if i not in skip][-g.f:])      # f honest votes, which must leave the seed shut


def calm(w, N, C, start, late=False):
    g = start(w, N, C, late)
    for u in range(1, g.V + 1):
        if known(g, u) or not late and few(g, u) and known(g, u):
            return False
        votes = g.run(u)
        [p.restart() for p in g.p.values()]
        if len(votes) != N or len(g.seeds(votes[:g.T], votes[-g.T:], votes[::2] + votes[1::2][:g.T - len(votes[::2])])) != 1 or not known(g, u):
            return False
    return True


def start_c(w, N, C, late):
    g, D = dealt(w, N, C, who=(lambda g, d: [i for i in g.all if i not in [j for j in g.good if j != d][:g.f]]) if late else None)
    assert g.finalize(dict(dealings=D))
    return g


def c_known(w, N, C, how):
    """The seed of view 1 is known with no vote, or at f honest votes."""
    wrong = lambda p, a: dict(a, pads=[w.add(x, w.const(1)) for x in a["pads"]])
    g, D = dealt(w, N, C, lie=wrong if how == "miss" else None, dealers=(lambda g: sorted(g.C)) if how == "short" else None,
                 who=(lambda g, d: sorted(g.C | {d}) if d not in g.C else g.all) if how == "answers" else None)
    h, c = g.good[0], g.p[min(C)]
    if how == "place":
        [w.show(g.p[i].answer(peer=c.i, t=1, place=h)) for i in g.good]
    if how in ("again", "try"):      # the dealer restarts, and a second list of T places follows
        t = 1 if how == "again" else 2
        g.p[h].restart(), ask(g, h, sorted(g.C | set(g.good[:g.f + 1])), t), g.p[h].deal(t=t)
    if how == "forged":      # the post of the honest dealer with other corrections
        b = g.p[h].deal(t=1)["body"]
        D = sorted([x for x in D if x[0] != h] + [spread(g, c.wrap(dict(b, cor=[[w.add(x, w.const(1)) for x in r] for r in b["cor"]]), h))])
    if not g.finalize(dict(dealings=D)):
        return False
    if how in ("kept", "ask"):      # one late read of the honest dealer
        g.p[h].read_disk()
        [w.show(g.p[i].answer(peer=h, t=1)) for i in g.good if how == "ask"]
    if how in ("again", "try"):
        few(g, 1)
    if how == "view":
        return bool(g.run(1)) and known(g, 2)
    return known(g, 1)


def c_split(w, N, C, how):
    """Two seeds for view 1, from a false field or from points of a cheater that miss one polynomial."""
    g, D = dealt(w, N, C)
    c = g.p[min(C)]
    if how == "points":
        b = c.disk["dealt", 1]["body"]
        D = sorted([x for x in D if x[0] != c.i] + [spread(g, c.wrap(dict(b, cor=[[w.add(x, w.const(1)) for x in r] for r in b["cor"]])))])
    g.finalize(dict(dealings=D))
    votes = g.run(1)
    other = votes[-g.T:] if how == "points" else [c.vote("notarize", 1, b"b", c.fresh())] + [v for v in votes if v["place"] != c.i][:g.T - 1]
    return len(g.seeds(votes[:g.T], other)) == 2


def c_stall(w, N, C, how):
    """No list becomes final, or the honest places alone open no seed."""
    junk = lambda p, a: dict(a, receipt=p.fresh())
    g, D = dealt(w, N, C, lie=junk if how == "receipt" else None, dealers=(lambda g: g.good[:g.f + 1]) if how == "receipt" else None)
    if how == "receipt":
        return len(D) == g.f + 1 and not g.finalize(dict(dealings=D), g.good)
    c = g.p[min(C)]
    b = c.disk["dealt", 1]["body"]
    if how == "junk":
        b = dict(b, coms=[[c.fresh() for _ in r] for r in b["coms"]])
    else:      # the list holds cheaters twice in place of f honest places, or it is short
        keep = sorted(g.good[:g.f + 1 if how == "repeat" else 1] + sorted(C) * (2 if how == "repeat" else 1))
        b = dict(b, places=keep, **{k: [b[k][i - 1] for i in keep] for k in ("coms", "receipts")})
    D = sorted([x for x in D if x[0] != c.i] + [spread(g, c.wrap(b))])
    return g.finalize(dict(dealings=D)) and not g.seeds(g.run(1, g.good))


def c_tries(w, N, C):
    """A cheater asks for pads under many tries."""
    g, D = dealt(w, N, C)
    [ask(g, c, g.good, t) for c in C for t in range(2, 6)]
    return g.finalize(dict(dealings=D)) and few(g, 1) and known(g, 1)


def turned(w, N, C, dealers=None, want=None):
    """A seed of the epoch before under which view 1 has an honest dealer, or want holds."""
    g, D = dealt(w, N, C, cls=Turns, dealers=dealers or (lambda g: g.all))
    for k in range(999):
        w.prior = w.show(Hv("prior", k))
        if want(g) if want else set(g.p[g.good[0]].order(1)) - C:
            return g, D


def turns(w, N, C, how):
    """A corrupt leader leaves out the honest dealers of view 1 and knows its seed. Or it names the order or lists cheaters only and knows all seeds, where more than f honest places hold turns, so that no list of T leaves them all out."""
    g, D = turned(w, N, C, want=None if how == "aim" else lambda g: len(left(g, w.prior)) > g.f)
    out = set(g.p[g.good[0]].order(1)) - C
    block = {"order": dict(dealings=D, order=sorted(C)), "short": dict(dealings=[x for x in D if x[0] in C]), "aim": dict(dealings=[x for x in D if x[0] not in out])}[how]
    return g.finalize(dict(block, seed=w.prior)) and all(known(g, u) for u in ([1] if how == "aim" else g.p[1].views()))


def left(k, seed): return {d for u in k.p[1].views() for d in k.p[1].turn(seed, u)} - k.C      # honest dealers of an epoch under this seed
def emptied(k, E, seed): return len(out := left(k, seed)) <= k.f and k.finalize(dict(dealings=[x for x in E if x[0] not in out], seed=seed)) and all(known(k, u) for u in k.p[1].views())
def lived(g, who):
    """All views of an epoch run among these places, which form the seed of each window."""
    certs = [g.run(u, who)[:g.T] for u in g.p[1].views()]
    [g.p[i].window(view=u, certs=certs[g.p[i].start(u) - 1:u]) for i in who for u in g.p[i].views() if i not in g.C]


def chosen(w, N, C):
    """A corrupt leader names a seed under which f honest places hold all honest turns, and leaves them out. Posts name no seed here, as if dealers and the places that answer them dropped the test too."""
    g, D = turned(w, N, C, want=lambda g: len(left(g, w.prior)) > g.f)
    return emptied(g, D, next(x for t in range(9999) for x in [Hv("chosen", t)] if len(left(g, x)) <= g.f))


def ground(w, N, C):
    """The network leaves out the honest dealers of view 1, and a corrupt dealer sets its seed through the pad of a cheater, until the next order suits. The pad of a cheater at one of the f highest places moves only a correction, and the search then fails."""
    wide = lambda g: set(g.p[1].turn(w.prior, 1)) & C and len({d for u in (1, 2, 3) for d in g.p[1].turn(w.prior, u)} - (set(g.p[1].turn(w.prior, 1)) - C)) > g.f
    g, D = turned(w, N, C, want=wide)
    r = g.p[g.good[0]]
    D = [x for x in D if x[0] in C or x[0] not in r.order(1)]
    k, E = dealt(w, N, C, cls=Turns, dealers=lambda g: g.all, epoch=2, old=g, V=5)
    c, z = g.p[min(set(r.order(1)) & C)], g.p[min(C)]
    base = c.disk["dealt", 1]["body"]
    at = base["places"].index(z.i)
    for _ in range(6000):
        key = z.fresh()
        pads = {d: {i: g.p[i].pad(key if (d, i) == (c.i, z.i) else g.p[i].key_of(1), i, d, 1, 1) for i in g.all} for d in r.order(1) if d in C}      # corrupt dealers hold these pads
        guess = Hv("window", r.tag(), 1, [Hv("seed", r.tag(), 1, [w.read(dict(list(pads[d].items())[:N - g.f]), 0) for d in sorted(pads)])])
        if len(left(k, guess)) <= g.f:
            break
    coms = [[c.commit(z.i, c.i, 1, 1, pads[c.i][z.i])] + x[1:] if n == at else x for n, x in enumerate(base["coms"])]
    b = dict(base, coms=coms, receipts=[z.signs("receipt", c.i, 1, coms[at]) if n == at else x for n, x in enumerate(base["receipts"])], cor=[lay(w, pads[c.i], g.f)] + base["cor"][1:])
    assert g.finalize(dict(dealings=sorted([x for x in D if x[0] != c.i] + [spread(g, c.wrap(b))]), seed=w.prior), g.good)
    lived(g, g.good)
    return emptied(k, E, k.p[g.good[0]].expected())


def asleep(w, N, C):
    """f honest places sleep through an epoch, and hold its final blocks only. In the next epoch they read another order."""
    g, D = turned(w, N, C, want=lambda g: len({d for u in (1, 2, 3) for d in g.p[1].turn(w.prior, u)}) > g.f)
    near, far = sorted(C) + g.good[:g.f + 1], g.good[g.f + 1:]
    assert g.finalize(dict(dealings=D, seed=w.prior), near)
    lived(g, near)
    k, E = dealt(w, N, C, cls=Turns, dealers=lambda g: g.all, epoch=2, old=g)
    assert k.finalize(dict(dealings=E, seed=k.p[g.good[0]].expected()), near)
    return any(len(k.seeds(v) | k.seeds(v, reader=far[0])) == 2 for u in k.p[1].views() for v in [k.run(u, k.good)])


def rushed(w, N, C, cls, how):
    """A cheater gives each honest leader first a post that others lack, or one that fails. Or a list with a post that f places lack is proposed again."""
    g = group(w, cls, N, C)
    c, deal = g.p[min(C)], lambda d: [ask(g, d, g.all), g.p[d].deal(t=1)][1] if cls is Opened else g.p[d].deal()
    if how == "again":
        posts, some = [deal(d) for d in counted(g)], g.good[:g.f + 1]
        [g.p[i].take(**p) for p in posts for i in (some if p["place"] == c.i else g.all)]
        return again(g, sorted((p["place"], Hv(p["body"])) for p in posts), some)
    hon, b = [spread(g, deal(d)) for d in g.good], deal(c.i)["body"]
    def offers(i):
        x = w.const(int.from_bytes(c.fresh(4), "big"))
        m = c.deal() if cls is Tabled else c.wrap(dict(b, cor=[[w.add(y, x) for y in r] for r in b["cor"]], **(dict(receipts=[c.fresh() for _ in b["receipts"]]) if how == "fails" else {})))
        g.p[i].take(**m)
        return [(c.i, Hv(m["body"]))] + hon
    return not g.lead(offers)


def windows(w, N, C, how):
    """All views run, beside silent cheaters if how is calm. A reader gets windows of two lengths, or other seeds for the views before."""
    wide = lambda g: len({d for u in (2, 3) for d in g.p[g.good[0]].order(u)} - (C if how == "calm" else set())) > g.f
    g, D = turned(w, N, C, (lambda g: g.good) if how == "calm" else None, wide)
    assert g.finalize(dict(dealings=D, seed=w.prior), g.good)
    r, certs = g.p[g.good[0]], []
    for u in r.views():
        if how == "calm" and r.dealers(u) and known(g, u):
            return False
        certs.append(g.run(u, g.good)[:g.T])
    a = r.start(3) - 1
    one = r.window(view=3, certs=certs[a:])
    if how == "calm":
        return a == 1 and bool(one) and {p.window(view=3, certs=certs[a:]) for p in map(g.p.get, g.good)} == {one}
    two = r.window(view=3, certs=certs) if how == "length" else r.window(view=3, certs=certs[a:], earlier=[g.p[min(C)].fresh() for _ in certs[a:-1]])
    return bool(one and two) and one != two


def chances(N=25, f=8): return tuple(comb(2 * f, m) / comb(N, m) for m in (2, 8))      # each dealer of a view is corrupt or off the list
def aimed(): return sum(bool(p(World(i))) for i, p in enumerate(sizes(turns, "aim")))      # the catch, under all rules


def few_answers(w, N, C):
    """The network brings f + 1 answers first, in each try. No list becomes final."""
    w.tell(b"")
    g, D = Group(w, Opened, N, C), []
    for d, t in ((d, t) for d in g.good for t in (1, 2)):
        ask(g, d, g.good[:g.f + 1], t), g.p[d].deal(t=t), ask(g, d, g.good, t)
        D += [spread(g, post) for post in [g.p[d].deal(t=t)] if post]
    return not any(g.finalize(dict(dealings=list(S)), g.good) for S in combinations(sorted(D), g.f + 1) if rising([d for d, _ in S]))


def c_epoch(w, N, C):
    """The fields of the epoch before serve again."""
    g, D = dealt(w, N, C)
    g.finalize(dict(dealings=D)), g.run(1)
    k, E = dealt(w, N, C, epoch=2, old=g)
    return k.finalize(dict(dealings=E)) and known(k, 1)


def held_back(w, N, C, cls, how):
    """A cheater gives its post to f + 1 honest places only. The others fetch it from honest places, or get another signed post from the cheater."""
    g = group(w, cls, N, C)
    c, some, rest = g.p[min(C)], sorted(C) + g.good[:g.f + 1], g.good[g.f + 1:]
    posts = [[ask(g, d, g.all), g.p[d].deal(t=1)][1] for d in counted(g)] if cls is Opened else mixed(g)
    [g.p[i].take(**p) for p in posts for i in (some if p["place"] == c.i else g.all)]
    D = sorted((p["place"], Hv(p["body"])) for p in posts)
    assert g.finalize(dict(dealings=D), some)
    if how == "other":
        b = c.disk["dealt", 1]["body"]
        [g.p[i].fetch(digest=dict(D)[c.i], post=c.wrap(dict(b, cor=[[w.add(x, w.const(1)) for x in r] for r in b["cor"]]))) for i in rest]
    g.fetch("dealing", D)
    if cls is Tabled:
        [p.take(**t) for i in g.good for t in [g.p[i].make_table()] if t for p in g.p.values()]
    votes = g.run(1, g.good)
    if how == "other":
        return len(g.seeds(votes) | g.seeds(votes, reader=rest[0])) == 2
    return len(g.run(2, g.good)) < g.T


def table_back(w, N, C, early=False):
    """Cheaters show their tables to f + 1 honest places and notarize view 1 with them, while the others have nullified it. With early, the others got these tables before the list was final."""
    g = group(w, Tabled, N, C)
    some, rest = g.good[:g.f + 1], g.good[g.f + 1:]
    D = sorted(spread(g, p) for p in mixed(g))
    T = {c: g.p[c].make_table(D) for c in C if early}
    [g.p[j].take(**t) for t in T.values() for j in rest]
    assert g.finalize(dict(dealings=D))
    [g.p[j].take(**t) for i, q in g.p.items() for t in [T.get(i) or q.make_table()] for j in (sorted(C) + some if i in C else g.all)]
    cert = [g.p[i].cast(kind="notarize", view=1, block=b"b") for i in sorted(C) + some]
    [g.p[i].cast(kind="nullify", view=1, block=b"") for i in rest]
    g.fetch("table", g.p[some[0]].forward(votes=cert))
    [g.p[i].enter(votes=cert) for i in g.good]
    return len(g.run(2, g.good)) < g.T


class Sealed(Filed):
    """What the forms of Table D share: encapsulations to listed keys, and a proof on a statement that the tester forms."""
    def views(s): return range(1, s.V + 1)
    def who(s, d): return d if s.w.has("D names in hashes") else 0
    def listed(s): return {i: k[1] for i, k in s.keys.items()}
    def statement(s, d, keys, degree, body): return (s.tag(), d if s.w.has("D proof names dealer") else 0, keys, degree, body)

    def relation(s):
        def dealing(st, wit):
            tag, d, keys, degree, body = st
            return tag == s.tag() and d in (0, wit["d"]) and same(body, s.build(wit["d"], keys, degree, dict(wit, odd={}) if s.w.has("D dealing coins") else wit)[0])
        return dealing

    @step("keys?", "degree?", "matrix?", "place?", "odd?")
    def deal(s, keys=None, degree=None, matrix=None, place=None, odd=()):
        """Keys and matrix are copies in a message. Degree, place and odd (places whose ciphertext comes from no stock encapsulation) serve cheaters only."""
        d = place if s.corrupt and place else s.i
        keys = s.listed() if s.keeps("D deal keys") or keys is None else keys
        degree = degree if s.corrupt and degree is not None else 2 * s.f
        form(all(len(k) == 32 for k in keys.values()))      # Encaps makes the input check
        one = s.fresh()
        wit = dict(d=d, coins={j: s.fresh() if s.corrupt or s.keeps("D coins for each place") else one for j in keys}, seed=s.fresh(), odd={j: (s.fresh(), s.fresh()) for j in odd if s.corrupt}, matrix=s.matrix(matrix if not s.keeps("D matrix") else None))
        body, secrets = s.build(d, keys, degree, wit)
        if not s.keeps("D erase"):
            s.disk["kept"] = list(wit["coins"].values())
        vars(s.w).setdefault("truth", {})[Hv(body["ct"])] = secrets      # for the judge only
        return s.w.public(s.wrap(dict(data=body, keys=keys, degree=degree, proof=s.w.prove(s, s.relation(), s.statement(d, keys, degree, body), wit)), d))

    def matrix(s, given=None): return None
    def wrap(s, body, place=None): return dict(place=place or s.i, kind="dealing", body=body, sig=s.signs("dealing", body))

    def dealing(s, d, b):
        keys, degree = s.listed() if s.keeps("D listed keys") else b["keys"], 2 * s.f if s.keeps("D degree") else b["degree"]
        s.need(D_all_places=sorted(b["data"]["ct"]) == sorted(s.keys))
        keys = {j: k for j, k in keys.items() if j in b["data"]["ct"]}
        s.need(D_proof=lambda: s.w.proved(b["proof"], s.relation(), s.statement(d, keys, degree, b["data"])))
        return True

    def encaps(s, ek, coins):
        ct, K = s.w.encaps(ek, coins)
        vars(s.w).setdefault("coins", {})[ek, ct] = coins      # what the holder of the key recovers
        return ct, K

    def shared_key(s, d, g):
        ct = s.holds(d, g)["data"]["ct"].get(s.i)
        return ct and s.w.decaps(s.dk, ct)


class Public(Sealed):
    def depth(s, u): return u if s.w.has("D direction") else s.V + 1 - u
    def down(s, x, d, j, k): return s.w.key("link", s.tag(), s.who(d), j if s.w.has("D links name voter") else 0, k if s.w.has("D links name position") else 0, x)
    def chain(s, K, d, j):
        out = [s.w.key("top", s.tag(), s.who(d), j if s.w.has("D links name voter") else 0, K)]
        for k in range(s.V, 0, -1):
            out.insert(0, s.down(out[0], d, j, k))
        return out      # out[k] lies k hashes above the anchor out[0]
    def pad(s, link, d, j, u): return s.w.draw(link if s.w.has("A labels") else s.down(link, d, j, s.depth(u)), "pad", s.tag(), s.who(d), j, u)      # with one label, the pad is the next link

    def build(s, d, keys, degree, wit):
        w, enc = s.w, {j: wit.get("odd", {}).get(j) or s.encaps(k, wit["coins"][j]) for j, k in sorted(keys.items())}
        ch = {j: s.chain(K, d, j) for j, (_, K) in enc.items()}
        pads = [{j: s.pad(c[s.depth(u)], d, j, u) for j, c in ch.items()} for u in s.views()]
        vals = [w.read(dict(list(p.items())[:degree + 1]), 0) for p in pads]
        return dict(ct={j: c for j, (c, _) in enc.items()}, anchor={j: c[0] for j, c in ch.items()}, cor=[lay(w, p, len(p) - degree - 1) for p in pads], **s.parts(d, vals, wit)), vals

    def parts(s, d, vals, wit): return {}

    @step("posts?")
    def count(s, posts=None):
        """The posts of final blocks, in their order. posts is a copy in a message."""
        D = []
        if s.keeps("D count final") or posts is None:
            posts = [p for dsc, b in s.w.final if dsc == s.dsc for p in b.get("posts", ())]
        posts = [s.whole.get(("dealing", p["place"], p["digest"])) if "digest" in p else p for p in posts]
        form(all(posts))      # it refuses a step that reads a post which it does not hold
        for p in posts:
            if len(D) < s.f + s.keeps("D count size") and s.take(**p) and s.test(place=p["place"], body=p["body"]) and not (s.keeps("D count distinct") and p["place"] in dict(D)):
                D.append((p["place"], Hv(p["body"])))
        s.D = D if len(D) == s.f + s.keeps("D count size") else None

    @step("posts")
    def vote_posts(s, posts):
        """A vote for a block that holds dealings. An entry with a digest names a post that the block does not hold."""
        s.need(D_block_whole=not any("digest" in p for p in posts))
        posts = [s.whole.get(("dealing", p["place"], p["digest"])) if "digest" in p else p for p in posts]
        s.need(D_block_tests=lambda: all(p and s.take(**p) and s.test(place=p["place"], body=p["body"]) for p in posts))
        return all(posts)

    @step("place", "body")
    def test(s, place, body): return s.dealing(place, body)

    def field(s, view):
        keys = [s.shared_key(d, g) for d, g in s.D]
        links = [K and s.chain(K, d, s.i) for K, (d, g) in zip(keys, s.D)]
        ok = all(c and c[0] == s.holds(d, g)["data"]["anchor"][s.i] for c, (d, g) in zip(links, s.D))
        return [c[s.depth(view)] for c in links] if ok else None

    def reaches(s, x, d, j, k, anchors):
        for p in range(k, 0, -1):
            x = s.down(x, d, j, p)
        return x in anchors

    def passes(s, place, view, field):
        form(isinstance(field, list) and len(field) == len(s.D) and all(isinstance(x, bytes) and len(x) == 32 for x in field))
        out = []
        for (d, g), x in zip(s.D, field):
            b = s.holds(d, g)["data"]
            ends = [(d, place, b)] if s.keeps("D own anchor") else [(e, j, s.holds(e, h)["data"]) for e, h in s.D for j in s.keys]
            counts = [s.depth(view)] if s.keeps("D count of hashes") else range(1, s.V + 1)
            s.need(D_anchor=lambda: any(s.reaches(x, e, j, k, [a["anchor"].get(j)]) for e, j, a in ends for k in counts))
            top = sorted(b["ct"])[len(b["ct"]) - len(b["cor"][view - 1]):]
            out.append(s.w.add(s.pad(x, d, place, view), dict(zip(top, b["cor"][view - 1])).get(place, s.w.const(0))))
        return out

    def opened(s, view, got):
        vals = [s.w.read({i: x[k] for i, x in got}, 0) for k in range(len(s.D))]
        return vals if s.w.has("A seed hashes the list") else [s.w.add(*vals)]


class Tabled(Sealed):
    def mask(s, K, d, j, u): return s.w.draw(K, "mask", s.tag(), s.who(d), j, u if s.w.has("D mask names view") else 0)
    def hashed(s, j, u, x): return Hv("share", s.tag(), j if s.w.has("D share hash names place") else 0, u, x)

    def build(s, d, keys, degree, wit):
        w, enc = s.w, {j: wit.get("odd", {}).get(j) or s.encaps(k, wit["coins"][j]) for j, k in sorted(keys.items())}
        coef = [[w.draw(wit["seed"], u, l) for l in range(degree + 1)] for u in s.views()]
        return dict(ct={j: c for j, (c, _) in enc.items()}, masked={j: [w.add(w.poly(c, j), s.mask(K, d, j, u)) for u, c in zip(s.views(), coef)] for j, (_, K) in enc.items()}), [c[0] for c in coef]

    def under(s, D, j, keys, u): return s.w.add(*[s.w.sub(s.holds(d, g)["data"]["masked"][j][u - 1], s.mask(K, d, j, u)) for (d, g), K in zip(D, keys)])
    def cts(s, D, j): return [s.holds(d, g)["data"]["ct"][j] for d, g in D] if all(s.holds(d, g) and j in s.holds(d, g)["data"]["ct"] for d, g in D) else None
    def share(s, D, j, dk, u): return s.cts(D, j) and s.under(D, j, [s.w.decaps(dk, ct) for ct in s.cts(D, j)], u)

    def about(s, D, j, hashes): return (s.tag(), D, (j, s.keys[j][1]) if s.w.has("D table names signer") else 0, hashes)
    def tabled(s):
        def table(st, wit):
            j, cts = wit["j"], s.cts(st[1], wit["j"])
            if s.w.has("D table coins"):
                pairs = [s.w.encaps(wit["ek"], m) for m in wit["coins"]]
                ok, keys = [ct for ct, _ in pairs] == cts, [K for _, K in pairs]
            else:      # a decapsulation key that holds the listed key, whose secret part nothing binds
                ok, keys = True, [s.w.decaps(wit["dk"], ct) for ct in cts]
            return ok and st[2] in (0, (j, wit["ek"])) and st[3] == [s.hashed(j, u, s.under(st[1], j, keys, u)) for u in s.views()]
        return table

    def make_table(s, D=None, dk=None):
        D, dk = D if s.corrupt and D else s.D, dk if s.corrupt and dk else s.dk
        if s.share(D, s.i, dk, 1) is None:
            return None
        hashes = [s.hashed(s.i, u, s.share(D, s.i, dk, u)) for u in s.views()]
        wit = dict(j=s.i, ek=s.ek, dk=dk, coins=[s.w.coins.get((flow(32, "kem", dk), ct)) or s.fresh() for ct in s.cts(D, s.i)])
        body = dict(hashes=hashes, D=D, proof=s.w.prove(s, s.tabled(), s.about(D, s.i, hashes), wit))
        return s.w.public(dict(place=s.i, kind="table", body=body, sig=s.signs("table", body)))

    @step("votes")
    def forward(s, votes):
        """The digest of a table for each voter of a certificate."""
        return [(v["place"], s.disk["digest", v["place"]]) for v in votes] if s.keeps("A names tables") else []

    def took(s, place, kind, body):
        if kind == "table":
            form(s.D is not None and len(body["hashes"]) == s.V)
            s.need(D_table_proof=lambda: s.w.proved(body["proof"], s.tabled(), s.about(s.D if s.keeps("D table on D") else body["D"], place, body["hashes"])))
            s.disk.setdefault(("tables", place), []).append(body["hashes"])
            s.disk.setdefault(("digest", place), Hv(body))
        return True

    def field(s, view): return s.share(s.D, s.i, s.dk, view)

    def passes(s, place, view, field):
        form(s.w.wellformed([field], 1))
        tables = s.disk.get(("tables", place), [])
        s.need(D_wait_for_table=bool(tables))
        at = [view] if s.keeps("D place in the table") else s.views()
        s.need(D_share_hash=lambda: not tables or any(t[u - 1] == s.hashed(place, u, field) for t in tables for u in at))
        return field

    def opened(s, view, got): return [s.w.read(dict(got), 0)]


class Summed(Public):
    """A public part is ("t", a number, the form of its secret). It adds, and it shows its secret only under a matrix with a trapdoor."""
    def matrix(s, given=None): return given or s.w.number("matrix", s.tag())
    def short(s, d, u, value): return s.w.draw(s.w.key("short", s.tag(), s.who(d), u, value), "s")
    def image(s, a, x):
        if a in getattr(s.w, "doors", ()):
            s.w.show(x)
        return ("t", s.w.K.mul(a, x[1]), x[2])
    def parts(s, d, vals, wit): return dict(part=[s.image(wit["matrix"], s.short(d, u, v)) for u, v in zip(s.views(), vals)], matrix=wit["matrix"])
    def total(s, ts): return ("t",) + s.w.add(*[("v",) + t[1:] for t in ts])[1:]
    def statement(s, d, keys, degree, body): return super().statement(d, keys, degree, body if s.w.has("D part in the proof") else dict(body, part=0))

    def relation(s):
        def dealing(st, wit):
            made = s.build(wit["d"], st[2], st[3], dict(wit, odd={}) if s.w.has("D dealing coins") else wit)[0]
            return st[0] == s.tag() and st[1] in (0, wit["d"]) and same(st[4], made if st[4]["part"] else dict(made, part=0))
        return dealing

    def dealing(s, d, b):
        s.need(D_matrix_tested=b["data"]["matrix"] == s.matrix())
        return super().dealing(d, b)

    def ad(s, label): return label if s.w.has("D label") else b""

    @step("view", "message", "label", "key?")
    def seal(s, view, message, label, key=None):
        s.need(D_target_ahead=s.at + 1 < view <= s.V)
        parts = [s.holds(d, g)["data"] for d, g in s.D]
        t, a = s.total([b["part"][view - 1] for b in parts]) if s.keeps("D key formed") or key is None else key, parts[0]["matrix"]
        secret = ("v", s.w.K.mul(t[1], s.w.K.inv(a)), t[2])      # the ideal KEM: the holder of the secret of t reads the message
        coins = s.fresh() if s.keeps("D fresh coins") else s.w.show(bytes(32))
        k = s.w.key("sealed", s.tag(), view, secret, ct := Hv("ct", coins))
        s.w.rule((coins,), k), s.w.rule((k,), message)
        return dict(view=view, label=label, ct=ct, masked=int.from_bytes(xor(k, message), "big"), tag=Hv("tag", k, s.ad(label), message))

    @step("view", "label", "ct", "masked", "tag", "votes", "secret?")
    def unseal(s, view, label, ct, masked, tag, votes, secret=None):
        if s.keeps("D secret formed") or secret is None:
            s.need(D_open_view=all(v["view"] == view for v in votes))
            if s.certificate(votes=votes) in (None, b"none"):
                return None
            got = [(v["place"], s.passes(v["place"], v["view"], v["field"])) for v in votes]
            secret = s.w.add(*[s.short(d, view, s.w.read({i: x[k] for i, x in got}, 0)) for k, (d, _) in enumerate(s.D)])
        k = Hv("sealed", s.tag(), view, secret, ct)
        m = xor(k, masked.to_bytes(32, "big"))
        return m if Hv("tag", k, s.ad(label), m) == tag else "refuse"


class Registry(Party):
    @step("ek")
    def register(s, ek):
        s.need(A_key_check=len(ek) == 32)
        return True


def group(w, cls, N, C, bad=None, **k):
    """bad is a key that the lowest cheater tries to list."""
    w.tell(b"")
    def make(w, i, c, old):
        p = cls(w, i, c, old)
        p.ek = bad if i == min(C) and bad and Registry(w, "chain").register(ek=bad) else p.ek
        return p
    return Group(w, make, N, C, form=cls.__name__, **k)


def settle(g, posts):
    """The posts enter the chain in this order, or a block names them. Tables follow."""
    posts = [p for p in posts if p]
    if isinstance(g.p[1], Public):
        g.w.final.append((g.dsc, dict(posts=posts)))
        [p.count() for p in g.p.values()]
        for c in g.C:
            g.p[c].D = [g.p[c].take(**p) for p in posts] and g.p[g.good[0]].D
        return g.p[g.good[0]].D is not None
    if not g.finalize(dict(dealings=sorted(spread(g, p) for p in posts))):
        return False
    [p.take(**t) for q in g.p.values() for t in [q.make_table()] if t for p in g.p.values()]
    return True


def true_values(g, u):
    """What the counted dealers dealt for view u, as the seed reads it. A copy carries the values of its source."""
    r = g.p[g.good[0]]
    vals = [g.w.truth[Hv(r.holds(d, h)["data"]["ct"])][u - 1] for d, h in r.D]
    return vals if isinstance(r, Public) and g.w.has("A seed hashes the list") else [g.w.add(*vals)]


def seen(g, u): return g.w.knows(true_values(g, u))
def deals(g, who, **k): return [g.p[d].deal(**k) for d in who]
def mixed(g): return deals(g, sorted(g.C) + g.good[:1])      # f cheaters come first, and one honest dealer counts
def copy(g):
    """One honest dealing, its copy under the name of a cheater, and dealings of the other cheaters."""
    c, post = sorted(g.C), g.p[g.good[0]].deal()
    return [post, g.w.public(g.p[c[0]].wrap(post["body"]))] + deals(g, c[1:])
def strange(g): return {j: k if j in g.C else g.w.pair("kem")[1] for j, k in g.p[1].listed().items()}


def calm_d(w, N, C, cls, K=None):
    w.K = K or w.K
    g = group(w, cls, N, C)
    if not settle(g, mixed(g)):
        return False
    m = g.p[g.good[0]].fresh()
    box = cls is Summed and w.show(g.p[g.good[0]].seal(view=3, message=m, label=b"sender"))
    for u in g.p[1].views():
        if seen(g, u) or few(g, u) and seen(g, u) or w.knows(m):
            return False
        votes = g.run(u)
        want = Hv("seed", g.p[1].tag(), u, true_values(g, u))
        if len(votes) != N or g.seeds(votes[:g.T], votes[-g.T:]) != {want} or not seen(g, u):
            return False
        [p.restart() for p in g.p.values()]
    return not box or {g.p[i].unseal(**box, votes=v) for i in g.good for v in (votes[:g.T], votes[-g.T:])} == {m}


def d_known(w, N, C, cls, how):
    """The seed of a view is known with no vote on it, or at f honest votes."""
    w.K = Binary() if how == "copy" else w.K
    g = group(w, cls, N, C)
    c, h = g.p[min(C)], g.good[0]
    if how == "epoch":
        old = mixed(g)
        settle(g, old), g.run(1)
        g = group(w, cls, N, C, epoch=2, old=g)
    if how == "twin":      # a cheater lists the key of an honest place as its own; it gives up its own point, so it can at most regain it
        g = group(w, cls, N, C, bad=g.p[h].ek, epoch=2, old=g)
    first = {"many": lambda: deals(g, [c.i] * (g.f + 1)) + deals(g, g.good[:g.f]), "few": lambda: mixed(g), "copy": lambda: copy(g) + deals(g, g.good[1:2]), "epoch": lambda: deals(g, sorted(C)) + old[-1:] + deals(g, g.good[1:2]),
             "forged": lambda: deals(g, sorted(C)) + [c.deal(place=h)] + deals(g, g.good[1:2]), "short": lambda: deals(g, sorted(C))}.get(how, lambda: mixed(g))()
    if not settle(g, first if cls is not Tabled else first[:g.f + 1]):
        return False
    if how == "kept":
        g.p[h].read_disk()
    if how in ("direction", "position", "mask"):
        return bool(g.run(1)) and seen(g, 2)
    if how == "ahead":
        few(g, 1), g.run(2, g.good[:1])
    if how == "twin":
        g.run(1, g.good[:g.f])
    if how == "copy":      # judged on what the fields of the honest places open
        r, fields = g.p[h], {i: g.p[i].field(1) for i in g.good}
        return None not in fields.values() and w.knows(r.opened(1, [(i, r.passes(i, 1, x)) for i, x in fields.items()]))
    return seen(g, 1)


def d_split(w, N, C, cls, how):
    """Two seeds for view 2."""
    g = group(w, cls, N, C)
    c, h = g.p[min(C)], g.good[0]
    posts = copy(g) if how == "copy" else [c.deal(degree=N - 1)] + deals(g, sorted(C)[1:] + [h]) if how == "degree" else mixed(g)
    if how == "cor":
        b = posts[0]["body"]
        posts[0] = c.wrap(dict(b, data=dict(b["data"], cor=[[w.add(x, w.const(1)) for x in r] for r in b["data"]["cor"]])))
    if not settle(g, posts):
        return False
    one, two = g.run(1), g.run(2)
    if len(two) < N or how in ("copy", "degree", "cor"):
        return len(g.seeds(two[:g.T], two[-g.T:])) == 2
    of, junk = lambda votes, i: next(v["field"] for v in votes if v["place"] == i), w.const(7)
    send = lambda b: [p.take(place=c.i, kind="table", body=b, sig=c.signs("table", b)) for p in g.p.values()]
    if how == "table":
        send(dict(hashes=[c.hashed(c.i, u, junk) for u in c.views()], D=c.D, proof=c.fresh()))
    if how == "list":      # a true table on dealings of its own
        D = [spread(g, c.deal())]
        send(c.make_table(D)["body"])
        junk = c.share(D, c.i, c.dk, 2)
    if how == "reject":      # another secret part and another seed of rejection, beside the listed key
        z = c.fresh()
        send(c.make_table(dk=z)["body"])
        junk = c.share(c.D, c.i, z, 2)
    if how == "theirs":
        send(next(b for (k, j, _), b in c.held.items() if (k, j) == ("table", h)))
    if how == "none":
        [p.disk.pop(("tables", c.i)) for p in g.p.values()]      # the table of the cheater has not come
    own = of(two, c.i)
    field = {"view": lambda: of(one, c.i), "voter": lambda: of(two, h), "theirs": lambda: of(two, h), "dealer": lambda: own[::-1], "link": lambda: [c.fresh() for _ in own]}.get(how, lambda: junk)()
    rest = [v for v in two if v["place"] != c.i]
    return len(g.seeds(rest[:g.T], [c.vote("notarize", 2, b"b", field)] + rest[:g.T - 1])) == 2


def d_stall(w, N, C, how):
    """No list of dealings stands, or the honest places alone open no seed."""
    g = group(w, Public, N, C, bad=b"malformed" if how == "malformed" else None)
    c, out = g.p[min(C)], g.good[-g.f:]
    if how in ("malformed", "keys"):
        return not settle(g, deals(g, g.good, **(dict(keys=strange(g)) if how == "keys" else {})))
    first = copy(g) if how == "copy" else [c.deal(keys={j: k for j, k in c.listed().items() if j not in out} if how == "omit" else strange(g))] + deals(g, sorted(C)[1:] + g.good[:1])
    return settle(g, first + deals(g, g.good[1:3])) and not g.seeds(g.run(1, g.good))


def odd(w, N, C, cls):
    """A counted cheater gives f honest places ciphertexts that they cannot open. Cheaters fall silent."""
    g = group(w, cls, N, C)
    posts = [g.p[min(C)].deal(odd=g.good[-g.f:])] + deals(g, sorted(C)[1:] + g.good[:1])
    return settle(g, posts + deals(g, g.good[1:2]) * (cls is not Tabled)) and not g.seeds(g.run(1, g.good))


def blocks(w, N, C):
    """A corrupt leader proposes a block that holds a post that fails. An honest block follows."""
    g = group(w, Public, N, C)
    for posts in ([dict(g.p[min(C)].deal(), sig=bytes(32))], deals(g, g.good)):
        if len(C) + sum(bool(g.p[i].vote_posts(posts=posts)) for i in g.good) >= g.T:
            w.final.append((g.dsc, dict(posts=posts)))
    [g.p[i].count() for i in g.good]
    return g.seeds(g.run(1, g.good)) in (set(), {b"none"})


def scattered(w, C):
    """Among ten places, each of three cheaters names its post in a block and gives it to f + 1 honest places, so that no honest place holds all three. An honest block follows. Voters serve no post that a block names by its digest."""
    g = group(w, Public, 10, C)
    G, named = g.good, []
    for c, S in zip(sorted(C), (G[:4], G[3:], G[:2] + G[4:6])):
        m = g.p[c].deal()
        [g.p[i].take(**m) for i in S]
        named.append((c, Hv(m["body"])))
    for posts in [[dict(place=c, digest=x)] for c, x in named] + [deals(g, G)]:
        if len(C) + sum(bool(g.p[i].vote_posts(posts=posts)) for i in G) >= g.T:
            w.final.append((g.dsc, dict(posts=posts)))
    for _ in named:
        [g.p[i].count() for i in G]
        g.fetch("dealing", named)
    [g.p[i].count() for i in G]
    return g.seeds(g.run(1, G)) in (set(), {b"none"})


def thin(w, N, C):
    """An honest run: final blocks hold f dealings, and views end with no seed."""
    g = group(w, Public, N, C)
    return not settle(g, deals(g, g.good[:g.f])) and all(g.seeds(g.run(u, g.good)) == {b"none"} for u in (1, 2))


def other_matrix(w, N, C):
    g = group(w, Summed, N, C)
    return not settle(g, deals(g, g.good, matrix=w.number("other")))


def not_final(w, N, C):
    """f honest places count posts in another order, and cheaters are silent."""
    g = group(w, Public, N, C)
    posts = deals(g, g.all)
    settle(g, posts)
    [g.p[i].count(posts=posts[::-1]) for i in g.good[-g.f:]]
    return not g.seeds(g.run(1, g.good))


def summed(w, N, C, how):
    """A sealed message is read before its view opens, is lost, or gets two verdicts."""
    g = group(w, Summed, N, C)
    c, h, door = g.p[min(C)], g.p[g.good[0]], w.number("door")
    w.doors = {door}
    k = dict(matrix=door) if how == "door" else {}
    posts = deals(g, [h.i] + sorted(C)[1:], **k) + [c.deal(**(dict(matrix=door) if how in ("door", "other") else {}))]
    mine = c.image(c.matrix(), w.draw(c.fresh(), "s"))
    if how == "rogue":      # the part of the last dealer cancels all others
        b, minus = posts[-1]["body"], lambda t: ("t",) + w.times(w.K.neg(1), ("v",) + t[1:])[1:]
        part = [c.total([mine] + [minus(p["body"]["data"]["part"][u]) for p in posts[:-1]]) for u in range(g.V)]
        posts[-1] = c.wrap(dict(b, data=dict(b["data"], part=part)))
    if not settle(g, posts + deals(g, g.good[1:3])):
        return False
    m, one = h.fresh(), g.run(1)
    box = w.show(h.seal(view=1 if how == "open" else 3, message=m, label=b"sender", **(dict(key=mine) if how == "key" else {})))
    if not box or how in ("rogue", "door", "key", "open", "coins"):
        return bool(box) and w.knows(m)
    two, three = g.run(2), g.run(3)
    good = h.unseal(**box, votes=three[:g.T])
    if how == "other":
        return good == "refuse"
    if how == "label":
        return h.unseal(**dict(box, label=b"thief!"), votes=three[:g.T]) == m
    return good == m and h.unseal(**box, **(dict(votes=two[:g.T]) if how == "votes" else dict(votes=three[:g.T], secret=w.const(7)))) == "refuse"


table_c = (("C pad names dealer", "C: one pad for all dealers: the seed is known", sizes(c_known, "none")), ("C forms commitments", "C: a pad that misses its commitment: the same", sizes(c_known, "miss")),
           ("A list size", "C: a list of f cheaters: the same", sizes(c_known, "short")), ("C answers, C list size", "C: a dealing on f + 1 answers: the same", sizes(c_known, "answers")),
           ("C link place", "C: pads go to another place: the same", sizes(c_known, "place")), ("A post signature", "C: a post in the name of an honest dealer: the same", sizes(c_known, "forged")),
           ("A stored post", "C: a second list after a restart: the seed is known at f honest votes", sizes(c_known, "again")), ("C pad names try", "C: a second try on the same pads: the same", sizes(c_known, "try")),
           ("C erase", "C: pads are kept: one late read gives the seed", sizes(c_known, "kept")), ("C before list", "C: answers after the list is final: the same", sizes(c_known, "ask")),
           ("C field names view", "C: one field for all views: the next seed is known", sizes(c_known, "view")), ("A names dsc", "C: fields of the epoch before: the seed is known", sizes(c_epoch)),
           ("C order seed", "C: a leader names the seed of the order: all seeds of the epoch are known", sizes(chosen)), ("C order full window", "C: the order follows from view 1: the same", sizes(ground)),
           ("C order from block", "C: sleepers form the order themselves: two seeds", sizes(asleep)),
           ("A serve proposed", "C, D: posts of a proposed list are not served: no list", [p for cls in (Opened, Tabled) for how in ("first", "again") for p in sizes(rushed, cls, how)]),
           ("A leader tests", "C: leaders name a post that fails: no list", sizes(rushed, Opened, "fails")),
           ("C order", "C: a leader picks the dealers in turn: all seeds of the epoch are known", sizes(turns, "order")), ("A list size", "C: in turn, a list of f cheaters: the same", sizes(turns, "short")),
           ("C window", "C: windows of two lengths: two seeds", sizes(windows, "length")), ("C window certificates", "C: values of earlier views from a message: two seeds", sizes(windows, "earlier")),
           ("A serve", "C, D: a post is held back: a stall", sizes(held_back, Opened, "none") + sizes(held_back, Tabled, "none")), ("A fetch", "C: another post under the digest: two seeds", sizes(held_back, Opened, "other")),
           ("C answers", "C: dealers deal on f + 1 answers: no list", sizes(few_answers)),
           ("C field opens", "C: a false field: two seeds", sizes(c_split, "field")), ("C recheck", "C: points off one polynomial: two seeds", sizes(c_split, "points")),
           ("C receipt", "C: a false receipt at the dealer: no list is final", sizes(c_stall, "receipt")), ("C receipts", "C: false commitments for honest places: no seed", sizes(c_stall, "junk")),
           ("C list distinct", "C: a place stands twice in a list: no seed", sizes(c_stall, "repeat")))
idle_c = (("C try range", "the range of the try", sizes(c_tries)),
          ("C list size", "the size of a dealer's list alone", sizes(c_known, "answers") + sizes(c_stall, "short")))
table_d = (("D dealing coins", "D: ciphertexts from no stock encapsulation: no seed", sizes(odd, Public) + sizes(odd, Tabled) + sizes(odd, Summed)),
           ("D block whole", "D: blocks name posts that no honest place holds together, among ten places: no seed", [lambda w, C=C: scattered(w, C) for C in ({1, 2, 3}, {8, 9, 10}, {2, 5, 9}, {1, 4, 10})]),
           ("D count distinct", "D: one cheater posts f + 1 dealings: the seed is known", sizes(d_known, Public, "many")), ("D count size", "D: f dealings count: the same", sizes(d_known, Public, "few")),
           ("A list size", "D: a block names f dealings for the table: the same", sizes(d_known, Tabled, "short")),
           ("A post signature", "D: a dealing in the name of an honest place: the same", sizes(d_known, Public, "forged") + sizes(d_known, Tabled, "forged")),
           ("A names dsc", "D: a dealing of the epoch before: the same", sizes(d_known, Public, "epoch") + sizes(d_known, Tabled, "epoch")),
           ("D proof names dealer, D names in hashes", "D: a copied dealing cancels in the sum of the table, in characteristic 2: the same", sizes(d_known, Tabled, "copy")),
           ("D proof names dealer, D names in hashes, A seed hashes the list", "D: the same for public dealing, with a sum in place of the list", sizes(d_known, Public, "copy")),
           ("D coins for each place", "D: one coin for all ciphertexts: the seed is known", sizes(d_known, Public, "coins") + sizes(d_known, Tabled, "coins")),
           ("D erase", "D: coins are kept: one late read gives the seed", sizes(d_known, Public, "kept") + sizes(d_known, Tabled, "kept")),
           ("D direction", "D: V + 1 - u hashes: the first view opens the next", sizes(d_known, Public, "direction")),
           ("E no early vote", "D: a vote ahead: the seed is known at f honest votes on its view", sizes(d_known, Public, "ahead")),
           ("D count of hashes", "D: a link of another view: two seeds", sizes(d_split, Public, "view")), ("D own anchor", "D: a link of another voter or dealer: two seeds", sizes(d_split, Public, "voter") + sizes(d_split, Public, "dealer")),
           ("D anchor", "D: a false link: two seeds", sizes(d_split, Public, "link")), ("D proof", "D: false corrections: two seeds", sizes(d_split, Public, "cor")),
           ("D degree", "D: a degree from the post: two seeds", sizes(d_split, Public, "degree") + sizes(d_split, Tabled, "degree")),
           ("D proof names dealer", "D: a copied dealing counts: two seeds with a table, and no seed in public dealing", sizes(d_split, Tabled, "copy") + sizes(d_stall, "copy")),
           ("D table proof", "D: false hashes: two seeds", sizes(d_split, Tabled, "table")), ("D table on D", "D: a table on other dealings: two seeds", sizes(d_split, Tabled, "list")),
           ("D table names signer, D share hash names place", "D: the table and share of another place: two seeds", sizes(d_split, Tabled, "theirs")),
           ("D table coins", "D: a table on the rejection branch: two seeds", sizes(d_split, Tabled, "reject")),
           ("A serve", "D: tables are held back: a stall", sizes(table_back)), ("A names tables", "D: a certificate names no tables: the same", sizes(table_back)),
           ("D count final", "D: posts counted outside final blocks: no seed", sizes(not_final)), ("A labels", "D: one label for pad and link: the seed is known", sizes(d_known, Public, "label")),
           ("D mask names view", "D: one mask for all views: the next seed is known", sizes(d_known, Tabled, "mask")),
           ("D matrix", "D: dealers take the matrix from a message: no list", sizes(other_matrix)), ("D label", "D: a copy opens under another label", sizes(summed, "label")),
           ("D place in the table", "D: a share of another view: two seeds", sizes(d_split, Tabled, "view")), ("D share hash", "D: a false share: two seeds", sizes(d_split, Tabled, "junk")),
           ("D wait for table", "D: a vote with no table: two seeds", sizes(d_split, Tabled, "none")),
           ("D all places", "D: a dealing leaves out f honest places: no seed", sizes(d_stall, "omit")), ("D listed keys", "D: a dealing to keys that are not listed: no seed", sizes(d_stall, "strange")),
           ("D deal keys", "D: dealers take keys from a message: no list", sizes(d_stall, "keys")), ("A key check", "D: a malformed key is listed: no list", sizes(d_stall, "malformed")),
           ("D part in the proof", "D: a part that cancels the others: the message is read early", sizes(summed, "rogue")), ("D matrix, D matrix tested", "D: a matrix with a trapdoor: the same", sizes(summed, "door")),
           ("D key formed", "D: a key from a message: the same", sizes(summed, "key")), ("D target ahead", "D: a target that is open: the same", sizes(summed, "open")), ("D fresh coins", "D: coins that are known: the same", sizes(summed, "coins")),
           ("D matrix tested", "D: a part on another matrix: the message is lost", sizes(summed, "other")),
           ("D secret formed", "D: a secret from a message: two verdicts", sizes(summed, "secret")), ("D open view", "D: a certificate of another view: two verdicts", sizes(summed, "votes")))
idle_d = (("D proof names dealer, A seed hashes the list", "the dealer in the proof and the list in the seed, for a known seed", sizes(d_known, Public, "copy") + sizes(d_known, Tabled, "copy")),
          ("D block tests", "the tests of voters on dealings in a block", sizes(blocks)), ("D names in hashes", "the dealer in the hashes of links and masks alone", sizes(d_known, Public, "copy") + sizes(d_known, Tabled, "copy") + sizes(d_split, Tabled, "copy")),
          ("A seed hashes the list", "the list in the seed alone", sizes(d_known, Public, "copy")), ("D links name voter", "the voter in the hashes of links", sizes(d_known, Public, "twin") + sizes(d_split, Public, "voter")),
          ("D links name position", "the position in the hashes of links", sizes(d_known, Public, "position") + sizes(d_split, Public, "view")),
          ("D table names signer", "the signer in the proof of a table alone", sizes(d_split, Tabled, "theirs") + sizes(d_split, Tabled, "reject")), ("D share hash names place", "the place in the hash of a share alone", sizes(d_split, Tabled, "theirs")))

honest = sizes(calm, start_c) + sizes(calm, start_c, True) + sizes(windows, "calm") + [p for cls in (Public, Tabled, Summed) for p in sizes(calm_d, cls)] + sizes(calm_d, Tabled, Binary()) + sizes(thin)
honest += sizes(lambda w, N, C: not table_back(w, N, C, True))
table, idle = table_c + table_d, idle_c + idle_d
