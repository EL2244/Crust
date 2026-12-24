"""Tables E and H of proofs/seed-forms.md: late binding and point keys."""
from _seed_forms_low import Low
from _seed_forms_parts import *


class Late(Low):
    """Table E. A share is a list of values of the row, at the points that spots() gives."""

    def spots(s): return [0]
    def obeys(s, rule): return s.keeps(rule) or s.corrupt
    def deal(s): return s.post("dealing", lambda: s.w.share(s.run_name(s.i), s, s.f, -(-2 * s.V * s.T // (s.T - s.f))))
    def named(s, place): return place if s.w.has("E hash names place") else 0

    def column(s, view, x, mask=False):
        """F_view(x, own place), from extracted sharings. mask reads a second bivariate polynomial, which only a dropped rule uses."""
        w, pts, kept = s.w, [s.holds(d, g) for d, g in s.D], s.mem.setdefault("column", {})
        if not all(pts):
            raise Refused("no column")
        if (view, mask) not in kept:
            first = (view - 1) * (s.T if w.has("E coefficients once") else 1) + mask * s.V * s.T
            at = lambda n: w.add(*[w.times(w.power(d, n % (len(s.D) - s.f)), p[n // (len(s.D) - s.f)]) for (d, _), p in zip(s.D, pts)])
            kept[view, mask] = [at(first + l) for l in range(s.T if w.has("E degree 2f") else s.f + 1)]
        return w.poly(kept[view, mask], x)

    def again(s, rule, *k):
        """A repeat is answered under the rule. With the rule dropped, the general rule refuses it."""
        if not s.obeys(rule) and k in s.disk:
            raise Refused("twice")
        s.disk[k] = True

    @step("peer", "asker?")
    def give_row(s, peer, asker=None):
        s.need(A_links_to_listed=peer in s.keys)
        i = peer if s.obeys("E asker") or asker is None else asker
        s.again("E rows again", "gave", peer)
        return [[s.column(u, i, m) for u in range(1, s.V + 1)] for m in ((0,) if s.w.has("E own mask") else (0, 1))]

    @step("peer", "points", "sender?")
    def row_point(s, peer, points, sender=None):
        s.need(A_links_from_listed=peer in s.keys)
        if not all(s.w.wellformed(x, s.V) for x in points):
            raise Refused("form")
        s.mem.setdefault("row", {}).setdefault(peer if s.obeys("E sender") or sender is None else sender, points)
        return True

    def row(s):
        """f + 1 points of the row for each view, once 2f + 1 senders lie on polynomials of degree f."""
        got = s.mem.get("row", {})
        if "row" not in s.disk:
            sets = combinations(got, s.T) if s.obeys("E row decode") else combinations(got, s.f + 1)
            S = next((S for S in sets if all(s.w.fits({h: got[h][m][u] for h in S}, s.f) for m in range(len(got[S[0]])) for u in range(s.V))), None)
            if S is None:
                return None
            s.disk["row"] = {h: got[h] for h in S[:s.f + 1]}
        return s.disk["row"]

    def own(s, view, y, m=0):
        kept = s.mem.setdefault("own", {})
        if (view, y, m) not in kept:
            kept[view, y, m] = s.w.read({h: p[m][view - 1] for h, p in s.row().items()}, y)
        return kept[view, y, m]

    def mask(s, view, y):
        if not s.w.has("E own mask"):
            return s.own(view, y, 1)
        k = s.mem["mask"] = s.mem.get("mask") or s.w.key("mask", s.tag(), s.i, s.D if s.w.has("E mask names D") else 0, s.secret)
        return s.w.poly([s.w.draw(k, view if s.w.has("E mask names view") else 0, l) for l in range(s.f + 1)], y)

    def commit(s, place, view, share, mask): return Hv("c", s.tag(), view, s.named(place), share, mask)
    def digest(s, place, h, part): return Hv("part", s.tag(), place, h, part)
    def challenge(s, place, b): return s.w.number("delta", s.tag(), s.D, place, b["c"] if s.w.has("E challenge hashes commitments") else 0, b["dig"] if s.w.has("E challenge hashes parts") else 0)
    def weights(s, delta, b): return {u: s.w.number("weight", s.tag(), delta, b["c"], b["dig"] if s.w.has("E weights hash digests") else 0, b["chi"] if s.w.has("E weights hash check values") else 0, u) for u in b["chi"]}

    def finish(s, b, parts, delta=None):
        """chi and Z from parts and the row. Entries of b that are set stay, which cheaters use."""
        w, delta = s.w, delta or s.challenge(s.i, b)
        for u in b["c"]:
            b["chi"].setdefault(u, [w.add(s.mask(u, y), w.times(delta, s.own(u, y))) for y in s.spots()])
        ws = s.weights(delta, b)
        at = lambda y: w.add(*[w.times(ws[u], w.add(parts[y][u] if y else s.mask(u, 0), w.times(delta, s.own(u, y)))) for u in ws])
        return dict(b, Z=[at(y) for y in range(s.N + 1)])

    def draft(s, views):
        parts = {h: {u: s.mask(u, h) for u in views} for h in s.keys}
        return dict(c={u: s.commit(s.i, u, [s.own(u, y) for y in s.spots()], [s.mask(u, y) for y in s.spots()]) for u in views}, dig={h: s.digest(s.i, h, parts[h]) for h in s.keys}, chi={}), parts

    @step("views?")
    def bind(s, views=None):
        if s.D is None or s.row() is None:
            return None
        b, parts = s.draft(range(1, s.V + 1) if s.obeys("E all views") or views is None else views)
        post = s.post("binding", lambda: s.finish(b, parts))
        return dict(post=post, parts={h: {u: s.mask(u, h) for u in post["body"]["c"]} for h in s.keys})

    def ref(s, place, b): return Hv("post", s.tag(), place, b["c"], b["chi"], b["dig"], b["Z"] if s.w.has("E signature holds Z") else 0)
    def bound(s, place, delta, b, ref=None): return dict(place=place, delta=delta, c=b["c"], chi=b["chi"], ref=ref or s.ref(place, b))
    def vouched(s, place, delta, c, chi, ref): return ("bound", s.D, place if s.w.has("E signature names place") else 0, delta, c, chi, ref)

    @step("peer", "post", "part", "delta?", "ref?")
    def sign_binding(s, peer, post, part, delta=None, ref=None):
        w, b, i = s.w, post["body"], post["place"]
        views = sorted(b["c"])
        if not (views == sorted(b["chi"]) == sorted(part) and sorted(b["dig"]) == sorted(s.keys) and w.wellformed(b["Z"], s.N + 1) and w.wellformed(list(part.values()), len(views)) and all(w.wellformed(x, len(s.spots())) for x in b["chi"].values())):
            raise Refused("form")
        s.again("E signs again", "signed", peer)
        delta = s.challenge(i, b) if s.obeys("E challenge formed") or delta is None else delta
        ws, mine = s.weights(delta, b), part if w.has("E own mask") else {u: s.column(u, i, 1) for u in views}
        s.need(E_signer_all_views=views == list(range(1, s.V + 1)), E_binding_signature=lambda: s.signed(i, post["sig"], "binding", b), E_part_sender=peer == i, E_part_digest=s.digest(i, s.i, part) == b["dig"][s.i],
               E_Z_degree=lambda: w.fits(dict(enumerate(b["Z"])), s.f), E_Z_check_values=lambda: all(same(b["Z"][y], w.add(*[w.times(ws[u], b["chi"][u][k]) for u in views])) for k, y in enumerate(s.spots())),
               E_Z_own_point=lambda: same(b["Z"][s.i], w.add(*[w.times(ws[u], w.add(mine[u], w.times(delta, s.column(u, i)))) for u in views])))
        return w.public(s.signs(*s.vouched(**s.bound(i, delta, b, None if s.obeys("E digest formed") else ref))))

    @step("sigs")
    def send_binding(s, sigs):
        """The binder tests the signatures, stores the binding and sends it to all places."""
        if "bound" not in s.disk:
            b = s.disk["post", "binding"]["body"]
            m = s.bound(s.i, s.challenge(s.i, b), b)
            s.need(E_send_tests=lambda: s.quorum(sigs, s.T, *s.vouched(**m), rule="E binding distinct"))
            s.disk["bound"] = dict(m, sigs=sigs)
        return s.w.public(s.disk["bound"]) if s.obeys("E send") else None

    @step("place", "delta", "c", "chi", "ref", "sigs")
    def take_binding(s, place, delta, c, chi, ref, sigs):
        s.need(E_binding_quorum=lambda: s.quorum(sigs, s.T, *s.vouched(place, delta, c, chi, ref), rule="E binding distinct"))
        s.held.setdefault(("bound", place), []).append((delta, dict(c=c, chi=chi)))
        s.whole["binding", place, Hv(place, delta, c, chi, ref)] = dict(place=place, delta=delta, c=c, chi=chi, ref=ref, sigs=sigs)
        return True

    @step("votes")
    def name_bindings(s, votes):
        """The sender of a certificate names for each voter the binding under which its vote passed."""
        n = len(s.spots())
        def fits(v, m): return m["c"].get(v["view"]) == s.commit(v["place"], v["view"], v["field"][:n], [s.w.sub(x, s.w.times(m["delta"], y)) for x, y in zip(m["chi"][v["view"]], v["field"])])
        return [next((k[1:] for k, m in s.whole.items() if k[:2] == ("binding", v["place"]) and (not s.keeps("A names passing binding") or fits(v, m))), None) for v in votes]

    @step("digest", "binding")
    def fetch_binding(s, digest, binding):
        s.need(A_fetch=Hv(*[binding[k] for k in ("place", "delta", "c", "chi", "ref")]) == digest)
        return s.take_binding(**binding)

    def field(s, view): return [s.own(view, y) for y in s.spots()] if s.row() and view <= s.V else None

    def passes(s, place, view, field):
        w, n = s.w, len(s.spots())
        if not w.wellformed(field, s.width()):
            return None
        def meets(i, u, delta, b): return u in b["c"] and s.commit(i, u, field[:n], [w.sub(x, w.times(delta, y)) for x, y in zip(b["chi"][u], field)]) == b["c"][u]
        owners, views = [place] if s.keeps("E binding of voter") else s.keys, [view] if s.keeps("E entry of view") else range(1, s.V + 1)
        s.need(E_vote_test=lambda: any(meets(i, u, *x) for i in owners for u in views for x in s.held.get(("bound", i), [])))
        return field

    def width(s): return 1

    def opened(s, view, got):
        pts = {i if s.keeps("E open place") else k + 1: x[0] for k, (i, x) in enumerate(got)}
        return [s.w.read(pts, 0)] if s.keeps("E open degree") or s.w.fits(pts, s.f) else None      # with the rule dropped, the test of Table B stays


def ask(g, i, senders=None):
    for h in senders or g.all:
        if pts := g.w.link(g.p[h], g.p[i], g.p[h].give_row(peer=i)):
            g.p[i].row_point(peer=h, points=pts)


def spread(g, i, post, parts, delta=None, signers=None, peer=None, to=None):
    """The binding goes to the signers, and cheaters sign anything. An honest binder sends it by its step, and a cheater to the places in to. Gives True if an honest place took it."""
    w, b = g.w, post["body"]
    told = g.p[g.good[0]].bound(i, delta or g.p[g.good[0]].challenge(i, b), b)
    extra = {} if delta is None else dict(delta=delta)
    sigs = [(h, x) for h in signers or g.all for x in [g.p[h].signs(*g.p[h].vouched(**told)) if h in g.C else g.p[h].sign_binding(peer=peer or i, post=post, part=w.link(g.p[peer or i], g.p[h], parts[h]), **extra)] if x]
    [w.link(g.p[i], g.p[h], parts[h]) for h in g.C]
    g.sigs = sigs
    m = dict(told, sigs=sigs) if (peer or i) in g.C else g.p[i].send_binding(sigs=sigs)
    return bool(m) and any([g.p[h].take_binding(**m) for h in to or g.good])


def deliver(g, votes, sender, liar=None):
    """A certificate goes to all honest places with the names of its bindings. A place fetches what it lacks, from a liar first."""
    for place, digest in filter(None, g.p[sender].name_bindings(votes=votes)):
        for p in (g.p[i] for i in g.good if ("binding", place, digest) not in g.p[i].whole):
            offers = ([liar[place]] if liar and place in liar else []) + [m for i in g.good for m in [g.p[i].serve(kind="binding", place=place, digest=digest)] if m]
            any(p.fetch_binding(digest=digest, binding=m) for m in offers)
    [g.p[i].enter(votes=votes) for i in g.good]


def junk(w, N, C, how):
    """Cheaters get signatures on a binding whose first commitment opens to nothing, and on a good one. Both reach f + 1 honest places, or a liar serves the first."""
    g = start(w, N, C, skip=C)
    near, far, liar = g.good[:g.f + 1], g.good[g.f + 1:], {}
    for c in C:
        ask(g, c)
        p = g.p[c]
        p.mem["mask"] = p.fresh()
        b, parts = p.draft([1, 2])
        b["c"][1] = p.fresh()
        b = p.finish(b, parts)
        spread(g, c, dict(place=c, kind="binding", body=b, sig=p.signs("binding", b)), parts, signers=sorted(C) + near, to=near if how == "first" else sorted(C))
        liar[c] = dict(p.bound(c, p.challenge(c, b), b), sigs=g.sigs)
        p.mem.pop("mask")
        spread(g, c, **p.bind(), signers=sorted(C) + near, to=near)
    votes = [g.p[i].cast(kind="notarize", view=1, block=b"b") for i in sorted(C) + near]
    assert all(votes) and all(g.p[i].cast(kind="nullify", view=1, block=b"") for i in far)
    [deliver(g, votes, i, liar if how == "liar" else None) for i in (near if how == "first" else near[:1])]
    return len(g.run(2, g.good)) < g.T


def start(w, N, C, cls=Late, V=2, skip=(), **k):
    """All deal, the list is final, and all places outside skip take their rows and bind."""
    g = Group(w, cls, N, C, V, **k)
    D = [(d, g.p[d].deal()["body"]) for d in g.all]
    [g.p[i].end(dealer=d, digest=x) for d, x in D for i in g.all]
    assert g.finalize(dict(dealings=D))
    for i in g.all:
        if i not in skip:
            ask(g, i)
            spread(g, i, **g.p[i].bind())
    return g


def value(g, u, y=0): return g.w.read({h: g.p[h].column(u, 0) for h in g.good[:g.f + 1]}, y)
def split(g, u, votes, lie, c): return len(g.seeds(votes[:g.T], [v for v in votes if v["place"] != c][:g.T - 1] + [g.p[c].vote("notarize", u, b"b", lie)])) == 2


def calm(w, N, C, cls=Late):
    """One honest place binds late, beside false points, after a restart. f honest votes leave the value hidden."""
    h = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, cls, skip={h})
    [g.p[h].row_point(peer=c, points=[[w.const(c + u) for u in range(g.V)]]) for c in C]
    ask(g, h, g.good)
    one = g.p[h].bind()
    g.p[h].restart()
    if not (same(one, g.p[h].bind()) and spread(g, h, **one, signers=g.good)):
        return False
    for u in range(1, g.V + 1):
        g.run(u, g.good[:g.f])
        if w.knows(value(g, u)):
            return False
        votes = g.run(u)
        if len(g.seeds(votes[:g.T], votes[-g.T:], [v for v in votes if v["place"] not in C])) != 1 or not w.knows(value(g, u)):
            return False
    return True


def opens(w, N, C, how):
    """The value shows at one honest vote, or the value of view 2 follows from view 1."""
    g = start(w, N, C)
    if how == "next":
        g.run(1)
        return w.knows(value(g, 2))
    g.run(1, g.good[:1])
    return w.knows(value(g, 1))


def other_row(w, N, C):
    """A cheater asks for the rows of honest places."""
    g, c = start(w, N, C), min(C)
    [w.link(g.p[h], g.p[c], g.p[h].give_row(peer=c, asker=i)) for h in g.good for i in g.good]
    return w.knows(value(g, 1))


def strangers(w, N, C):
    """f + 1 parties with no place ask for rows."""
    g = start(w, N, C)
    [w.show(g.p[h].give_row(peer=N + j)) for j in range(1, g.f + 2) for h in g.good]
    return w.knows(value(g, 1))


def false_row(w, N, C, how):
    """An honest place takes a false row, its binding fails, and with silent cheaters no certificate forms."""
    h = max(set(range(1, N + 1)) - C)
    g, c = start(w, N, C, skip={h}), min(C)
    for j in g.all[:g.T] if how != "decode" else [c]:
        g.p[h].row_point(peer=N + j if how == "strangers" else c, points=[[w.const(7 + u + j) for u in range(g.V)]], **(dict(sender=j) if how == "sender" else {}))
    ask(g, h, g.good)
    spread(g, h, **g.p[h].bind(), signers=g.good)
    return not g.seeds(g.run(1, g.good))


def twice(w, N, C):
    """Honest places are asked to bind again for fewer views, under the same masks."""
    g = start(w, N, C)
    [w.show(r["post"]) for i in g.good for r in [g.p[i].bind(views=[1])] if r]
    return w.knows(value(g, 1))


def one_view(w, N, C):
    """The first request names one view, and the post is stored. Cheaters are silent."""
    h = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, skip={h})
    ask(g, h)
    g.p[h].bind(views=[1])
    spread(g, h, **g.p[h].bind(), signers=g.good)
    return not g.seeds(g.run(1, g.good))


def lost(w, N, C, how):
    """An honest place restarts before it has stored its row or its signatures, keeps its binding to itself, or stores it with too few signatures. Cheaters are silent."""
    h = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, skip={h})
    ask(g, h, g.good)
    if how == "row":
        g.p[h].restart()
        ask(g, h, g.good)
    r = g.p[h].bind()
    if r and how == "signatures":
        [g.p[i].sign_binding(peer=h, post=r["post"], part=r["parts"][i]) for i in g.good]
        g.p[h].restart()
    if r and how == "few":
        spread(g, h, **r, signers=g.good[:g.f + 1])
    return not (r and spread(g, h, **g.p[h].bind(), signers=g.good) and g.seeds(g.run(1, g.good)))


def held_back(w, N, C, other=False):
    """Cheaters show their bindings to f + 1 honest places and notarize view 1 with them, while the others have nullified. Then they are silent."""
    g = start(w, N, C, skip=C)
    near, far, liar = g.good[:g.f + 1], g.good[g.f + 1:], {}
    for c in C:
        ask(g, c)
        spread(g, c, **g.p[c].bind(), signers=sorted(C) + near, to=near)
        if other:      # a second valid binding, under other masks, which the cheater offers in place of the named one
            p = g.p[c]
            p.mem["mask"] = p.fresh()
            b, parts = p.draft([1, 2])
            b = p.finish(b, parts)
            spread(g, c, dict(place=c, kind="binding", body=b, sig=p.signs("binding", b)), parts, signers=sorted(C) + near, to=near[:1])
            liar[c] = dict(p.bound(c, p.challenge(c, b), b), sigs=g.sigs)
    votes = [g.p[i].cast(kind="notarize", view=1, block=b"b") for i in sorted(C) + near]
    assert all(votes) and all(g.p[i].cast(kind="nullify", view=1, block=b"") for i in far)
    deliver(g, votes, near[0], liar)
    return len([v for i in g.good for v in [g.p[i].cast(kind="notarize", view=2, block=b"b")] if v]) < g.T


def opening(w, N, C, how):
    """Certificates of true votes give no seed, or two."""
    g = start(w, N, C)
    votes = g.run(1)
    seeds = g.seeds(votes[:g.T], votes[-g.T:])
    return not seeds if how == "degree" else len(seeds) == 2


def false_share(w, N, C, how, cls=Late):
    """A cheater binds a false share for view 1 and shows it in a vote."""
    c = min(C)
    g = start(w, N, C, cls, skip={c})
    ask(g, c)
    p, one = g.p[c], w.const(1)
    spread(g, c, **p.bind())
    b, parts = p.draft([1] if how == "one view" else [1, 2])
    lie, m = [w.add(p.own(1, y), one) for y in p.spots()], [p.mask(1, y) for y in p.spots()]
    delta, signers = (5 if how == "message" else None), None
    if how in ("message", "commitments"):      # the challenge is known first
        d = delta or p.challenge(c, b)
        m = [w.sub(x, w.times(d, one)) for x in m]
    b["c"][1] = p.commit(c, 1, lie, m)
    d = delta or p.challenge(c, b)
    b["chi"][1] = [w.add(x, w.times(d, y)) for x, y in zip(m, lie)]
    if how in ("parts", "digest", "name"):      # the parts are fitted after the challenge
        parts = {h: {**x, 1: w.add(x[1], w.const(d))} for h, x in parts.items()}
        if how == "parts":
            b["dig"] = {h: p.digest(c, h, x) for h, x in parts.items()}
    if how == "weights":
        ws = p.weights(d, dict(b, chi={1: 0, 2: 0}))
        b["chi"][2] = [w.add(p.mask(2, y), w.times(d, p.own(2, y)), w.const(w.K.neg(w.K.mul(d, w.K.mul(ws[1], w.K.inv(ws[2])))))) for y in p.spots()]
    b = p.finish(b, parts, d)
    ws = p.weights(d, b)
    told = w.add(*[w.times(ws[u], b["chi"][u][0]) for u in ws])
    if how in ("parts", "digest", "degree"):
        b["Z"][0] = told
    if how == "point":
        b["Z"] = [w.add(x, w.sub(told, b["Z"][0])) for x in b["Z"]]
    if how in ("few", "repeat"):
        signers = sorted(C) * (g.T if how == "repeat" else 1)
    spread(g, c, dict(place=c, kind="binding", body=b, sig=p.signs("binding", b)), parts, delta, signers)
    return split(g, 1, g.run(1), lie, c)


def own_sums(w, N, C, how, cls=Late):
    """A cheater binds a false share for view 1. It shows f honest signers at a time a Z of their own, through their true points and the false sum at 0, and tries the string of each Z."""
    c = min(C)
    g = start(w, N, C, cls, skip={c})
    ask(g, c)
    p, one = g.p[c], w.const(1)
    spread(g, c, **p.bind())
    b, parts = p.draft([1, 2])
    lie, m = [w.add(p.own(1, y), one) for y in p.spots()], [p.mask(1, y) for y in p.spots()]
    b["c"][1] = p.commit(c, 1, lie, m)
    d = p.challenge(c, b)
    b["chi"][1] = [w.add(x, w.times(d, y)) for x, y in zip(m, lie)]
    b = p.finish(b, parts, d)
    ws = p.weights(d, b)
    told, sigs, strings = w.add(*[w.times(ws[u], b["chi"][u][0]) for u in ws]), [], []
    for some in (g.good[k:k + g.f] for k in range(0, len(g.good), g.f)):
        z = dict(b, Z=[w.read({0: told, **{h: b["Z"][h] for h in some}}, y) for y in range(N + 1)])
        strings.append(p.bound(c, d, z))
        extra = dict(ref=strings[0]["ref"]) if how == "message" else {}      # one digest rides beside each Z
        sigs += [(h, x) for h in some for x in [g.p[h].sign_binding(peer=c, post=dict(place=c, kind="binding", body=z, sig=p.signs("binding", z)), part=parts[h], **extra)] if x]
    [g.p[h].take_binding(**x, sigs=sigs + [(j, g.p[j].signs(*p.vouched(**x))) for j in C]) for x in strings for h in g.good]
    return split(g, 1, g.run(1), lie, c)


def weights_first(w, N, C, V=16):
    """In the field of 2^16 elements, a cheater hashes weights for V challenges of its choice, fits constant masks to all of them, and varies the digest at its own place until the challenge is one of them."""
    K = w.K = Binary()
    c, views = min(C), list(range(1, V + 1))
    g = start(w, N, C, V=V, skip={c})
    ask(g, c)
    p = g.p[c]
    spread(g, c, **p.bind())
    b, _ = p.draft(views)
    lie, m = [w.add(p.own(1, 0), w.const(1))], [w.const(5)]
    b["c"][1] = p.commit(c, 1, lie, m)
    aims = {d: {u: [w.add(m[0], w.times(d, lie[0])) if u == 1 else w.const(u)] for u in views} for d in range(1000, 1000 + V)}
    A = [[ws[u] for u in views] + [w.add(*[w.times(ws[u], w.sub(chi[u][0], w.times(d, p.own(u, 0)))) for u in views])[1]] for d, chi in aims.items() for ws in [p.weights(d, dict(b, chi=chi))]]
    for i in range(V):
        k = next(k for k in range(i, V) if A[k][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [K.mul(K.inv(A[i][i]), x) for x in A[i]]
        A = [r if k == i else [K.add(x, K.mul(r[i], y)) for x, y in zip(r, A[i])] for k, r in enumerate(A)]
    part = {u: w.const(A[u - 1][V]) for u in views}
    b["dig"] = {h: p.digest(c, h, part) for h in g.all}
    n = 0
    while (d := p.challenge(c, b)) not in aims:
        b["dig"][c] = (n := n + 1).to_bytes(32, "big")
    b["chi"] = aims[d]
    ws = p.weights(d, b)
    b["Z"] = [w.add(*[w.times(ws[u], w.add(part[u], w.times(d, p.own(u, y)))) for u in views]) for y in range(N + 1)]
    spread(g, c, dict(place=c, kind="binding", body=b, sig=p.signs("binding", b)), {h: part for h in g.all})
    return split(g, 1, g.run(1), lie, c)


def borrowed(w, N, C, how):
    """A cheater shows the share of an honest voter, or its own share of view 2, in its vote on view 1."""
    g, c = start(w, N, C), min(C)
    votes, h = g.run(1), g.good[0]
    if how == "binding":      # it hands in the binding of h under its own place
        r = g.p[h].bind()
        spread(g, h, **r)
        b = r["post"]["body"]
        [g.p[j].take_binding(**dict(g.p[c].bound(h, g.p[c].challenge(h, b), b), place=c), sigs=g.sigs) for j in g.good]
    return split(g, 1, votes, g.p[c].field(2) if how == "view" else next(v["field"] for v in votes if v["place"] == h), c)


def in_name(w, N, C):
    """Before an honest place binds, a cheater binds in its name on its own row. The move needs signatures of honest places."""
    h = max(set(range(1, N + 1)) - C)
    g, c = start(w, N, C, skip={h}), min(C)
    r = g.p[c].bind()
    b = dict(r["post"]["body"], dig={j: g.p[c].digest(h, j, x) for j, x in r["parts"].items()}, chi={})
    b = g.p[c].finish(b, r["parts"], g.p[c].challenge(h, b))
    return spread(g, h, dict(place=h, kind="binding", body=b, sig=g.p[c].signs("binding", b)), r["parts"], peer=c)


def next_epoch(w, N, C):
    """One committee serves two epochs, and masks repeat."""
    g = start(w, N, C)
    [g.run(u) for u in (1, 2)]
    k = start(w, N, C, epoch=2, old=g)
    return w.knows(value(k, 1))


class Point(Late):
    """Table H. A vote shows the row at the points 0 to f. Any place can seal and open."""

    def width(s): return s.f + 1
    def spots(s): return list(range(s.f + 1)) if s.w.has("H whole row") else [0]
    def field(s, view): return [s.own(view, y) for y in range(s.f + 1)] if s.row() and view <= s.V else None

    def opened(s, view, got):
        s.mem["line"] = {y: s.w.read({i: x[y] for i, x in got}, 0) for y in range(s.f + 1)}
        return [s.mem["line"][0]]

    def pair(s, view, place, point):
        dk = s.w.key("kem seed", s.tag(), view if s.w.has("H seed names view") else 0, place, point)
        s.w.sks[ek := flow(32, "kem", dk)] = dk
        return dk, ek

    def leaf(s, view, place, ek): return Hv("leaf", s.tag(), view, place, ek)
    def root(s, leaves): return ("keys", s.D if s.w.has("H root names D") else 0, Hv(leaves))

    def announce(s, eks=None):
        """One announcement for each view: the key, all leaves as its path, and the signature on the root."""
        eks = eks or {u: s.pair(u, s.i, s.column(u, 0))[1] for u in range(1, s.V + 1)}
        leaves = [s.leaf(u, s.i, k) for u, k in sorted(eks.items())]
        return s.w.public({u: dict(place=s.i, view=u, ek=k, leaves=leaves, sig=s.signs(*s.root(leaves))) for u, k in eks.items()})

    def names(s, view, label, places): return (s.tag(), view, label if s.w.has("H names label") else 0, places)
    def pad(s, K, names, j, ct): return s.w.draw(K, "pad", names, j, ct)
    def slot(s, K, names, j, ct, head): return s.w.key("tag", K, names, j, ct, head if s.w.has("H tag covers head") else 0)

    @step("view", "label", "keys", "message")
    def seal(s, view, label, keys, message):
        """View, label and message come from the caller, and keys from the network."""
        w, places = s.w, [k["place"] for k in keys]
        s.need(H_target_ahead=view > s.at + 1, H_seal_count=len(keys) == s.T, H_seal_distinct=rising(places), H_seal_listed=all(j in s.keys for j in places),
               H_root_signature=lambda: all(s.signed(k["place"], k["sig"], *s.root(k["leaves"])) for k in keys),
               H_leaf=lambda: all(s.leaf(k["view"], k["place"], k["ek"]) in k["leaves"] for k in keys), H_leaf_view=all(k["view"] == view for k in keys), H_input_check=all(k["ek"][:4] != b"\xff" * 4 for k in keys))
        coin, names = s.fresh(), s.names(view, label, places)
        enc = [w.encaps(k["ek"], s.fresh() if s.keeps("H coins for each slot") else coin) for k in keys]
        at = places if rising(places) else list(range(1, len(places) + 1))
        pads = [s.pad(K, names, j, ct) for j, (ct, K) in zip(at, enc)]
        return s.close(view, label, places, enc, dict(list(zip(at, pads))[:s.f + 1]), dict(zip(at, pads)), message)

    def close(s, view, label, places, enc, base, pads, message, told=None):
        w, kappa = s.w, s.w.read(base, 0)
        head = dict(masked=w.add(message, w.draw(w.key("mask", kappa), s.names(view, label, places))), corr=[w.sub(w.read(told or base, j), x) for j, x in list(pads.items())[s.f + 1:]], com=Hv("com", kappa))
        return w.public(dict(view=view, label=label, places=places, cts=[ct for ct, _ in enc], tags=[s.slot(K, s.names(view, label, places), j, ct, head) for j, (ct, K) in zip(pads, enc)], head=head))

    @step("votes", "sealed", "dks?", "use?")
    def open(s, votes, sealed, dks=None, use=None):
        """Gives a message, "refuse", or None for no verdict."""
        w, view, places, head = s.w, sealed["view"], sealed["places"], sealed["head"]
        s.need(H_certificate_of_view=all(v["view"] == view for v in votes))
        if s.certificate(votes=votes) in (None, b"none"):
            return None
        if not rising(places) or len(places) != len(sealed["cts"]) or not w.wellformed(head["corr"], max(len(places) - s.f - 1, 0)) or s.keeps("H open count") and len(places) != s.T or s.keeps("H open listed") and not all(j in s.keys for j in places):
            return "refuse"
        names, good = s.names(view, sealed["label"], places), {}
        for n, (j, ct, tag) in enumerate(zip(places, sealed["cts"], sealed["tags"])):
            K = w.decaps(s.pair(view, j, w.read(s.mem["line"], j))[0] if s.keeps("H true keys") or dks is None else dks[j], ct)
            if not s.keeps("H good slot") or s.slot(K, names, j, ct, head) == tag:
                good[j] = w.add(s.pad(K, names, j, ct), *head["corr"][n - s.f - 1:n - s.f] if n > s.f else [])
        use = list(good)[:s.f + 1] if s.keeps("H lowest good slots") or use is None else [j for j in use if j in good]
        if len(use) <= s.f:
            return "refuse"
        kappa = w.read({j: good[j] for j in use}, 0)
        if s.keeps("H hash in head") and Hv("com", kappa) != head["com"]:
            return "refuse"
        return w.sub(head["masked"], w.draw(w.key("mask", kappa), names))


def locked(w, N, C, false=False, **k):
    """A group with announced keys for three views. Cheaters announce keys of their own choice if false is set."""
    g = start(w, N, C, Point, 3, **k)
    w.tell(b"")
    g.ann = {j: p.announce({u: own_key(w) for u in (1, 2, 3)} if false and j in C else None) for j, p in g.p.items()}
    g.m, g.s = w.draw(w.rng.bytes(32), "message"), g.p[g.good[0]]
    g.set = sorted(C | set(g.good[:g.f + 1]))
    return g


def own_key(w):
    dk, ek = w.pair("kem")
    w.tell(dk)
    return ek


def upto(g, u): return [g.run(v) for v in range(1, u + 1)][-1]
def verdicts(*xs): return len({repr(bare(x)) for x in xs if x is not None})


def calm_keys(w, N, C):
    """The message stays shut up to f honest votes and then opens alike from each certificate, beside false keys."""
    g = locked(w, N, C, True)
    x = g.s.seal(view=2, label=b"a", keys=[g.ann[j][2] for j in g.set], message=g.m)
    g.run(1), g.run(2, g.good[:g.f])
    if w.knows(g.m):
        return False
    votes = g.run(2)
    return all(same(g.p[h].open(votes=c, sealed=x), g.m) for h in g.good[:2] for c in (votes[:g.T], votes[-g.T:]))


def shown_keys(w, N, C, how):
    """The network shows the sender keys that the adversary can use. The message is known before its view opens."""
    g, c = locked(w, N, C), min(C)
    keys, view = [g.ann[j][3] for j in g.set], 3
    if how == "unsigned":
        keys = [dict(k, ek=e, leaves=[g.s.leaf(3, k["place"], e)]) for k in keys for e in [own_key(w)]]
    if how == "leaf":
        keys = [dict(k, ek=own_key(w)) for k in keys]
    if how == "view":
        keys = [g.ann[j][1] for j in g.set]
    if how == "repeat":
        keys = [g.p[c].announce({3: own_key(w)})[3] for _ in keys]
    if how == "short":
        keys = [g.ann[j][3] for j in sorted(C)]
    if how == "strangers":
        keys = [dict(place=N + j, view=3, ek=e, leaves=[g.s.leaf(3, N + j, e)], sig=b"") for j in range(1, g.T + 1) for e in [own_key(w)]]
    if how == "open":
        keys, view = [g.ann[j][1] for j in g.set], 1
    g.run(1)
    return bool(g.s.seal(view=view, label=b"a", keys=keys, message=g.m)) and w.knows(g.m)


def old_keys(w, N, C):
    """Keys of the epoch before, whose views are open. They pass only if the leaves name no description either."""
    g = locked(w, N, C)
    upto(g, 2)
    k = locked(w, N, C, epoch=2, old=g)
    return bool(k.s.seal(view=2, label=b"a", keys=[g.ann[j][2] for j in k.set], message=k.m)) and w.knows(k.m)


def malformed(w, N, C):
    """A cheater announces a key that fails the input check. With the check dropped, Encaps runs on it as on a key that the adversary holds."""
    w.sks[b"\xff" * 32] = dk = w.rng.bytes(32)
    w.tell(dk)
    g = locked(w, N, C)
    bad = g.p[min(C)].announce({2: b"\xff" * 32})[2]
    x = g.s.seal(view=2, label=b"a", keys=[bad if j == min(C) else g.ann[j][2] for j in g.set], message=g.m)
    return x is not None and w.knows(g.m)


def two_verdicts(w, N, C, how):
    """Two honest readers differ on one sealed string, or an honest message is refused."""
    g = locked(w, N, C, how == "tag")
    a, b, c = g.p[g.good[0]], g.p[g.good[1]], g.p[min(C)]
    keys = [g.ann[j][2] for j in g.set]
    x = g.s.seal(view=2, label=b"a", keys=keys, message=g.m)
    if how in ("subset", "count", "listed"):      # a corrupt sender puts the later slots on another polynomial, fills f + 1 slots only, or names places that are not listed
        S = g.set[:g.f + 1] + [N + j for j in range(1, g.f + 1)] * (how == "listed") if how != "subset" else g.set
        enc = [w.encaps(g.ann[j][2]["ek"] if j in g.ann else own_key(w), c.fresh()) for j in S]
        pads = {j: c.pad(K, c.names(2, b"c", S), j, ct) for j, (ct, K) in zip(S, enc)}
        base = dict(list(pads.items())[:g.f + 1])
        x = c.close(2, b"c", S, enc, base, pads, w.const(9), {**base, S[0]: w.const(4)})
    one, two = g.run(1), g.run(2)
    if how == "row":      # a false row with the true value at 0
        lie = c.vote("notarize", 2, b"b", [y if k == 0 else w.add(y, w.const(1)) for k, y in enumerate(c.field(2))])
        return verdicts(a.open(votes=two[:g.T], sealed=x), b.open(votes=[v for v in two if v["place"] != c.i][:g.T - 1] + [lie], sealed=x)) == 2
    if how == "tag":
        return a.open(votes=two[:g.T], sealed=x) == "refuse"
    extra = {"keys": dict(dks={j: c.fresh() for j in g.set}), "subset": dict(use=g.set[1:g.f + 2])}.get(how, {})
    return verdicts(a.open(votes=two[:g.T], sealed=x), b.open(votes=(one if how == "view" else two)[-g.T:], sealed=x, **extra)) == 2


def two_messages(w, N, C):
    """The same corrupt sender, and both readers accept."""
    g = locked(w, N, C)
    c, S = g.p[min(C)], g.set
    enc = [w.encaps(g.ann[j][2]["ek"], c.fresh()) for j in S]
    pads = {j: c.pad(K, c.names(2, b"c", S), j, ct) for j, (ct, K) in zip(S, enc)}
    base = dict(list(pads.items())[:g.f + 1])
    x = c.close(2, b"c", S, enc, base, pads, w.const(9), {**base, S[0]: w.const(4)})
    two = upto(g, 2)
    out = [g.p[g.good[0]].open(votes=two[:g.T], sealed=x), g.p[g.good[1]].open(votes=two[:g.T], sealed=x, use=S[1:g.f + 2])]
    return all(isval(y) for y in out) and verdicts(*out) == 2


def mauled(w, N, C, how):
    """Before the view opens, a cheater changes an honest sealed string, which then opens to the message under its own label, or to the message plus 1."""
    g = locked(w, N, C)
    x = g.s.seal(view=2, label=b"a", keys=[g.ann[j][2] for j in g.set], message=g.m)
    y = dict(x, label=b"c") if how == "label" else dict(x, head=dict(x["head"], masked=w.add(x["head"]["masked"], w.const(1))))
    assert not w.knows(g.m)
    return same(g.p[g.good[1]].open(votes=upto(g, 2)[:g.T], sealed=y), g.m if how == "label" else w.add(g.m, w.const(1)))


honest = sizes(calm) + sizes(calm_keys)
table = (("E degree 2f", "E: degree f in X: the seed shows at one honest vote", sizes(opens, "one")), ("E coefficients once", "E: coefficients serve two views: a seed follows from the one before", sizes(opens, "next")),
         ("E own mask", "E: masks on one polynomial: the seed shows at one honest vote", sizes(opens, "one")), ("E mask names view", "E: one mask for all views: a seed follows from the one before", sizes(opens, "next")),
         ("A names dsc, E mask names D", "E: masks of the epoch before: the seed is known", sizes(next_epoch)), ("E asker", "E: rows go to another asker: the seed is known", sizes(other_row)), ("A links to listed", "E: rows go to strangers: the same", sizes(strangers)),
         ("E row decode", "E: a row from f + 1 points: no certificate", sizes(false_row, "decode")), ("E sender", "E: points under other names: the same", sizes(false_row, "sender")), ("A links from listed", "E: points of strangers: the same", sizes(false_row, "strangers")),
         ("E all views, A stored post", "E: a second binding under one mask: the seed is known", sizes(twice)), ("E all views", "E: a stored binding for one view: no certificate", sizes(one_view)),
         ("E rows again", "E: points of a row are sent once, and the asker restarts: the same", sizes(lost, "row")), ("E signs again", "E: a binding is signed once, and the binder restarts: the same", sizes(lost, "signatures")),
         ("E send", "E: a binding is not sent: the same", sizes(lost, "kept")), ("E send tests", "E: a binding is stored with too few signatures: the same", sizes(lost, "few")),
         ("A names passing binding", "E: senders name a binding that pins nothing: a stall", sizes(junk, "first")), ("A fetch", "E: a liar serves this binding: a stall", sizes(junk, "liar")),
         ("A serve", "E: bindings of cheaters are held back from f places: a stall", sizes(held_back)),
         ("E open degree", "E: the test of Table B on degree f stays: no seed", sizes(opening, "degree")), ("E open place", "E: shares at other points: two seeds", sizes(opening, "place")),
         ("E challenge hashes parts", "E: a mask dealt after the challenge: two seeds", sizes(false_share, "parts")), ("E part digest", "E: parts that miss their digests: the same", sizes(false_share, "digest")),
         ("E challenge hashes commitments", "E: commitments after the challenge: the same", sizes(false_share, "commitments")), ("E challenge formed", "E: a challenge from the message: the same", sizes(false_share, "message")),
         ("E weights hash check values", "E: weights before the check values: the same", sizes(false_share, "weights")), ("E weights hash digests", "E: weights before the digests, in 2^16 / V calls: the same", sizes(weights_first)),
         ("E Z degree", "E: no test of degree: the same", sizes(false_share, "degree")),
         ("E Z check values", "E: no test at 0: the same", sizes(false_share, "zero")), ("E Z own point", "E: no test at the own point: the same", sizes(false_share, "point")),
         ("E signature holds Z", "E: signers see different Z: the same", sizes(own_sums, "post")), ("E digest formed", "E: the digest of the post from the message: the same", sizes(own_sums, "message")),
         ("E binding quorum", "E: f signatures: the same", sizes(false_share, "few")), ("E binding distinct", "E: repeated signers: the same", sizes(false_share, "repeat")), ("E vote test", "E: no test of the share: the same", sizes(false_share, "zero")),
         ("E binding of voter", "E: the share of another voter: two seeds", sizes(borrowed, "voter")), ("E entry of view", "E: the share of another view: the same", sizes(borrowed, "view")),
         ("E signature names place, E hash names place", "E: the binding of another place: the same", sizes(borrowed, "binding")),
         ("H root signature", "H: unsigned keys: the message is known", sizes(shown_keys, "unsigned")), ("H leaf", "H: keys outside the root: the same", sizes(shown_keys, "leaf")), ("H leaf view", "H: keys of an open view: the same", sizes(shown_keys, "view")),
         ("H seal distinct", "H: many keys of one cheater: the same", sizes(shown_keys, "repeat")), ("H seal count", "H: f keys: the same", sizes(shown_keys, "short")), ("H seal listed, H root signature", "H: keys of strangers: the same", sizes(shown_keys, "strangers")),
         ("H target ahead", "H: a target that is open: the same", sizes(shown_keys, "open")), ("H coins for each slot", "H: one coin for all slots: the same", sizes(shown_keys, "true")),
         ("A names dsc, H root names D", "H: keys of the epoch before: the same", sizes(old_keys)),
         ("H whole row", "H: a row that is bound at 0 only: two verdicts", sizes(two_verdicts, "row")), ("H true keys", "H: keys from a message: the same", sizes(two_verdicts, "keys")),
         ("H certificate of view", "H: the line of another view: the same", sizes(two_verdicts, "view")), ("H lowest good slots", "H: slots that a message picks: the same", sizes(two_verdicts, "subset")),
         ("H lowest good slots, H hash in head", "H: the same with no hash of the message key: two messages", sizes(two_messages)), ("H good slot", "H: no test of tags: a false key spoils an honest message", sizes(two_verdicts, "tag")),
         ("H names label", "H: no label in pads, tags and mask: a copy opens under another label", sizes(mauled, "label")), ("H tag covers head", "H: tags that leave out the head: a changed message opens", sizes(mauled, "head")))
idle = (("E mask names D", "D in the hash of a mask alone", sizes(next_epoch)), ("A stored post", "the stored binding alone", sizes(twice)),
        ("E signer all views", "the count of views at a signer", sizes(false_share, "one view")), ("E binding signature, E part sender", "the signature on a binding and the sender of a part", sizes(in_name)),
        ("E signature names place", "the place in signatures on a binding alone", sizes(borrowed, "binding")), ("E hash names place", "the place in a commitment alone", sizes(borrowed, "binding")),
        ("H root names D", "D in the signature on a root alone", sizes(old_keys)), ("H seed names view", "the view in a key seed", sizes(shown_keys, "true")), ("H input check", "the input check at the sender", sizes(malformed)), ("H seal listed", "listed places at the sender alone", sizes(shown_keys, "strangers")),
        ("H hash in head", "the hash of the message key alone", sizes(two_messages) + sizes(two_verdicts, "subset")), ("H open count", "the count of slots at a reader", sizes(two_verdicts, "count")),
        ("H open listed", "listed places at a reader", sizes(two_verdicts, "listed")), ("E signature holds Z", "Z under the signatures on a binding of point keys", sizes(own_sums, "post", Point)))
