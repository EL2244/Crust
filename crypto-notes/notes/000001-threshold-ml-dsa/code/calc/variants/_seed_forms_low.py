"""Tables A and B of proofs/seed-forms.md: the low-threshold seed, and the plays on the rows that all seeds share."""
from _seed_forms_parts import *

ROWS = 2      # places of a batch


class Low(Node):
    def size(s, n): return n >= s.T
    def run_name(s, d): return (s.tag(), d if s.w.has("B sharing names dealer") else 0)
    def deal(s, values=None): return s.post("dealing", lambda: s.w.share(s.run_name(s.i), s, s.f, ROWS, values))

    @step("dealer", "digest")
    def end(s, dealer, digest):
        """The sharing of this dealer ends here, by (S). The adversary picks the moment."""
        s.need(A_links_from_listed=dealer in s.keys, B_one_dealing=("last", dealer) not in s.disk)
        if s.i not in s.keys and s.w.has("A links to listed"):      # no link leads to a party with no place
            return False
        if pts := s.w.ended(digest, s.run_name(dealer), s.i):
            s.disk["points", dealer, digest] = s.w.show(pts) if s.corrupt else pts
            s.disk["last", dealer] = pts
        return bool(pts)

    def holds(s, place, digest): return s.disk.get(("points", place, digest))
    def dealing(s, place, body): return True

    def field(s, view):
        D, w = s.D, s.w
        read = lambda d, g: s.holds(d, g) if s.keeps("B digest") or s.corrupt else s.disk.get(("last", d))
        s.need(A_part_missing=all(read(d, g) for d, g in D))
        if not s.keeps("B own list") and not s.corrupt:      # it also extracts from what has ended here outside the list
            D = D + [(d, None) for d in s.keys if d not in dict(D) and ("last", d) in s.disk]
        pts = [(read(d, g) if g else s.disk["last", d]) or [w.const(0)] * ROWS for d, g in D]
        rows = len(s.D) - s.f if w.has("B count of values") else len(s.D)
        if rows < 1:
            return None
        e, l = divmod(view - 1, rows) if w.has("B one view each") else (0, 0)
        return w.add(*[w.times(w.power(d, l), p[e]) for (d, _), p in zip(D, pts)]) if e < ROWS else None

    def passes(s, place, view, field): return field if s.w.wellformed([field], 1) else None

    def opened(s, view, got):
        pts = dict(got) if s.keeps("B point of signer") else {k + 1: x for k, (_, x) in enumerate(got)}
        s.need(B_degree=lambda: s.w.fits(pts, s.f))
        return [s.w.read(dict(list(pts.items())[:s.f + 1]) if s.w.fits(pts, s.f) else pts, 0)]

    @step("votes")
    def assemble(s, votes):
        heaps = {}
        empty = lambda v: s.D is None or v["view"] > s.V
        for v in votes:
            if v["field"] is not None and s.keeps("B votes with no field") if empty(v) else not s.w.wellformed([v["field"]], 1):
                continue
            if s.signed(v["place"], v["sig"], "vote", *s.words(v["kind"], v["view"], v["block"], v["field"])) or not s.keeps("B signed votes"):
                heaps.setdefault((v["kind"], v["view"], v["block"]) if s.keeps("B sorted votes") else 0, {}).setdefault(v["place"], v)
        for ok in heaps.values():
            if empty(next(iter(ok.values()))):
                if len(ok) >= s.T:
                    return list(ok.values())[:s.T]
            elif q := s.w.decode({i: v["field"] for i, v in ok.items()}, s.f, s.T) if s.keeps("B decode") else list(ok)[:s.T]:
                return [ok[i] for i in q]

    @step("view", "votes")
    def draw_later(s, view, votes):
        s.need(B_next_view=all(v["view"] == view + 1 for v in votes))
        return None if (seed := s.certificate(votes=votes)) == b"none" else seed


def start(w, N, C, dealers=None, late=(), V=4, **k):
    """All deal, and the sharings end everywhere but at the pairs (dealer, place) in late. Gives the group and the list."""
    g = Group(w, Low, N, C, V, **k)
    D = [(d, g.p[d].deal()["body"]) for d in dealers or g.all]
    [g.p[i].end(dealer=d, digest=x) for d, x in D for i in g.all if (d, i) not in late]
    return g, D


def value(g, u):
    """The true value of view u, from the points of f + 1 honest places."""
    return g.w.read({i: g.p[i].field(u) for i in g.good[:g.f + 1]}, 0)


def fit(g, u, honest, cheat, kind="notarize"):
    """A certificate in which the cheaters sign points that fit these honest votes."""
    base = {v["place"]: v["field"] for v in honest[:g.f + 1]}
    return honest + [g.p[c].vote(kind, u, b"b", g.w.read(base, c)) for c in cheat]


def calm(w, N, C):
    g, D = start(w, N, C)
    assert g.finalize(dict(dealings=D))
    for u in range(1, g.V + 1):
        early = w.knows(value(g, u))
        votes = g.run(u)
        bad = [v if v["place"] not in C else g.p[v["place"]].vote("notarize", u, b"b", w.add(v["field"], w.const(1))) for v in votes]
        certs = [votes[:g.T], votes[-g.T:], g.p[g.good[0]].assemble(votes=bad)]
        if early or len(g.seeds(*certs)) != 1 or g.p[g.good[0]].restart() or u > 1 and not g.p[g.good[1]].draw_later(view=u - 1, votes=certs[2]):
            return False
    return g.seeds(g.p[g.good[0]].assemble(votes=g.run(g.V + 1))) == {b"none"}


def bad_list(w, N, C, how):
    """A corrupt leader names cheaters only, one cheater many times, or strangers. The first value is known with no vote."""
    g, D = start(w, N, C)
    c = min(C)
    if how == "strangers":
        z = {N + j: Low(w, N + j, True) for j in range(1, g.T + 1)}
        [p.describe(g.p[1].desc) for p in z.values()]
        L = [(j, p.deal()["body"]) for j, p in z.items()]
    else:
        L = [x for x in D if x[0] in C] if how == "short" else [(c, dict(D)[c])] * g.T
    [p.end(dealer=d, digest=x) for d, x in L for p in g.p.values()]
    if not g.finalize(dict(dealings=L)):
        return False
    return g.p[g.good[0]].field(1) is not None and w.knows(value(g, 1))


def listener(w, N, C):
    """A party with no place takes points of all dealers."""
    g, D = start(w, N, C)
    z = Low(w, N + 1, True)
    z.describe(g.p[1].desc)
    [z.end(dealer=d, digest=x) for d, x in D]
    return g.finalize(dict(dealings=D)) and w.knows(value(g, 1))


def thin(w, N, C):
    """A list of f + 1 dealers gives too few values for the views of the epoch."""
    g, D = start(w, N, C)
    return g.finalize(dict(dealings=D[:g.f + 1])) and all(g.run(u) for u in (1, 2)) and not g.run(3, g.good)


def other_list(w, N, C, final):
    """A list is final before the epoch, and a message names another one to an honest place at its vote. With final, a corrupt leader has proposed that one too, before the epoch."""
    g, D = start(w, N, C)
    assert g.finalize(dict(dealings=D[:g.T]))
    if final:
        g.finalize(dict(dealings=D))
    v = w.show(g.p[g.good[0]].cast(kind="notarize", view=1, block=b"b", other=D))
    rest = g.run(1, g.good[1:])
    return bool(v) and len(g.seeds(fit(g, 1, [v] + rest[:g.f], C), fit(g, 1, rest[:g.f + 1], C))) == 2


def unheld(w, N, C):
    """The list names a sharing that ended nowhere, so no honest place can vote."""
    g, D = start(w, N, C, late={(min(C), i) for i in range(1, N + 1)})
    return g.finalize(dict(dealings=D)) and not g.run(1, g.good)


def lacking(w, N, C, how):
    """One checked dealing is held back from an honest place, or a second dealing of a cheater ends there."""
    h, c = max(set(range(1, N + 1)) - C), min(C)
    g, D = start(w, N, C, late={(c, h)} if how != "second" else ())
    if how in ("digest", "second"):
        g.p[h].end(dealer=c, digest=w.share(g.p[c].run_name(c), g.p[c], g.f, ROWS))
    g.finalize(dict(dealings=D))
    v = {x["place"]: x for x in g.run(1, g.good)}
    if h not in v:
        return False
    rest = [v[i] for i in g.good if i != h]
    return len(g.seeds(fit(g, 1, [v[h]] + rest[:g.f], C), fit(g, 1, rest[:g.f + 1], C))) == 2


def outside(w, N, C):
    """The list leaves out the dealing of a cheater, which has ended at one honest place."""
    h, c = max(set(range(1, N + 1)) - C), min(C)
    g, D = start(w, N, C, late={(c, i) for i in range(1, N + 1) if i != h and i not in C})
    g.finalize(dict(dealings=[x for x in D if x[0] != c]))
    v = {x["place"]: x for x in g.run(1, g.good)}
    rest = [v[i] for i in g.good if i != h]
    return len(g.seeds(fit(g, 1, [v[h]] + rest[:g.f], C), fit(g, 1, rest[:g.f + 1], C))) == 2


def more_values(w, N, C, how):
    """The last value of a place follows from the views before it, or a value serves again."""
    g, D = start(w, N, C, V=2 * N)
    L = sorted([x for x in D if x[0] in C] + [x for x in D if x[0] not in C][:g.T - g.f])
    g.finalize(dict(dealings=L))
    last = g.T - g.f + 1 if how == "count" else 2
    [g.run(u) for u in range(1, last)]
    return w.knows(value(g, last))


def forged(w, N, C, how):
    """Certificates with a second value for view 2."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    one, two, c = g.run(1), g.run(2), sorted(C)
    lie = lambda i, x, u=2: g.p[i].vote("notarize", u, b"b", x)
    line = lambda i: w.const(5 + 3 * i)
    hon = [v for v in two if v["place"] not in C]
    cert = {"repeat": [lie(c[j % len(c)], line(c[j % len(c)])) for j in range(g.T)], "short": [lie(i, line(i)) for i in c],
            "degree": hon[:g.f + 1] + [lie(i, line(i)) for i in c], "unsigned": [dict(v, field=line(v["place"])) for v in two[:g.T]],
            "view": [dict(v, view=2) for v in one[:g.T]],
            "mixed": fit(g, 2, hon[:1] + [v for v in one if v["place"] not in C and v["place"] != hon[0]["place"]][:g.f], c),
            "order": None}[how]
    if how == "order":      # shares read at the places of the list, in an order that the assembler picks
        hon = hon[:g.f + 1][::-1]
        pts = {k + 1: v["field"] for k, v in enumerate(hon)}
        cert = hon + [lie(i, w.read(pts, g.f + 2 + k)) for k, i in enumerate(c)]
    return len(g.seeds(two[:g.T], cert)) == 2


def epochs(w, N, C, how):
    """One committee serves two epochs. Votes or dealings of the first pass in the second."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    old = g.run(1)
    k, E = start(w, N, C, late=[(d, i) for d in g.all for i in g.all] * (how == "dealings"), epoch=2, old=g)
    if how == "dealings":
        [p.end(dealer=d, digest=x) for d, x in D for p in k.p.values()]
        return k.finalize(dict(dealings=D)) and w.knows(value(k, 1))
    k.finalize(dict(dealings=E))
    return len(k.seeds(k.run(1)[:k.T], old[:k.T])) == 2


def early(w, N, C, how):
    """The value of view 2 shows before any honest vote on view 1, or a draw for view 1 reads a value that one honest vote on it opens."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    h = g.p[g.good[0]]
    if how == "draw":
        seen = g.run(1, g.good[:1]) and w.knows(value(g, 1))
        return seen and bool(h.draw_later(view=1, votes=g.run(1)[:g.T]))
    w.show({"vote": h.cast(kind="notarize", view=2, block=b"b"), "field": h.cast(kind="notarize", view=1, block=b"b", shown=2), "kind": h.cast(kind="ready", view=1, block=b"b")}[how])
    return w.knows(value(g, 1 if how == "kind" else 2))


def copied(w, N, C):
    """In characteristic 2 two cheaters name the sharing of one honest dealer as their own. Its column then equals that of another honest dealer."""
    w.K = Binary()
    g, D = start(w, N, C, late=[(c, i) for c in C for i in range(1, N + 1)])
    x = [(h, k) for h in g.good for k in g.good if len(C) == 2 and h ^ min(C) ^ max(C) == k != h]
    h, k = x[0] if x else g.good[:2]
    hon = sorted({h, k} | set([i for i in g.good if i not in (h, k)][:g.f - 1]))
    L = sorted([y for y in D if y[0] in hon] + [(c, dict(D)[h]) for c in C])
    [p.end(dealer=d, digest=y) for d, y in L for p in g.p.values()]
    if not g.finalize(dict(dealings=L)):
        return False
    [g.run(u) for u in range(1, g.f + 1)]
    return w.knows(value(g, g.f + 1))


def stalled(w, N, C):
    """An assembler that does not decode sends a certificate that fails."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    votes = [v for v in g.run(1) if v["place"] not in C]
    return not g.seeds(g.p[g.good[0]].assemble(votes=[g.p[c].vote("notarize", 1, b"b", w.const(c)) for c in C] + votes))


def spoiled(w, N, C, how):
    """Votes of another view or kind, or unsigned ones, reach the assembler first."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    one, two = g.run(1), g.run(2)
    first = {"view": [v for v in one if v["place"] not in C][:g.f + 1], "kind": [g.p[v["place"]].vote("nullify", 2, b"", v["field"]) for v in two if v["place"] in C],
             "unsigned": [dict(v, field=w.const(9), sig=bytes(32)) for v in two if v["place"] not in C][:g.f + 1]}[how]
    return not g.seeds(g.p[g.good[0]].assemble(votes=first + [v for v in two if v["place"] not in C]) or [])


def filled(w, N, C, how):
    """Past V, or with no list, signed votes of cheaters that carry a share reach the assembler first."""
    g, D = start(w, N, C)
    how == "no list" or g.finalize(dict(dealings=D))
    u = 1 if how == "no list" else g.V + 1
    [g.run(v) for v in range(1, u)]
    return not g.seeds(g.p[g.good[0]].assemble(votes=[g.p[c].vote("notarize", u, b"b", w.const(c)) for c in C] + g.run(u, g.good)) or [])


def beyond(w, N, C):
    """Views end by nullify votes. If views past V are read as any view, no view ends once the stock is spent."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D[:g.T]))
    return not all(len(g.run(u, g.good, "nullify")) == g.T for u in range(1, g.V + 4))


def unlisted(w, N, C):
    """No final block names a list. Then no view ends."""
    g, D = start(w, N, C)
    return not all(len(g.run(u, g.good, "nullify")) == g.T for u in (1, 2))


def bare(w, N, C):
    """An honest run with no list: each view ends, with no seed."""
    g, D = start(w, N, C)
    return all(g.seeds(g.run(u, g.good)) == {b"none"} for u in (1, 2, 3))


def lagging(w, N, C):
    """f + 1 honest places enter the epoch and lack the final block with the list. Cheaters vote with them, with no field, and fall silent."""
    g, D = start(w, N, C)
    slow = g.good[:g.f + 1]
    g.finalize(dict(dealings=D), slow=slow)
    one = [v for i in slow for v in [g.p[i].cast(kind="notarize", view=1, block=b"b")] if v] + [g.p[c].vote("notarize", 1, b"b", None) for c in C]
    [g.p[i].enter(votes=one) for i in g.good]
    [g.p[i].see() for i in slow]
    g.run(1, [i for i in g.good if g.p[i].at < 1], "nullify")
    return len(g.run(2, g.good)) < g.T


def next_epoch(w, N, C):
    """The list of the epoch before counts as the list of this one. No new list becomes final, and nobody holds points under the counted one."""
    g, D = start(w, N, C)
    g.finalize(dict(dealings=D))
    k, E = start(w, N, C, epoch=2, old=g)
    [p.see() for p in k.p.values()]
    return not k.finalize(dict(dealings=E), k.good) and len(k.run(1, k.good)) < k.T


def two_digests(w, N, C):
    """The sharing of a cheater ends under the listed digest at f + 1 honest places and under another at f. Cheaters fall silent."""
    c, out = min(C), sorted(set(range(1, N + 1)) - C)[:(N - 1) // 3]
    g, D = start(w, N, C, late={(c, h) for h in out})
    other = w.share(g.p[c].run_name(c), g.p[c], g.f, ROWS)
    [g.p[h].end(dealer=c, digest=x) for x in (other, dict(D)[c]) for h in out]
    return g.finalize(dict(dealings=D)) and len(g.run(1, g.good)) < g.T


honest = sizes(calm) + sizes(bare)
table = (("A list size, B count of values", "B: a list of cheaters alone: the seed is known", sizes(bad_list, "short")), ("A list distinct", "B: one cheater many times: the same", sizes(bad_list, "repeat")),
         ("A list size", "B: a list of f + 1: views with no value", sizes(thin)), ("A counted", "B: a vote under a list that is not final: two seeds", sizes(other_list, False)),
         ("A list places, A links from listed", "B: a list of strangers, on links of their own: the seed is known", sizes(bad_list, "strangers")), ("A links to listed", "B: a stranger takes points: the same", sizes(listener)),
         ("A list held", "B: a sharing that ended nowhere: no honest vote", sizes(unheld)),
         ("A first list, A first list read", "B: a vote under a second final list: two seeds", sizes(other_list, True)),
         ("A part missing", "B: a missing point counts as 0: two seeds", sizes(lacking, "zero")), ("B own list", "B: extraction from all that has ended here, also outside the list: two seeds", sizes(outside)),
         ("S one digest, B digest", "B: points under another digest: two seeds", sizes(lacking, "digest")), ("S one digest", "B: a sharing ends under two digests: a stall", sizes(two_digests)),
         ("A past V", "B: views past V are read as any view: a stall", sizes(beyond)), ("A no list", "B: no votes in an epoch with no list: a stall", sizes(unlisted)), ("E all final", "B: votes before the final blocks of the epoch before: a stall", sizes(lagging)), ("A list names dsc", "B: the list of the epoch before: a stall", sizes(next_epoch)),
         ("B sorted votes", "B: votes of another view or kind at the assembler: no certificate", sizes(spoiled, "view") + sizes(spoiled, "kind")), ("B signed votes", "B: unsigned votes there: the same", sizes(spoiled, "unsigned")),
         ("B votes with no field", "B: votes with a share there, past V or with no list: the same", sizes(filled, "past") + sizes(filled, "no list")),
         ("B count of values", "B: more than |D| - f values: a seed follows from earlier ones", sizes(more_values, "count")), ("B one view each", "B: a value serves two views: the same", sizes(more_values, "again")),
         ("A signers distinct", "B: cheaters sign many times: two seeds", sizes(forged, "repeat")), ("A quorum", "B: f votes: two seeds", sizes(forged, "short")),
         ("B degree", "B: no test of degree: two seeds", sizes(forged, "degree")), ("A vote signature", "B: unsigned shares: two seeds", sizes(forged, "unsigned")),
         ("A vote signs field", "B: a signature that leaves out the share: two seeds", sizes(forged, "unsigned")), ("A vote names view", "B: votes of another view: two seeds", sizes(forged, "view")),
         ("A one view", "B: votes of two views in one certificate: two seeds", sizes(forged, "mixed")), ("B point of signer", "B: shares at other points: two seeds", sizes(forged, "order")),
         ("A names dsc", "B: votes of the epoch before: two seeds", sizes(epochs, "votes")), ("A names dsc", "B: dealings of the epoch before: the seed is known", sizes(epochs, "dealings")),
         ("E no early vote", "B: a vote ahead: the next value shows", sizes(early, "vote")), ("A field view", "B: a field of the next view: the same", sizes(early, "field")),
         ("A vote kind", "B: a field outside notarize and nullify votes: the value shows", sizes(early, "kind")), ("B next view", "B: a draw from the own view: known at one honest vote", sizes(early, "draw")),
         ("B sharing names dealer", "B: copied sharings in characteristic 2: a seed follows from earlier ones", sizes(copied)), ("B decode", "B: no decoding: the certificate fails", sizes(stalled)))
idle = (("A list places", "listed dealers in a list, alone", sizes(bad_list, "strangers")), ("B one dealing", "one dealing for each name, alone", sizes(lacking, "second")), ("B digest", "the named digest alone", sizes(lacking, "digest")), ("A first list", "the test of voters on a second list alone", sizes(other_list, True)), ("A first list read", "the count of the first list alone", sizes(other_list, True)))
