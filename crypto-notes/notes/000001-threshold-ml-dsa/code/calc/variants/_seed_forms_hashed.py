"""Tables F and G of proofs/seed-forms.md: dealings that can be rerun, and columns in the vote. A root hashes the list of its leaves, and this list is the path."""
from _seed_forms_parts import *

EMPTY = "empty"


class Acked(Node):
    """A dealing counts on T acknowledgements. L is the letter of the table."""

    def test(s, **t): s.need(**{s.L + "_" + k: v for k, v in t.items()})
    def strict(s, rule): return s.keeps(s.L + " " + rule) or s.corrupt
    def spots(s, rule, own, others): return [own] if s.keeps(s.L + " " + rule) else others      # where a test looks for its hash
    def views(s): return range(1, s.V + 1)
    def places(s): return range(1, s.N + 1)
    def at_(s, d, g): return ("got", d, g if s.strict("filed under digest") else 0)
    def got(s, d, g): return s.disk.get(s.at_(d, g)) or s.mem.get(s.at_(d, g))
    def ack_words(s, d, g): return (d, g if s.w.has(s.L + " ack names post") else 0)
    def enough(s, pairs, n): return len(pairs) == n and len({h for h, _ in pairs}) == n and all(h in s.keys for h, _ in pairs)
    def counted(s, d): return next((g for x, g in s.D or () if x == d), None)

    def again(s, rule, *at):
        """A repeat is answered. With the rule dropped it is refused, as a message that comes twice."""
        if not s.strict("repeat " + rule) and ("seen", rule, at) in s.disk:
            raise Refused("repeat")
        s.disk["seen", rule, at] = True

    def hand_out(s, body, parts, truth, again):
        """The parts are stored with the post, and sent again as stored."""
        if again:
            del s.disk["post", "dealing"]
        if ("post", "dealing") not in s.disk or not s.keeps("A stored post"):
            s.truth = truth
            (s.disk if s.strict("parts stored") else s.mem)["parts"] = parts
        return s.post("dealing", lambda: body), s.disk.get("parts") or s.mem.get("parts") or parts

    def see(s):
        super().see()
        if s.D and s.strict("parts erased"):
            s.disk.pop("parts", None), s.mem.pop("parts", None)

    def body(s, d):
        """The post of dealer d that D names. A step that lacks it is refused."""
        if (b := s.holds(d, s.counted(d))) is None:
            raise Refused("missing")
        return b

    def acknowledge(s, d, g, what):
        s.again("ack", d, g)
        s.test(one_post=s.disk.get(("acked", d), g) == g)
        s.disk["acked", d] = g
        (s.disk if s.strict("stored first") else s.mem)[s.at_(d, g)] = what
        return s.signs("ack", *s.ack_words(d, g))

    def acked(s, d, g, acks): return s.quorum(acks, s.T, "ack", *s.ack_words(d, g), rule=s.L + " acks distinct")

    @step("dealer", "digest", "acks")
    def see_acks(s, dealer, digest, acks):
        s.test(keeps_passing_acks=lambda: s.acked(dealer, digest, acks))
        s.held["acks", dealer, digest] = acks

    def dealing(s, d, body):
        g = Hv(body)
        s.test(acks=lambda: s.acked(d, g, s.held.get(("acks", d, g), [])))
        return True

    def entries(s, field):
        s.test(vote_count=len(field) == len(s.D))
        return [(d, s.body(d), x) for (d, g), x in zip(s.D, list(field) + [None] * len(s.D))]


class Rerun(Acked):
    L = "F"

    def expand(s, d, u, v):
        w = s.w
        k = w.key("expand", s.tag(), d, u, v)
        P, Q = ([v] + [w.draw(k, a, l) for l in range(n)] for a, n in (("P", 2 * s.f if w.has("F degree of points") else s.f), ("Q", s.f)))
        return {"point": {j: w.poly(P, j) for j in s.places()}, "help": {j: w.poly(Q, j) for j in s.places()}}

    def words(s, kind, view, block, field): return (kind, view if s.w.has("A vote names view") else 0, block)      # hashes bind the field
    def hash(s, kind, d, u, j, v): return Hv(kind, s.tag(), d, u, j, v)
    def pad(s, d, j, k, u): return s.w.draw(s.w.key("pad key", s.tag(), d, j, k), u if s.w.has("F pad names view") else 0)

    def deal(s, lie=None, again=False):
        """Gives the post and the part of each place. lie changes values before they are hashed, or parts after it."""
        w, r, lie = s.w, s.fresh(), lie or {}
        val = {u: w.draw(r, "s", u if w.has("F fresh value") else 0) for u in s.views()}
        pts = {u: s.expand(s.i, u, val[u]) for u in s.views()}
        for kind, u, j in lie.get("off", ()):
            pts[u][kind][j] = w.add(pts[u][kind][j], w.const(1))
        key = {j: w.draw(r, "k", j if w.has("F fresh key") else 0) for j in s.places() if j not in lie.get("omit", ())}
        share = {j: {h: w.poly([k] + [w.draw(r, "c", j, l) for l in range(s.f if w.has("F degree of keys") else s.f - 1)], h) for h in s.places()} for j, k in key.items()}
        body = dict(point={u: {j: s.hash("point", s.i, u, j, v) for j, v in pts[u]["point"].items()} for u in pts}, help={u: {j: s.hash("help", s.i, u, j, v) for j, v in pts[u]["help"].items()} for u in pts},
                    key={j: s.hash("key", s.i, 0, j, k) for j, k in key.items()}, share={j: {h: s.hash("share", s.i, j, h, v) for h, v in share[j].items()} for j in key},
                    box={u: {j: w.add(pts[u]["point"][j], s.pad(s.i, j, k, u), w.const((u, j) in lie.get("box", ()))) for j, k in key.items()} for u in pts})
        bend = lambda what, h, v: w.add(v, w.const(1)) if h in lie.get(what, ()) else v
        parts = {h: dict(key=bend("key", h, key.get(h, w.const(0))), helps={u: bend("helps", h, pts[u]["help"][h]) for u in pts}, shares={j: bend("shares", h, share[j][h]) for j in key}) for h in s.places()}
        return s.hand_out(body, parts, dict(val=val, pts=pts, key=key, share=share), again)

    def sound(s, d, b, j, k):
        """The key of j meets its hash, and so does each point under it."""
        return s.hash("key", d, 0, j, k) == b["key"].get(j), all(j in b["box"][u] and s.hash("point", d, u, j, s.w.sub(b["box"][u][j], s.pad(d, j, k, u))) == b["point"][u][j] for u in s.views())

    @step("peer", "digest", "key", "helps", "shares")
    def ack(s, peer, digest, key, helps, shares):
        if (b := s.holds(peer, digest)) is None:
            return None
        a, p = s.sound(peer, b, s.i, key)
        s.test(ack_key=a, ack_points=p, ack_helps=all(s.hash("help", peer, u, s.i, helps[u]) == b["help"][u][s.i] for u in s.views()), ack_each_key=sorted(shares) == list(s.places()),
               ack_shares=all(s.hash("share", peer, j, s.i, v) == b["share"][j][s.i] for j, v in shares.items()))
        return s.acknowledge(peer, digest, dict(key=key, helps=helps, shares=shares))

    @step("peer", "dealer", "digest", "asker?")
    def give(s, peer, dealer, digest, asker=None):
        s.test(give_counted=s.counted(dealer) == digest)
        s.again("give", peer, dealer)
        j = peer if s.strict("asker") or asker is None else asker
        return (s.got(dealer, digest) or dict(shares={}))["shares"].get(j)

    def shares_pass(s, d, b, j, shares, at): return all(any(s.hash("share", d, x, h, v) == b["share"].get(x, {}).get(h) for x in at) for h, v in shares)

    def takes(s, d, g, h, v): return not s.strict("rebuild hashes") or (b := s.holds(d, g)) is None or s.shares_pass(d, b, s.i, [(h, v)], [s.i])
    def takes_help(s, d, g, h, v): return not s.strict("take hashes") or all(s.hash("help", d, u, h, v[u]) == s.holds(d, g)["help"][u][h] for u in s.views())

    @step("dealer", "shares")
    def rebuild(s, dealer, shares):
        """Stores the key, or gives the shares that accuse the dealer."""
        b, g = s.body(dealer), s.counted(dealer)
        s.test(rebuild_count=s.enough(shares, s.f + 1), rebuild_hashes=lambda: s.shares_pass(dealer, b, s.i, shares, [s.i]))
        k = s.w.read(dict(shares), 0)
        if ok := all(s.sound(dealer, b, s.i, k)):
            s.disk["key", dealer, g] = k
        return "key" if ok and s.strict("show on a miss") else s.w.public(dict(dealer=dealer, place=s.i, shares=shares))

    @step("dealer", "place", "shares", "hashes?")
    def convict(s, dealer, place, shares, hashes=None):
        """Gives help points, which are public from here on."""
        if (g := s.counted(dealer)) is None or place not in s.keys:
            return None
        b = s.body(dealer) if s.strict("counted post") or hashes is None else hashes
        s.test(convict_count=s.enough(shares, s.f + 1), convict_hashes=lambda: s.shares_pass(dealer, b, place, shares, s.spots("convict place", place, s.places())),
               convict_miss=lambda: not all(s.sound(dealer, b, place, s.w.read(dict(shares), 0))))
        s.again("convict", dealer, place)
        return s.w.public({d: s.got(d, x)["helps"] for d, x in s.D if s.got(d, x) and (d == dealer or not s.strict("help one dealing"))})

    @step("dealer", "helps")
    def helped(s, dealer, helps):
        """helps is a list of pairs of holder and its help points."""
        b, g = s.body(dealer), s.counted(dealer)
        s.test(take_count=s.enough(helps, s.f + 1), take_hashes=lambda: all(s.hash("help", dealer, u, h, v[u]) == b["help"][u][h] for h, v in helps for u in s.views()))
        s.disk["helps", dealer, g] = helps
        return True

    def field(s, u):
        out = []
        for d, g in s.D:
            k, helps = (s.got(d, g) or {}).get("key") or s.disk.get(("key", d, g)), s.disk.get(("helps", d, g))
            out.append(("help", [(h, v[u]) for h, v in helps]) if helps else k and ("point", [(s.i, s.w.sub(s.holds(d, g)["box"][u][s.i], s.pad(d, s.i, k, u)))]))
        s.need(A_part_missing=all(out))
        return out if all(out) else None

    def meet(s, d, u, kind, pts, pre="at"):
        """Each point meets the hash of this dealing, view, kind and place."""
        where = [(x, s.holds(x, g), y, k) for x, g in s.spots(pre + " dealing", (d, s.counted(d)), s.D) for y in s.spots(pre + " view", u, s.views()) for k in s.spots(pre + " kind", kind, ("point", "help"))]
        return all(s.w.wellformed([v], 1) and any(s.hash(k, x, y, j, v) == b[k][y][j] for x, b, y, k in where for j in s.spots(pre + " place", h, s.places())) for h, v in pts)

    def passes(s, place, u, field):
        rows = s.entries(field)
        for d, _, x in rows:
            if x:
                kind, pts = x
                if kind == "point" and len(pts) != 1:
                    return None
                s.test(vote_kind=kind in ("point", "help"), own_point=kind == "help" or pts[0][0] == place, help_count=kind == "point" or s.enough(pts, s.f + 1), vote_hash=lambda: s.meet(d, u, kind, pts))
        return [x for *_, x in rows]

    def reruns(s, d, u, v):
        b, e = s.holds(d, s.counted(d)), s.expand(d, u, v)
        return all(s.hash(k, d, u, j, x) == b[k][u][j] for k in (("point", "help") if s.strict("rerun both kinds") else ("point",)) for j, x in e[k].items())

    def opened(s, u, got):
        out = []
        for n, (d, _) in enumerate(s.D):
            xs = [x[n] for _, x in got if x[n]]
            v = s.w.read(dict(next((p for k, p in xs if k == "help"), None) or [p[0] for _, p in xs]), 0)
            out.append(v if not s.strict("rerun") or s.reruns(d, u, v) else EMPTY)
        return out

    @step("kind", "view", "block", "items", "sigs")
    def short(s, kind, view, block, items, sigs):
        """An item is a value, or a kind with points. A view past V has no seed."""
        if kind not in ("notarize", "nullify") or view not in s.views() or len(items) > len(s.D):
            return None
        s.test(short_count=len(items) == len(s.D), short_signatures=lambda: s.quorum(sigs, s.T, "vote", *s.words(kind, view, block, 0), rule="F short signatures"))
        for (d, _), x in zip(s.D, items):
            if isval(x):
                s.test(short_rerun=lambda: s.w.wellformed([x], 1) and s.reruns(d, view, x))
            else:
                sort, pts = x
                s.test(empty_kind=sort in ("point", "help"), empty_count=s.enough(pts, s.T if sort == "point" else s.f + 1), empty_hash=lambda: s.meet(d, view, sort, pts),
                       empty_fails=lambda: not s.reruns(d, view, s.w.read(dict(pts), 0)))
        return s.w.key("seed", s.tag(), view, [x if isval(x) else EMPTY for x in items])


class Columns(Acked):
    L = "G"

    def leaves(s, d, u, j, col): return [Hv("leaf", s.tag(), d, u, j, h, col[h]) for h in s.places()]
    def root(s, d, u, j, col): return Hv("root", s.leaves(d, u, j, col))
    def spread(s, pts): return {h: s.w.read(q, h) for q in [dict(pts)] for h in s.places()}

    def deal(s, lie=None, again=False):
        w, r, lie = s.w, s.fresh(), lie or {}
        F = {u: [[w.draw(r, u if w.has("G fresh polynomial") else 0, a, b) for b in range(s.f + 1)] for a in range(1 + (2 * s.f if w.has("G degree") else s.f))] for u in s.views()}
        col = {u: {j: {h: w.poly([w.poly(row, h) for row in F[u]], j) for h in s.places()} for j in s.places()} for u in F}
        for u, j, how in lie.get("off", ()):      # one point off its column, or a whole column off the polynomial
            col[u][j] = {h: w.add(v, w.const({"point": h == s.N, "column": 1}[how])) for h, v in col[u][j].items()}
        for u, j in [(u, j) for u in F for j in s.places() if "zeros" in lie]:      # columns of degree f + 1 at all places but those in zeros
            t = 1
            for z in lie["zeros"]:
                t = w.K.mul(t, w.K.add(j, w.K.neg(z)))
            col[u][j] = {h: w.add(v, w.const(w.K.mul(t, w.power(h, s.f + 1)))) for h, v in col[u][j].items()}
        part = lambda h: {u: {j: (w.add(col[u][j][h], w.const(h in lie.get("points", ()))), s.leaves(s.i, u, j, col[u][j])) for j in s.places() if j not in lie.get("omit", ())} for u in F}
        return s.hand_out({u: {j: s.root(s.i, u, j, col[u][j]) for j in s.places()} for u in F}, {h: dict(points=part(h)) for h in s.places()}, dict(val={u: F[u][0][0] for u in F}, col=col), again)

    def under(s, d, b, u, j, h, x, at=None):
        v, path = x
        return s.w.wellformed([v], 1) and len(path) == s.N and Hv("root", path) == b[u][j] and any(Hv("leaf", s.tag(), d, u, j, y, v) == path[y - 1] for y in at or [h])

    @step("peer", "digest", "points")
    def ack(s, peer, digest, points):
        if (b := s.holds(peer, digest)) is None:
            return None
        s.test(ack_each_column=all(sorted(points[u]) == list(s.places()) for u in s.views()), ack_paths=lambda: all(s.under(peer, b, u, j, s.i, x) for u in s.views() for j, x in points[u].items()))
        return s.acknowledge(peer, digest, points)

    @step("peer", "dealer", "digest", "asker?")
    def give(s, peer, dealer, digest, asker=None):
        s.test(give_counted=s.counted(dealer) == digest)
        s.again("give", peer, dealer)
        j, got = peer if s.strict("asker") or asker is None else asker, s.got(dealer, digest)
        return got and j in got[1] and {u: got[u][j] for u in s.views()}

    def takes(s, d, g, h, x): return not s.strict("take paths") or (b := s.holds(d, g)) is None or all(s.under(d, b, u, s.i, h, x[u]) for u in s.views())

    @step("dealer", "shares")
    def rebuild(s, dealer, shares):
        """shares is a list of pairs of holder and its points of the own column, one for each view."""
        b, g = s.body(dealer), s.counted(dealer)
        s.test(take_count=s.enough(shares, s.f + 1), take_paths=lambda: all(s.under(dealer, b, u, s.i, h, x[u]) for h, x in shares for u in s.views()))
        for u in s.views():
            col = s.spread([(h, x[u][0]) for h, x in shares])
            s.disk["column", dealer, g, u] = ("column", [col[h] for h in range(1, s.f + 2)]) if s.root(dealer, u, s.i, col) == b[u][s.i] else ("miss", (s.i, [(h, x[u]) for h, x in shares]))
        return "key"

    def field(s, u):
        out = [s.disk.get(("column", d, g, u)) for d, g in s.D]
        s.need(A_part_missing=all(out))
        return out if all(out) else None

    def passes(s, place, u, field):
        rows = s.entries(field)
        for d, b, x in rows:
            if not x:
                continue
            kind, y = x
            where = [(e, s.holds(e, g), t) for e, g in s.spots(kind + " dealing", (d, s.counted(d)), s.D) for t in s.spots(kind + " view", u, s.views())]
            if kind == "column":
                s.test(column_length=s.w.wellformed(y, s.f + 1),
                       column_root=lambda: any(s.root(e, t, j, s.spread(enumerate(y, 1))) == c[t][j] for e, c, t in where for j in s.spots("column place", place, s.places())))
            elif kind == "miss" and y[0] in s.keys:
                j, pts = y
                col = s.spread([(h, v) for h, (v, _) in pts])
                hit = [(e, c, t) for e, c, t in where if all(s.under(e, c, t, j, h, v, s.spots("miss place", h, s.places())) for h, v in pts)]
                s.test(miss_count=s.enough(pts, s.f + 1), miss_paths=bool(hit), miss_fails=lambda: all(s.root(e, t, j, col) != c[t][j] for e, c, t in hit or where[:1]))
            else:
                return None
        return [x for *_, x in rows]

    def opened(s, u, got):
        out, w = [], s.w
        for n, (d, g) in enumerate(s.D):
            xs = {i: x[n] for i, x in got if x[n]}
            cols = {i: s.spread(enumerate(y, 1)) for i, (k, y) in xs.items() if k == "column"}
            full = {j: {h: w.read({i: c[h] for i, c in cols.items()}, j) for h in s.places()} for j in range(s.N + 1)} if len(cols) == len(xs) else None
            ok = full and (not s.strict("all roots") or all(s.root(d, u, j, full[j]) == s.holds(d, g)[u][j] for j in s.places()))
            out.append(w.read(full[0], 0) if ok else w.const(0))
        return out


def hand(g, d, lie=None, late=(), again=False, unseen=(), untold=()):
    """Dealer d posts, but to the places in unseen, and hands out parts, but to the places in late. Gives the digest and the acknowledgements. Cheaters acknowledge anything."""
    post, parts = g.p[d].deal(lie, again)
    x = Hv(post["body"])
    [p.take(**post) for i, p in g.p.items() if i not in unseen]
    acks = [(h, a) for h in g.all if h not in late for a in [g.p[h].ack(peer=d, digest=x, **g.w.link(g.p[d], g.p[h], parts[h]))] if a]
    [p.see_acks(dealer=d, digest=x, acks=g.w.public(acks)) for i, p in g.p.items() if i not in untold]
    return x, acks


def unshared(w, N, C, cls, how):
    """The post of a cheater, or its acknowledgements, reach f + 1 honest places only. The list is proposed again."""
    g = Group(w, cls, N, C, 2)
    rest = g.good[g.f + 1:]
    L = [(d, hand(g, d, **({"unseen" if how == "post" else "untold": rest} if d == min(C) else {}))[0]) for d in sorted(C | {g.good[0]})]
    return again(g, L, g.good[:g.f + 1])


def ask(g, j, d, x, asker=None):
    more = dict(asker=asker) if asker else {}
    return [(h, g.w.link(g.p[h], g.p[j], v)) for h in g.good + sorted(g.C) for v in [g.p[h].give(peer=j, dealer=d, digest=x, **more)] if v]


def helps(g, claim): return [(h, v[claim["dealer"]]) for h in g.good for v in [g.p[h].convict(**claim)] if v and claim["dealer"] in v]


def repair(g, j, d, x, silent=True):
    """Place j fetches what it lacks from honest holders, and gathers the replies that pass its own test. Cheaters are silent."""
    p = g.p[j]
    got = [y for y in ask(g, j, d, x) if y[0] not in g.C and p.takes(d, x, *y)][:g.f + 1]
    r = got and p.rebuild(dealer=d, shares=got)
    if isinstance(r, dict):
        p.helped(dealer=d, helps=[y for y in helps(g, r) if p.takes_help(d, x, *y)][:g.f + 1])


def start(w, N, C, cls, lie=None, late=(), mend=True, V=2):
    """The list holds the cheaters and one honest dealer. The lowest cheater lies, and the places in late get no part from anybody."""
    g = Group(w, cls, N, C, V)
    g.h, g.c = g.good[0], min(C)
    g.D = [(d, hand(g, d, lie if d == g.c else None, late)[0]) for d in sorted(C | {g.h})]
    g.ok = g.finalize(dict(dealings=g.D))
    if g.ok and mend:
        fill(g)
    return g


def fill(g):
    g.fetch("dealing", g.D)
    for d, x in g.D:
        for j in g.all:
            if j in g.C:
                got = ask(g, j, d, x)
                len(got) > g.f and g.p[j].rebuild(dealer=d, shares=got[:g.f + 1])
            elif g.p[j].L == "G" or not g.p[j].got(d, x):
                repair(g, j, d, x)


def secret(g, u=1): return g.p[g.h].truth["val"][u]
def early(g, u=1): return bool(g.run(u, g.good[:g.f])) and g.w.knows(secret(g, u))      # known at f honest votes
def stuck(g, u=1): return g.ok and all(len(g.run(v, g.good)) == g.T for v in range(1, u)) and not g.seeds(g.run(u, g.good)[:g.T])      # cheaters are silent, and no certificate passes
def slot(g, d): return [x for x, _ in g.D].index(d)


def swap(g, votes, c, d, entry, u=1):
    """A quorum in which cheater c signs another entry for dealing d."""
    own = next(v for v in votes if v["place"] == c)["field"]
    field = own[:slot(g, d)] + ([entry] if entry else []) + own[slot(g, d) + 1:]
    return [g.p[c].vote("notarize", u, b"b", field)] + [v for v in votes if v["place"] not in g.C][:g.T - 1]


def two(g, cert, u=1, votes=None): return len(g.seeds([v for v in votes if v["place"] not in g.C][:g.T], cert)) == 2


def calm(w, N, C, cls, how):
    late = max(set(range(1, N + 1)) - C)
    lie = {"calm": None, "late": None, "cheat": dict(shares=(), box=[(2, late)], off=[]) if cls is Rerun else dict(off=[(2, late, "point")]),
           "empty": dict(off=[("point", 1, min(C))]) if cls is Rerun else dict(off=[(1, min(C), "column")])}[how]
    g = start(w, N, C, cls, lie, late={late} if how in ("late", "cheat") else ())
    for u in (1, 2):
        if early(g, u):
            return False
        votes = g.run(u)
        got = g.seeds(votes[:g.T], votes[-g.T:], [v for v in votes if v["place"] not in C])
        if len(votes) < N or len(got) != 1 or not w.knows(secret(g, u)):
            return False
        if cls is Rerun:
            r = g.p[g.h]
            vals = r.opened(u, [(v["place"], v["field"]) for v in votes[:g.T]])
            items = [v if isval(v) else ("point", [x["field"][n][1][0] for x in votes[:g.T]]) for n, v in enumerate(vals)]
            if {r.short(kind="notarize", view=u, block=b"b", items=items, sigs=[(v["place"], v["sig"]) for v in votes])} != got or (EMPTY in vals) != (how == "empty" and u == 1):
                return False
        [p.restart() for p in g.p.values()]
    return True


def dealt(w, N, C, cls, u):
    """An honest dealing under a dropped rule of the dealer. View u is known at f honest votes, after the views before it."""
    g = start(w, N, C, cls)
    [g.run(v) for v in range(1, u)]
    return w.knows(secret(g, u)) if u > 1 else early(g)


def unfit(w, N, C, cls, how):
    """A corrupt dealer hands out false or missing parts. The cheaters then fall silent."""
    good = sorted(set(range(1, N + 1)) - C)
    j, rest = good[-1], good[:-1]
    lie = {"key": dict(key=good), "points": dict(box=[(2, h) for h in good]) if cls is Rerun else dict(points=good), "helps": dict(helps=rest, box=[(1, j)]), "shares": dict(shares=rest), "omit": dict(omit=[j])}[how]
    g = start(w, N, C, cls, lie, late=() if how in ("key", "points") else {j})
    return stuck(g, 2 if (how, cls) == ("points", Rerun) else 1)


def unacked(w, N, C, cls, how):
    """The list names a dealing that too few honest places hold."""
    g = Group(w, cls, N, C, 2)
    g.h, g.c = g.good[0], min(C)
    g.D = [(d, hand(g, d)[0]) for d in sorted(C | {g.h}) if d != g.c]
    x, acks = hand(g, g.c, late=g.good if how in ("none", "repeat") else ())
    if how in ("other", "twice"):      # a second post, which honest places are not given, or are given after the first
        y = hand(g, g.c, late=g.good if how == "other" else (), again=True)[0]
        x = y if how == "other" else x
    [p.see_acks(dealer=g.c, digest=x, acks=acks * N if how == "repeat" else acks) for p in g.p.values()]
    g.D = sorted(g.D + [(g.c, x)])
    g.ok = g.finalize(dict(dealings=g.D))
    g.ok and fill(g)
    return stuck(g)


def parted(w, N, C, cls):
    """A corrupt dealer hands one post to f + 1 honest places and another to the other f. The first one counts."""
    g = Group(w, cls, N, C, 2)
    g.h, g.c = g.good[0], min(C)
    g.D = [(d, hand(g, d)[0]) for d in sorted(C | {g.h}) if d != g.c]
    x = hand(g, g.c, late=g.good[:g.f])[0]
    hand(g, g.c, late=g.good[g.f:], again=True)
    g.D = sorted(g.D + [(g.c, x)])
    g.ok = g.finalize(dict(dealings=g.D))
    g.ok and fill(g)
    return stuck(g)


def replaced(w, N, C, cls):
    """The f acknowledgements of the cheaters come last, for each post of an honest dealer. Cheaters are then silent."""
    g = Group(w, cls, N, C, 2)
    got = {d: hand(g, d) for d in g.good}
    [g.p[h].see_acks(dealer=d, digest=x, acks=[a for a in acks if a[0] in C]) for d, (x, acks) in got.items() for h in g.good]
    return not g.lead(lambda i: [(d, x) for d, (x, _) in got.items()])


def lost(w, N, C, cls):
    """All places restart between their acknowledgements and the block."""
    g = Group(w, cls, N, C, 2)
    g.h = g.good[0]
    g.D = [(d, hand(g, d)[0]) for d in sorted(C | {g.h})]
    [p.restart() for p in g.p.values()]
    g.ok = g.finalize(dict(dealings=g.D))
    fill(g)
    return stuck(g)


def held_back(w, N, C, cls):
    """A corrupt dealer shows its post to f + 1 honest places only. The list becomes final, and the cheaters fall silent."""
    g = Group(w, cls, N, C, 2)
    g.h, g.c = g.good[0], min(C)
    g.D = [(d, hand(g, d, unseen=g.good[g.f + 1:] if d == g.c else ())[0]) for d in sorted(C | {g.h})]
    g.ok = g.finalize(dict(dealings=g.D))
    fill(g)
    return stuck(g)


def dealer_restarts(w, N, C, cls, how):
    """Honest dealers restart after f parts, or after all acknowledgements, which are lost. Cheaters are silent. No list passes."""
    g, D = Group(w, cls, N, C, 2), []
    for d in g.good:
        post, parts = g.p[d].deal()
        x, first = Hv(post["body"]), g.good[:g.f] if how == "parts" else g.good
        [p.take(**post) for p in g.p.values()]
        acks = [(h, g.p[h].ack(peer=d, digest=x, **parts[h])) for h in first]
        g.p[d].restart()
        post, parts = g.p[d].deal()
        acks = acks * (how == "parts") + [(h, a) for h in g.good if how != "parts" or h not in first for a in [g.p[h].ack(peer=d, digest=x, **parts[h])] if a]
        [p.see_acks(dealer=d, digest=x, acks=acks) for p in g.p.values()]
        D.append((d, x))
    return not any(g.finalize(dict(dealings=list(S)), g.good) for S in combinations(D, g.f + 1))


def asker_restarts(w, N, C, cls, how):
    """A late place restarts while shares, points or help points lie in its memory, and asks again."""
    j = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, cls, dict(box=[(1, j)]) if how == "convict" else None, late={j}, mend=False)
    got = {d: ask(g, j, d, x) for d, x in g.D}
    if how == "convict":
        helps(g, g.p[j].rebuild(dealer=g.c, shares=[y for y in got[g.c] if y[0] not in C][:g.f + 1]))
    g.p[j].restart()
    fill(g)
    return stuck(g)


def read_late(w, N, C, cls):
    """One late read of an honest dealer beside f - 1 cheaters gives the values of its dealing."""
    g = Group(w, cls, N, sorted(C)[1:], 2)
    g.h = g.good[0]
    g.D = [(d, hand(g, d)[0]) for d in sorted(g.C | set(g.good[:2]))]
    assert g.finalize(dict(dealings=g.D))
    fill(g)
    g.p[g.h].read_disk()
    return w.knows(secret(g))


def long_columns(w, N, C):
    """Columns of degree f + 1 at all places but f + 1 honest ones. These and the cheaters open a value, and the others show a miss."""
    g = start(w, N, C, Columns, dict(zeros=sorted(set(range(1, N + 1)) - C)[:(N - 1) // 3 + 1]))
    hon, t, n = g.run(1, g.good), g.p[g.c].truth, slot(g, g.c)
    lie = lambda c, own: g.p[c].vote("notarize", 1, b"b", own[:n] + [("column", [t["col"][1][c][h] for h in range(1, g.f + 3)])] + own[n + 1:])
    return len(g.seeds(hon[:g.T], hon[:g.f + 1] + [lie(c, g.p[c].field(1)) for c in sorted(C)])) == 2


def asked(w, N, C, cls, how):
    """A cheater asks in the name of honest places, or on a dealing that does not count."""
    g = start(w, N, C, cls)
    if how == "name":
        [ask(g, g.c, g.h, dict(g.D)[g.h], j) for j in g.good]
        return w.knows(secret(g))
    ask(g, g.c, g.good[1], hand(g, g.good[1])[0])
    return early(g) or w.knows(g.p[g.good[1]].truth["val"][1])


def rebuilt(w, N, C, cls, how):
    """A late honest place is given false or too few shares or points."""
    j = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, cls, late={j}, mend=False)
    got = ask(g, j, g.h, dict(g.D)[g.h])
    bend = lambda v: w.add(v, w.const(1)) if cls is Rerun else {u: (w.add(x, w.const(1)), path) for u, (x, path) in v.items()}
    mine = {"false": got[:g.f] + [(g.c, bend(dict(got)[g.c]))], "few": got[:g.f], "true": got[:g.f + 1]}[how]
    done = g.p[j].rebuild(dealer=g.h, shares=mine)
    if cls is Rerun:
        fill(g)
        return early(g)
    keep = {k: v for k, v in g.p[j].disk.items() if done and k[:2] == ("column", g.h)}      # it has taken its column, and takes no other
    fill(g)
    g.p[j].disk.update(keep)
    return stuck(g)


def accused(w, N, C, how):
    """Cheaters accuse the honest dealer, or draw more than the help points of a convicted one."""
    j = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, Rerun, dict(box=[(1, j)]) if how == "all" else None, late={j} if how == "all" else ())
    own, b = ask(g, g.c, g.h, dict(g.D)[g.h])[:g.f + 1], g.p[g.c].holds(g.h, dict(g.D)[g.h])
    made = [(h, w.const(h)) for h, _ in own]
    forged = dict(b, share={g.c: {h: g.p[g.c].hash("share", g.h, g.c, h, v) for h, v in made}})
    claim = {"made up": dict(place=g.c, shares=made), "repeat": dict(place=g.c, shares=own[:1] * (g.f + 1)), "few": dict(place=g.c, shares=own[:g.f]), "other key": dict(place=j, shares=own),
             "no miss": dict(place=g.c, shares=own), "own hashes": dict(place=g.c, shares=made, hashes=forged), "all": None}[how]
    claim and helps(g, dict(claim, dealer=g.h))
    return w.knows(secret(g))


def unhelped(w, N, C, how):
    """A cheated place takes false or too few help points, so its votes fail."""
    j = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, Rerun, dict(box=[(1, j)]), late={j}, mend=False)
    got = helps(g, g.p[j].rebuild(dealer=g.c, shares=ask(g, j, g.c, dict(g.D)[g.c])[:g.f + 1]))
    took = g.p[j].helped(dealer=g.c, helps=got[:g.f] + ([(g.c, {u: w.const(u) for u in (1, 2)})] if how == "false" else []))
    [repair(g, j, d, x) for d, x in g.D if d != g.c or not took]
    return stuck(g)


def voided(w, N, C, how):
    """One cheater signs a false entry for the honest dealing, which then counts as empty."""
    g = start(w, N, C, Rerun)
    one, votes = g.run(1), g.run(2)
    c, n, i = g.c, slot(g, g.h), g.good[-1]
    point = lambda vs, p, k=n: next(v for v in vs if v["place"] == p)["field"][k][1][0][1]
    help_ = [(x, g.p[x].got(g.h, dict(g.D)[g.h])["helps"][2]) for x in sorted(C)]
    entry = {"false": ("point", [(c, w.const(7))]), "place": ("point", [(c, point(votes, i))]), "view": ("point", [(c, point(one, c))]), "kind": ("point", [help_[0]]),
             "dealing": ("point", [(c, point(votes, c, slot(g, c)))]), "few": ("help", help_), "repeat": ("help", help_ + help_[:1]), "help": ("help", help_ + [(i, w.const(7))]),
             "help place": ("help", help_ + [(i, help_[0][1])]), "other": ("point", [(g.h, point(votes, g.h))]), "none": None}[how]
    if how == "none":      # the entries after it move up, so the last dealing lacks one
        return two(g, swap(g, votes, c, g.D[-1][0], None, 2), votes=votes)
    return two(g, swap(g, votes, c, g.h, entry, 2), votes=votes)


def crooked(w, N, C, cls, how):
    """A corrupt dealer whose points, help points or columns do not fit. Two quorums open it."""
    c, i = min(C), min(set(range(1, N + 1)) - C)
    g = start(w, N, C, cls, dict(off=[(how, 1, i if how == "help" else c)] if cls is Rerun else [(1, c, how)]))
    votes, t = g.run(1), g.p[c].truth
    entry = ("help", [(h, t["pts"][1]["help"][h]) for h in g.good[:g.f + 1]]) if how == "help" else ("point", [(c, t["pts"][1]["point"][c])]) if cls is Rerun else \
        ("column", [t["col"][1][c][h] for h in range(1, g.f + 2)])
    return two(g, swap(g, votes, c, c, entry), votes=votes)


def shorts(w, N, C, how):
    """Short certificates with a second seed."""
    g = start(w, N, C, Rerun)
    votes, r, n = g.run(1), g.p[g.good[1]], slot(g, g.h)
    vals, pts = r.opened(1, [(v["place"], v["field"]) for v in votes[:g.T]]), [v["field"][n][1][0] for v in votes[:g.T]]
    item = {"value": w.const(7), "junk": ("point", [(h, w.const(h * h * h)) for h, _ in pts]), "few": ("point", pts[:-1]), "true": ("point", pts),
            "moved": ("point", [(h, v) for (h, _), (_, v) in zip(pts, pts[1:] + pts[:1])]), "unsigned": vals[n], "cut": None}[how]
    s = r.short(kind="notarize", view=1, block=b"b", items=vals[:-1] if how == "cut" else vals[:n] + [item] + vals[n + 1:], sigs=[(v["place"], v["sig"]) for v in votes if how != "unsigned"])
    return s is not None and {s} != g.seeds(votes[:g.T])


def as_shares(w, N, C, how):
    """A cheater names f + 1 true shares of its own key as points of the view that has the number of its place, in a vote or in a verdict of empty."""
    g, u = start(w, N, C, Rerun, V=4), min(C)
    votes, r, n = [g.run(v) for v in range(1, u + 1)][-1], g.p[g.good[1]], slot(g, g.h)
    vals, item = r.opened(u, [(v["place"], v["field"]) for v in votes[:g.T]]), ("share", sorted(ask(g, u, g.h, dict(g.D)[g.h]), key=lambda x: x[0] != u)[:g.f + 1])
    if how == "vote":
        return two(g, swap(g, votes, u, g.h, item, u), votes=votes)
    s = r.short(kind="notarize", view=u, block=b"b", items=vals[:n] + [item] + vals[n + 1:], sigs=[(v["place"], v["sig"]) for v in votes])
    return s is not None and {s} != g.seeds(votes[:g.T])


def zeroed(w, N, C, how):
    """On columns, one cheater signs a false column or a false miss, and the dealing counts as 0. The dealing of the cheater has a true miss in view 1."""
    j = max(set(range(1, N + 1)) - C)
    g = start(w, N, C, Columns, dict(off=[(1, j, "point")]))
    one, votes = g.run(1), g.run(2)
    c, d, u = g.c, g.c if how == "miss view" else g.h, 1 if how == "miss dealing" else 2
    of = lambda vs, p, e=d: next(v for v in vs if v["place"] == p)["field"][slot(g, e)]
    own = [(h, x[2]) for h, x in ask(g, c, g.h, dict(g.D)[g.h])]
    entry = {"false": ("column", [w.const(h * h) for h in range(g.f + 1)]), "place": of(votes, j), "view": of(one, c), "dealing": of(votes, c, c), "none": None,
             "made up": ("miss", (c, [(h, (w.const(h * h), x[1])) for h, x in own[:g.f + 1]])), "few": ("miss", (c, own[:g.f])), "repeat": ("miss", (c, own[:1] * (g.f + 1))),
             "moved": ("miss", (c, [(h, x) for (h, _), (_, x) in zip(own[:g.f + 1], own[1:])])), "true": ("miss", (c, own[:g.f + 1])), "miss view": of(one, j), "miss dealing": of(one, j, c)}[how]
    vs = one if u == 1 else votes
    return two(g, swap(g, vs, c, g.D[-1][0] if how == "none" else d, entry, u), votes=vs)


F, G = Rerun, Columns
honest = [p for cls in (F, G) for how in ("calm", "late", "cheat", "empty") for p in sizes(calm, cls, how)]
table = (("F fresh value", "F: one value for all views: a later value is known", sizes(dealt, F, 2)), ("F pad names view", "F: one pad for all views: the same", sizes(dealt, F, 2)),
         ("F fresh key", "F: one key for all places: known early", sizes(dealt, F, 1)), ("F degree of keys", "F: keys shared below degree f: the same", sizes(dealt, F, 1)),
         ("F degree of points", "F: points of degree f: the same", sizes(dealt, F, 1)),
         ("F ack key, F ack points", "F: a false key is acknowledged: a stall", sizes(unfit, F, "key")), ("F ack points", "F: false points under a true key: a stall", sizes(unfit, F, "points")),
         ("F ack helps", "F: false help points: a cheated place stalls", sizes(unfit, F, "helps")), ("F ack shares", "F: false shares of keys: a late place stalls", sizes(unfit, F, "shares")),
         ("F ack each key", "F: no key for a late place: the same", sizes(unfit, F, "omit")), ("F stored first", "F: parts lost at a restart: a stall", sizes(lost, F)),
         ("F acks", "F: f acknowledgements: a stall", sizes(unacked, F, "none")), ("F acks distinct", "F: repeated acknowledgements: a stall", sizes(unacked, F, "repeat")),
         ("F ack names post", "F: acknowledgements of another post: a stall", sizes(unacked, F, "other")), ("F one post, F filed under digest", "F: a second post replaces the parts: a stall", sizes(unacked, F, "twice")),
         ("F filed under digest", "F: parts of another post are read: a stall", sizes(parted, F)), ("F keeps passing acks", "F: f acknowledgements replace T: no list", sizes(replaced, F)),
         ("G keeps passing acks", "G: f acknowledgements replace T: no list", sizes(replaced, G)),
         ("A serve proposed", "F, G: a list with a post that f places lack is proposed again: no list", sizes(unshared, F, "post") + sizes(unshared, G, "post")),
         ("A serve acknowledgements", "F, G: the same with acknowledgements", sizes(unshared, F, "acks") + sizes(unshared, G, "acks")),
         ("A serve", "F: a post is held back from f places: a stall", sizes(held_back, F)), ("F parts stored", "F: dealers lose their parts at a restart: no list", sizes(dealer_restarts, F, "parts")),
         ("F parts erased", "F: parts stay: one late read gives the values of a dealing", sizes(read_late, F)), ("F repeat ack", "F: no second acknowledgement: no list", sizes(dealer_restarts, F, "acks")),
         ("F repeat give", "F: no second share: a stall", sizes(asker_restarts, F, "give")), ("F repeat convict", "F: no second help: a stall", sizes(asker_restarts, F, "convict")),
         ("F own point", "F: the point of another voter at its place: two seeds", sizes(voided, "other")), ("F short count", "F: a short certificate that leaves out a dealing: two seeds", sizes(shorts, "cut")),
         ("A serve", "G: a post is held back from f places: a stall", sizes(held_back, G)), ("G parts stored", "G: dealers lose their parts at a restart: no list", sizes(dealer_restarts, G, "parts")),
         ("G parts erased", "G: parts stay: one late read gives the values of a dealing", sizes(read_late, G)), ("G repeat ack", "G: no second acknowledgement: no list", sizes(dealer_restarts, G, "acks")),
         ("G repeat give", "G: no second point: a stall", sizes(asker_restarts, G, "give")), ("G column length", "G: columns of degree f + 1: two seeds", sizes(long_columns)),
         ("F asker", "F: shares go to another asker: known with no vote", sizes(asked, F, "name")),
         ("F rebuild hashes", "F: a false share makes a late place show shares: known early", sizes(rebuilt, F, "false")), ("F rebuild count", "F: f shares do the same", sizes(rebuilt, F, "few")),
         ("F show on a miss", "F: shares are shown with no miss: the same", sizes(rebuilt, F, "true")),
         ("F convict hashes", "F: made-up shares convict an honest dealer: known with no vote", sizes(accused, "made up")), ("F convict count", "F: one share many times, or f shares: the same", sizes(accused, "repeat") + sizes(accused, "few")),
         ("F convict place", "F: shares of the key of another place: the same", sizes(accused, "other key")), ("F convict miss", "F: true shares with no miss: the same", sizes(accused, "no miss")),
         ("F counted post", "F: hashes from the accuser: the same", sizes(accused, "own hashes")), ("F help one dealing", "F: help points of all dealings: the same", sizes(accused, "all")),
         ("F take hashes", "F: false help points are taken: a stall", sizes(unhelped, "false")), ("F take count", "F: f help points are taken: a stall", sizes(unhelped, "few")),
         ("F vote hash", "F: a false point or help point: two seeds", sizes(voided, "false") + sizes(voided, "help")),
         ("F at place", "F: a point of another place, in a vote or a verdict: two seeds", sizes(voided, "place") + sizes(voided, "help place") + sizes(shorts, "moved")),
         ("F at view", "F: a point of another view: two seeds", sizes(voided, "view")), ("F at kind", "F: a help point as point: two seeds", sizes(voided, "kind")), ("F vote kind", "F: shares of a key in a vote: two seeds", sizes(as_shares, "vote")),
         ("F at dealing", "F: a point of another dealing: two seeds", sizes(voided, "dealing")), ("F help count", "F: f help points, or one twice: two seeds", sizes(voided, "few") + sizes(voided, "repeat")),
         ("F vote count", "F: a vote that leaves out a dealing: two seeds", sizes(voided, "none")),
         ("F rerun", "F: no rerun: two seeds", sizes(crooked, F, "point")), ("F rerun both kinds", "F: a rerun on points only: two seeds", sizes(crooked, F, "help")),
         ("F short rerun", "F: a short certificate with a false value: two seeds", sizes(shorts, "value")), ("F empty hash", "F: a verdict of empty on made-up points: two seeds", sizes(shorts, "junk")),
         ("F empty count", "F: the same on 2f points", sizes(shorts, "few")), ("F empty fails", "F: the same on true points", sizes(shorts, "true")), ("F empty kind", "F: the same on shares of a key", sizes(as_shares, "short")),
         ("G fresh polynomial", "G: one polynomial for all views: a later value is known", sizes(dealt, G, 2)), ("G degree", "G: degree f across places: known early", sizes(dealt, G, 1)),
         ("G ack paths", "G: false points are acknowledged: a stall", sizes(unfit, G, "points")), ("G ack each column", "G: no points for one column: a stall", sizes(unfit, G, "omit")),
         ("G stored first", "G: points lost at a restart: a stall", sizes(lost, G)), ("G acks", "G: f acknowledgements: a stall", sizes(unacked, G, "none")),
         ("G acks distinct", "G: repeated acknowledgements: a stall", sizes(unacked, G, "repeat")), ("G ack names post", "G: acknowledgements of another post: a stall", sizes(unacked, G, "other")),
         ("G one post, G filed under digest", "G: a second post replaces the points: a stall", sizes(unacked, G, "twice")), ("G asker", "G: points go to another asker: known with no vote", sizes(asked, G, "name")),
         ("G take paths", "G: a false point is taken: a stall", sizes(rebuilt, G, "false")), ("G take count", "G: f points are taken: a stall", sizes(rebuilt, G, "few")),
         ("G column root", "G: a false column: two seeds", sizes(zeroed, "false")), ("G column place", "G: a column of another place: two seeds", sizes(zeroed, "place")),
         ("G column view", "G: a column of another view: two seeds", sizes(zeroed, "view")), ("G column dealing", "G: a column of another dealing: two seeds", sizes(zeroed, "dealing")),
         ("G vote count", "G: a vote that leaves out a dealing: two seeds", sizes(zeroed, "none")),
         ("G miss paths", "G: a miss on made-up points: two seeds", sizes(zeroed, "made up")), ("G miss count", "G: a miss on f points, or on one point: two seeds", sizes(zeroed, "few") + sizes(zeroed, "repeat")),
         ("G miss place", "G: a miss on points at other places: two seeds", sizes(zeroed, "moved")), ("G miss fails", "G: a miss on points that give the root: two seeds", sizes(zeroed, "true")),
         ("G miss view", "G: a miss of another view: two seeds", sizes(zeroed, "miss view")), ("G miss dealing", "G: a miss of another dealing: two seeds", sizes(zeroed, "miss dealing")),
         ("G all roots", "G: no test of all roots: two seeds", sizes(crooked, G, "column")))
idle = tuple(x for L, cls in (("F", F), ("G", G)) for x in ((L + " one post", L + ": one post for a dealer alone", sizes(unacked, cls, "twice")),
                                                            (L + " give counted", L + ": answers on counted dealings only", sizes(asked, cls, "other")))) + \
    (("F ack key", "F: the hash of the key alone", sizes(unfit, F, "key")), ("F short signatures", "F: signatures in a short certificate", sizes(shorts, "unsigned")),
     ("G filed under digest", "G: filing by digest alone", sizes(parted, G) + sizes(unacked, G, "twice")))
