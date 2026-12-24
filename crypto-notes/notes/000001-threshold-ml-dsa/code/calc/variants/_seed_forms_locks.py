"""Tables I, J and K of proofs/seed-forms.md: boxed shares, squares under one check, and lattice IBE.

Key generation, sharings, the sumcheck, the engine and FHE are ideal. IBE runs on scalars, which show what a key is and hide nothing from a solver on images. No play runs such a solver.
On scalars one repeated mask gives the whole trapdoor, where over the ring it gives one combination of its columns. Two answers or shares with no hidden pad give a point by reduction in dimension 2, which no play shows over the ring.
"""
from _seed_forms_parts import *


class Voter(Node):
    """A place of a chain whose votes carry a field that no seed reads."""
    def field(s, view): return 0
    def passes(s, place, view, field): return field
    def opened(s, view, got): return []


def chain(w, cls, N, C, **k):
    g = Group(w, cls, N, C, **k)
    for p in g.p.values():
        p.D = [(0, b"")]
    return g


def ideal(w, g, secret, *label):
    """A sharing at degree f whose points at the cheaters are public numbers. Gives the points."""
    base = {0: secret} | {c: w.const(w.number("point", c, *label)) for c in g.C}
    return {i: w.read(base, i) for i in g.all}


# Table I

class Box(Voter):
    def pad(s, key, o, h, u): return s.w.draw(key, "pad", s.tag(), (o, h) if s.w.has("I pad names ends") else 0, u if s.w.has("I pad names view") else 0)
    def mark(s, o, h, u, x): return Hv("padhash", s.tag(), o, h if s.w.has("I hash names holder") else 0, u, x)
    def lid(s, o, u, boxkey): return s.w.draw(s.w.key("box", s.tag(), o, u, boxkey), "lid")
    def lasting(s, h): return s.disk["pair"][h]      # one key for both directions, where the rule on keys is dropped

    def box(s, junk=False, cts=None):
        """Makes pair keys, boxes the shares in memory and erases. Gives the post, and the keys for links where they do not travel in the post."""
        w, n, one = s.w, s.T if s.w.has("I degree") else s.f + 1, s.fresh()
        if "shares" not in s.mem:
            return None, {}
        coins = {h: s.fresh() if s.keeps("I coins each place") or s.corrupt else one for h in s.keys}
        enc = {h: w.encaps(s.keys[h][1], coins[h]) for h in s.keys}
        key = {h: K if w.has("I key each way") or h == s.i else s.lasting(h) for h, (_, K) in enc.items()}
        def make():
            out = []
            for u, share in enumerate(s.mem["shares"], 1):
                x = {h: s.pad(key[h], s.i, h, u) for h in s.keys}
                low = {h: x[h] for h in range(1, n + 1)}
                out.append(dict(box=w.add(w.const(7) if junk else share, s.lid(s.i, u, w.read(low, 0))), fix={h: w.sub(w.read(low, h), x[h]) for h in x if h not in low},
                                marks={h: s.mark(s.i, h, u, x[h]) for h in x}))
            return dict(views=out, cts=cts or {h: c for h, (c, _) in enc.items() if w.has("I keys in post") or h == s.i})
        post = s.post("boxes", make)
        if not s.keeps("I erase share"):
            s.disk["shares"] = s.mem["shares"]
        if not s.keeps("I erase keys"):
            s.disk["out"] = key
        if not s.keeps("I erase coins"):
            s.disk["coins"] = coins
        del s.mem["shares"]
        return post, {} if w.has("I keys in post") else key

    @step()
    def slices(s):
        """Step 9 of the base. The slices lie in memory."""
        if "slices" not in s.mem:
            raise Refused("no state")
        s.need(I_box_before_slices=("post", "boxes") in s.disk)
        return s.i, s.signs("slices")

    @step("root", "slices")
    def sign_root(s, root, slices):
        """The root hashes keys that open from the slices of T places."""
        if len({i for i, x in slices if s.signed(i, x, "slices")}) < s.T:
            raise Refused("no keys")
        s.need(I_box_first=("post", "boxes") in s.disk)
        return s.i, s.signs("root", root)

    def took(s, place, kind, body):
        s.disk["boxes", place] = body
        return True

    def inward(s, o):
        b = s.disk.get(("boxes", o))
        if b and o != s.i and not s.w.has("I key each way"):
            return s.lasting(o)
        return b and (s.w.decaps(s.dk, b["cts"][s.i]) if s.i in b["cts"] else s.disk.get(("in", o)))

    def field(s, view):
        out = {o: s.pad(k, o, s.i, view) for o in s.keys for k in [s.inward(o)] if k}
        return out if s.keeps("I no wait") or s.corrupt or len(out) == s.N else None

    def turn(s):
        """The next epoch starts. The old description stays in the store."""
        s.disk["desc", s.desc["epoch"]] = s.desc
        s.describe(dict(s.desc, epoch=s.desc["epoch"] + 1))
        s.D = [(0, b"")]

    @step("view", "votes", "epoch?")
    def release(s, view, votes, epoch=None):
        now, then = s.desc, s.disk.get(("desc", epoch)) if s.keeps("I after the epoch") else None
        s.desc, s.dsc = then or now, Hv("dsc", then or now)
        try:
            s.need(I_certificate=lambda: s.certificate(votes=votes) is not None, I_certificate_view=all(v["view"] == view for v in votes))
            pads = s.field(view) if s.keeps("I pads held now") else s.disk.setdefault(("sent", view), s.field(view))
        finally:
            s.desc, s.dsc = now, Hv("dsc", now)
        return dict(place=s.i, field=pads) if s.keeps("I release on certificate") else None

    @step("view", "votes", "pk?")
    def unbox(s, view, votes, pk=None):
        """Gives the secret, or None. The key of the view comes from the final chain."""
        w, n, got = s.w, s.T if s.w.has("I degree") else s.f + 1, {}
        pk = s.disk["pk"][view] if s.keeps("I key from chain") or pk is None else pk
        if not s.keeps("I skip owner") and not all(("boxes", o) in s.disk for o in s.keys):
            return None
        for o in s.keys:
            if b := s.disk.get(("boxes", o)):
                b, pts = b["views"][view - 1], []
                for v in votes:
                    h, x = v["place"], v["field"].get(o)
                    ok = x and w.wellformed([x], 1) and (not s.keeps("I pad hash") or s.mark(o, h, view, x) in (b["marks"].values() if not w.has("I hash names holder") else [b["marks"][h]]))
                    if ok and (h not in dict(pts) or not s.keeps("I distinct holders")) and len(pts) < n:
                        pts.append((h, w.add(x, b["fix"].get(h, w.const(0)))))
                if len(pts) == n:
                    got[o] = w.sub(b["box"], s.lid(o, view, w.read(dict(pts), 0)))
        tries = list(combinations(got, s.f + 1))
        for S in tries if s.keeps("I search") else tries[:1]:
            x = w.read({o: got[o] for o in S}, 0)
            if not s.keeps("I key test") or Hv("pk", x) == pk:
                return x


def boxed(w, N, C, junk=False, late=None, silent=False, copy=False, first=None):
    """Two keys are made and boxed. A late place misses what travels on links. first(g, make) acts before the boxing, and make(i) boxes at one place."""
    g = chain(w, Box, N, C, V=2)
    src = w.rng.bytes(32)
    g.secret = {u: w.draw(src, u) for u in (1, 2)}
    g.pts = {u: ideal(w, g, x, "share", u) for u, x in g.secret.items()}
    pair = {(i, j): w.link(g.p[i], g.p[j], w.rng.bytes(32)) for i, j in combinations(g.all, 2)}
    for i, p in g.p.items():
        p.mem.update(shares=[g.pts[u][i] for u in (1, 2)], slices=True)
        p.disk.update(pk={u: Hv("pk", x) for u, x in g.secret.items()}, **({} if w.has("I key each way") else dict(pair={j: pair[min(i, j), max(i, j)] for j in g.all if j != i})))
    def make(i):
        post, keys = g.p[i].box(junk and i in C, g.posts[g.good[0]]["body"]["cts"] if copy and i in C else None)
        [g.p[h].disk.update({("in", i): w.link(g.p[i], g.p[h], k)}) for h, k in keys.items() if h != late]
        g.posts |= {i: post} if post else {}
    g.posts, g.slices = {}, lambda: [x for p in g.p.values() for x in [p.slices()] if x]
    first and first(g, make)
    [make(i) for i in g.good + ([] if silent else sorted(C)) if i not in g.posts]
    [p.take(**x) for p in g.p.values() for x in g.posts.values()]
    g.open = lambda u, votes, **m: g.p[g.good[0]].unbox(view=u, votes=votes, **m)
    return g


def false_pads(g, votes, how):
    """The votes of the cheaters come first, with pads that are made up, or that an honest holder has shown."""
    lie = lambda v: dict(v, field={o: g.w.const(o + 9) if how == "junk" else next(y for y in votes if y["place"] not in g.C)["field"][o] for o in v["field"]})
    return [lie(v) for v in votes if v["place"] in g.C] + [v for v in votes if v["place"] not in g.C]


def box_calm(w, N, C, **k):
    g = boxed(w, N, C, junk=True, **k)
    if not all(g.p[h].sign_root(root=b"r", slices=g.slices()) for h in g.good):
        return False
    for u in (1, 2):
        g.run(u, g.good[:g.f])
        early, votes = w.knows(g.secret[u]), g.run(u)
        if early or not all(same(g.open(u, v), g.secret[u]) for v in (votes, false_pads(g, votes, "junk"), false_pads(g, votes, "copy"))):
            return False
    return True


def box_early(w, N, C, how, **k):
    """The key shows at one release, with no vote, at the release of the view before, or at a late read of one honest disk."""
    g = boxed(w, N, C, **k)
    ask = lambda u, votes: [w.show(g.p[h].release(view=u, votes=votes)) for h in g.good]
    {"one": lambda: g.run(1, g.good[:1]), "last": lambda: g.run(1, g.good[-1:]), "view": lambda: g.run(1), "read": g.p[g.good[0]].read_disk, "none": lambda: None,
     "bare": lambda: ask(1, []), "other": lambda: ask(2, g.run(1)[:g.T])}[how]()
    return w.knows(g.secret[2 if how in ("view", "other") else 1])


def box_stall(w, N, C, how):
    """All places vote, and an honest reader gets no key, or a false one."""
    g = boxed(w, N, C, junk=how in ("boxes", "false", "key"), late=max(set(range(1, N + 1)) - C) if how == "late" else None, silent=how == "silent")
    if how == "unsigned":
        [g.p[g.good[0]].take(**dict(x, body=dict(x["body"], views=[dict(b, box=w.const(3)) for b in x["body"]["views"]]))) for x in g.posts.values()]
    votes = g.run(1, g.good if how == "silent" else None)
    r = g.p[g.good[0]]
    r.keys = dict(sorted(r.keys.items(), key=lambda kv: kv[0] not in C))      # the boxes of cheaters are tried first
    more = dict(pk=Hv("pk", w.read({c: w.const(7) for c in C} | {g.good[1]: g.pts[1][g.good[1]]}, 0))) if how == "key" else {}
    votes = [votes[0]] * N + votes if how == "repeat" else votes
    x = g.open(1, false_pads(g, votes, "junk" if how == "late" else how) if how in ("junk", "copy", "late") else votes, **more)
    return x is not None and not same(x, g.secret[1]) if how in ("false", "key") else x is None


def box_lag(w, N, C, how="lag"):
    """Cheaters sign junk pads beside f + 1 honest votes. The other honest places get the certificate first and cast no vote. They are asked in the next epoch, or one of them gets posts late."""
    g = boxed(w, N, C, junk=how != "lag")
    late, h = g.good[g.f + 1:], g.p[g.good[g.f + 1]]
    kept = {o: h.disk.pop(("boxes", o)) for o in [o for o in g.good if o != h.i][:g.f + 1] if how == "posts"}
    cert = [g.p[c].vote("notarize", 1, b"b", {o: w.const(o + 9) for o in g.all}) for c in sorted(C)] + [w.public(g.p[i].cast(kind="notarize", view=1, block=b"b")) for i in g.good[:g.f + 1]]
    [p.enter(votes=cert) for p in g.p.values()]
    how == "epoch" and [g.p[i].turn() for i in late]
    ask = lambda who: [x for i in who for x in [w.public(g.p[i].release(view=1, votes=cert, epoch=1))] if x]
    out = ask(late)
    h.disk.update({("boxes", o): b for o, b in kept.items()})
    return g.open(1, cert + out + ask([h.i])) is None and w.knows(g.secret[1])


class Tail(Voter):
    """Votes of Varve under Table J and under FHE: a field is a point of degree 2f, tested on the table."""
    def field(s, view): return s.disk["tail"]
    def fits(s, place, x): return Hv("entry", place, x) == s.disk["table"][place]
    def passes(s, place, view, field): return field if s.fits(place, field) or not s.keeps("J field passes") else None

    @step("votes")
    def tail(s, votes):
        pts = {v["place"]: v["field"] for v in votes if s.fits(v["place"], v["field"])}
        return s.w.read(dict(list(pts.items())[:s.T]), 0) if len(pts) >= s.T else None


def untested(w, N, C, calm=False):
    """Junk fields stand beside f + 1 honest ones. A place that has left the view casts no vote on it."""
    g, k = chain(w, Tail, N, C), w.rng.bytes(32)
    coef = [w.draw(k, l) for l in range(g.T)]
    for i, p in g.p.items():
        p.disk.update(tail=w.poly(coef, i), table={j: Hv("entry", j, w.poly(coef, j)) for j in g.all})
    [w.show(g.p[c].disk["tail"]) for c in C]
    cast = lambda who: [w.public(g.p[h].cast(kind="notarize", view=1, block=b"b")) for h in who]
    cert = [g.p[c].vote("notarize", 1, b"b", w.const(9)) for c in sorted(C)] + cast(g.good[:g.f + 1])
    [p.enter(votes=cert) for p in g.p.values()]
    got = g.p[g.good[0]].tail(votes=cert + cast([h for h in g.good[g.f + 1:] if g.p[h].at < 1]))
    return same(got, coef[0]) if calm else got is None and w.knows(coef[0])


def box_root(w, N, C, ahead):
    """f + ahead honest places box. The others are asked for slices and for a signature on the root of the keys, and restart before they box."""
    sigs = {}
    def first(g, make):
        [make(h) for h in g.good[:g.f + ahead]]
        got = g.slices()
        sigs.update(x for h in g.good for x in [g.p[h].sign_root(root=b"r", slices=got)] if x)
        [g.p[h].restart() for h in g.good[g.f + ahead:]]
    g = boxed(w, N, C, junk=True, first=first)
    return len(sigs) + g.f >= g.T and g.open(1, g.run(1)) is None


honest = sizes(box_calm) + sizes(box_calm, copy=True) + sizes(untested, True)
table = [("I key each way, I pad names ends", "I: one pad serves both boxes of a pair: the key shows at one release", sizes(box_early, "one")),
         ("I pad names view", "I: one release opens the boxes of the next view", sizes(box_early, "view")), ("I degree", "I: box keys at degree f: the key shows at one release", sizes(box_early, "one")),
         ("I coins each place", "I: one coin for all holders: the key shows with no vote", sizes(box_early, "none")),
         ("I certificate", "I: pads leave with no certificate: the same", sizes(box_early, "bare")), ("I certificate view", "I: on a certificate of the view before: the same", sizes(box_early, "other")),
         ("I key each way", "I: one lasting key for a pair: a late read of one disk gives the key", sizes(box_early, "read")), ("I erase keys", "I: keys of others stay: the same", sizes(box_early, "read")),
         ("I erase coins", "I: coins stay: the same", sizes(box_early, "read")), ("I erase share", "I: the share stays: the same", sizes(box_early, "read")),
         ("I release on certificate", "I: pads leave with votes only: the adversary alone reads the key", sizes(box_lag)),
         ("I after the epoch", "I: no release after the epoch: the same", sizes(box_lag, "epoch")), ("I pads held now", "I: the first pads are sent again: the same", sizes(box_lag, "posts")),
         ("J field passes", "J and under FHE: votes whose fields meet no test: the adversary alone reads the tail", sizes(untested)), ("I keys in post", "I: keys on links, and a late holder: no key opens", sizes(box_stall, "late")),
         ("I box first, I box before slices", "I: slices leave and the root is signed before the box: no key opens", sizes(box_root, 0)),
         ("I no wait", "I: votes wait for a silent owner: no key opens", sizes(box_stall, "silent")), ("I skip owner", "I: the reader waits for it: the same", sizes(box_stall, "silent")),
         ("A post signature", "I: unsigned boxes: no key opens", sizes(box_stall, "unsigned")), ("I pad hash", "I: false pads: no key opens", sizes(box_stall, "junk")),
         ("I hash names holder", "I: pads of another holder: no key opens", sizes(box_stall, "copy")), ("I distinct holders", "I: one holder many times: no key opens", sizes(box_stall, "repeat")),
         ("I search", "I: the first shares only: no key opens", sizes(box_stall, "boxes")),
         ("I key test", "I: a false secret is taken", sizes(box_stall, "false")), ("I key from chain", "I: a key from the message: the same", sizes(box_stall, "key"))]
idle = [("I pad names ends", "the names of both ends in a pad alone", sizes(box_early, "one") + sizes(box_early, "last") + sizes(box_early, "one", copy=True)),
        ("I box first", "the box before the root alone", sizes(box_root, 0) + sizes(box_root, 1)), ("I box before slices", "the box before the slices alone", sizes(box_root, 0) + sizes(box_root, 1))]


# Table J

class Batch:
    """The ideal dealing and extraction of one batch. Each value follows from the batch seeds of all places."""

    def __init__(b, w, g):
        b.w, b.g, b.name, b.L, b.cache, b.proofs = w, g, Hv("batch", g.dsc), g.N - g.f, {}, {}
        b.seed = {i: p.fresh() for i, p in g.p.items()}
        y = {i: w.draw(k, "y") for i, k in b.seed.items()}      # drawn first, so that masks are eliminated first
        b.alpha = [w.add(*[w.times(w.power(i, l), v) for i, v in y.items()]) for l in range(b.L)]
        b.a = [ideal(w, g, x, "a", l) for l, x in enumerate(b.alpha)]
        b.true = [w.K.mul(x[1], x[1]) for x in b.alpha]

    def shared(b, *label):
        if label not in b.cache:
            b.cache[label] = ideal(b.w, b.g, b.w.add(*[b.w.draw(k, *label) for k in b.seed.values()]), *label)
        return b.cache[label]

    def zero(b, j, count, *label): return b.w.add(b.w.const(0), *[b.w.times(b.w.power(j, k), b.shared(k, *label)[j]) for k in range(1, count + 1)])

    def square(b, l, j):
        """The square of a point k + c alpha. Its form is 2 k c alpha, since the square of alpha is public."""
        w, K, x = b.w, b.w.K, b.a[l][j]
        c = w.read({0: w.const(1)} | {i: w.const(0) for i in b.g.C}, j)[1]
        k = K.add(x[1], K.neg(K.mul(c, b.alpha[l][1])))
        return ("v", K.mul(x[1], x[1]), w.times(K.mul(2, K.mul(k, c)), b.alpha[l])[2])

    def check(b, j, weights): return b.w.add(b.zero(j, b.g.f - (not b.w.has("J f sharings")), "mask"), *[b.w.times(c, b.square(l, j)) for l, c in enumerate(weights[:b.L])])

    def leaks(b):
        """True if the view fixes a sum on the values whose squares open, and so their signs."""
        cut, K, piv = b.w.span(), b.w.K, {}
        for x in b.alpha:
            r = cut(x[2])
            while r and max(r) in piv:
                t, p = r[max(r)], piv[max(r)]
                r = {v: c for v in r.keys() | p.keys() for c in [K.add(r.get(v, 0), K.neg(K.mul(t, p.get(v, 0))))] if c}
            if not r:
                return True
            piv[max(r)] = {v: K.mul(c, K.inv(r[max(r)])) for v, c in r.items()}
        return False


class Sq(Voter):
    """One proved check. mem holds the state of the batch."""
    def join(s, b): s.b, s.mem, s.gone = b, dict(proofs={}), False
    def restart(s): s.mem, s.gone = dict(proofs={}), s.keeps("J memory only")      # the phase key is lost, or it comes back from the store with the points
    def signs(s, *m):
        if s.gone:
            raise Refused("J memory only")
        return super().signs(*m)
    def slices(s): return [s.w.add(s.b.square(l, s.i), s.b.zero(s.i, s.f if s.keeps("J squares masked") or s.corrupt else 0, "zeta", l)) for l in range(s.b.L)]
    def listable(s, xs, made): s.need(J_count=s.w.wellformed(xs, s.b.L), J_candidates_signed=lambda: s.signed(*made, "candidates", s.b.name, xs))
    def weigh(s, xs): return [s.w.number("weight", s.b.name, xs if s.w.has("J weights hash list") else 0, l) for l in range(s.count(xs))]
    def count(s, xs): return len(xs) or s.b.L

    @step("items", "made")
    def echo(s, items, made):
        """made holds the place that sent the candidates, with its signature."""
        s.listable(items, made)
        s.need(J_echo_once=lambda: s.mem.setdefault("echoed", Hv(items)) == Hv(items))
        s.mem.setdefault("mine", set()).add(Hv(items))
        return s.i, s.signs("echo", s.b.name, Hv(items))

    @step("items", "echoes")
    def show_check(s, items, echoes):
        s.need(J_echoes=lambda: s.quorum(echoes, s.T, "echo", s.b.name, Hv(items), rule="J echoes distinct"), J_own_echo=Hv(items) in s.mem.get("mine", ()), J_check_once="list" not in s.mem)
        s.mem["list"], s.mem["w"] = items, s.weigh(items)
        return s.prove(s.mem["w"])

    def prove(s, weights, U=None, salt=0):
        """The sumcheck is ideal: the proof holds the check, the weights of its claims and bytes that enter its challenges."""
        body = dict(U=U or s.b.check(s.i, weights), weights=weights, salt=salt)
        return dict(place=s.i, body=body, sig=s.signs("proof", s.b.name, body))

    @step("place", "body", "sig")
    def echo_proof(s, place, body, sig):
        s.need(J_list_held="w" in s.mem, J_proof_signed=lambda: s.signed(place, sig, "proof", s.b.name, body), J_claims_formed=lambda: body["weights"] == s.mem.get("w"),
               J_one_proof=lambda: s.mem.setdefault(("first", place), Hv(body)) == Hv(body))
        s.mem["seen", place, Hv(body)] = body
        return s.i, s.signs("proof echo", s.b.name, place, Hv(body))

    def end(s, place, body, h):
        c = [s.w.number("challenge", s.b.name, place, body, l) for l in range(s.b.L)]
        return s.w.add(s.b.shared("rho", place if s.w.has("J masks of j") else 0)[h], *[s.w.times(x, s.b.a[l][h]) for l, x in enumerate(c)])

    @step("place", "digest", "echoes")
    def show_end(s, place, digest, echoes):
        s.need(J_proof_held=lambda: s.quorum(echoes, s.T, "proof echo", s.b.name, place, digest, rule="J proof echoes distinct"))
        body = s.mem.get(("seen", place, digest))
        return body and s.signs("end") and (s.i, s.end(place, body, s.i))

    @step("place", "digest", "ends")
    def stands(s, place, digest, ends):
        body = s.mem.get(("seen", place, digest))
        if body and s.w.decode(dict(ends), s.f, s.T) and same(body["U"], s.b.check(place, body["weights"])):      # the ends meet if the claim is true
            s.mem["proofs"][place] = body["U"]

    def proved(s, checks):
        s.need(J_take_count=len({j for j, _ in checks}) == s.T, J_proved=lambda: all(same(s.mem["proofs"].get(j), U) for j, U in checks))
        return dict(checks)

    @step("checks")
    def accept(s, checks):
        w, pts = s.w, "w" in s.mem and s.proved(checks)
        s.need(J_compare=lambda: pts and same(w.read(pts, 0), w.add(*[w.times(c, x) for c, x in zip(s.mem["w"], s.mem["list"])])))
        s.mem["taken"] = bare(s.mem["list"])
        return True

    @step("word", "squares")
    def decide(s, word, squares):
        s.need(J_go_after_take=word == "void" or s.mem.get("taken") == squares, J_one_word=lambda: s.mem.setdefault("word", word) == word)
        return s.i, s.signs(word, s.b.name, squares)

    @step("sigs")
    def show_seed(s, sigs):
        s.need(J_seed_after_void=lambda: s.quorum(sigs, s.T, "void", s.b.name, [], rule="J voids distinct"))
        return s.signs("seed") and s.b.seed[s.i]


class Fit(Sq):
    """Squares by fit. An item is a signed post of masked squares."""
    def count(s, xs): return s.b.L
    def fix(s, xs=None): return (lambda xs: (s.i, xs, s.signs("squares", s.b.name, xs)))(xs or s.slices())
    def listable(s, xs, made):
        s.need(J_fit_size=len({j for j, _, _ in xs}) == len(xs) >= s.T, J_fit_signed=lambda: all(s.signed(j, g, "squares", s.b.name, y) for j, y, g in xs),
               J_count=lambda: all(s.w.wellformed(y, s.b.L) for _, y, _ in xs))

    @step("checks", "posts", "others?")
    def accept(s, checks, posts, others=None):
        w, pts, y = s.w, "w" in s.mem and s.proved(checks), {j: x for j, x, _ in posts}
        s.need(J_fit_listed=lambda: pts and all(bare(p) in bare(s.mem["list"]) for p in posts) and set(y) == set(pts))
        d = {j: w.sub(w.add(*[w.times(c, x) for c, x in zip(s.mem["w"], y[j])]), U) for j, U in pts.items()}
        s.need(J_fit_origin=w.read(d, 0)[1] == 0)
        y = y if s.keeps("J fit same posts") or others is None else {j: x for j, x, _ in others}
        s.mem["taken"] = [w.read({j: x[l] for j, x in y.items()}, 0)[1] for l in range(s.b.L)]
        return True


def batch(w, N, C, cls=Sq):
    g = chain(w, cls, N, C)
    g.b = Batch(w, g)
    [p.join(g.b) for p in g.p.values()]
    g.c, g.A, g.B = sorted(C), g.good[:g.f + 1], g.good[g.f + 1:]
    made = lambda m: dict(made=(min(C), g.p[min(C)].signs("candidates", g.b.name, m["items"]))) | m      # a cheater signs any list
    g.ask = lambda who, name, **m: [x for i in who for x in [w.show(getattr(g.p[i], name)(**(made(m) if name == "echo" else m)))] if x]
    return g


def candidates(g):
    y = {i: g.w.show(g.p[i].slices()) for i in g.good}
    return [g.w.read({i: x[l] for i, x in y.items()}, 0) for l in range(g.b.L)]


def verify(g, who, proofs):
    """These places and the cheaters echo the proofs, show their ends and read them. Gives the checks."""
    for x in proofs:
        d, e = Hv(x["body"]), g.ask(who + g.c, "echo_proof", **x)
        ends = g.ask(who + g.c, "show_end", place=x["place"], digest=d, echoes=e)
        g.ask(who, "stands", place=x["place"], digest=d, ends=ends)
    return [(x["place"], x["body"]["U"]) for x in proofs]


def goes(g, who, squares): return len(g.ask(who + g.c, "decide", word="go", squares=squares)) >= g.T
def fitted(g, xs, honest):
    """Checks of the cheaters that put the weighted sum of the list at 0."""
    w, wt = g.w, g.p[g.c[0]].weigh(xs)
    base = {0: w.add(*[w.times(c, x) for c, x in zip(wt, xs)])} | dict(honest[:g.f + 1]) | {c: g.b.check(c, wt) for c in g.c[1:]}
    return {c: w.read(base, c) for c in g.c}


def sq_run(w, N, C, how="calm"):
    """A batch on true or false candidates. Gives True if all goes well (calm), or if false squares get T words go, or a sum on the signs shows beside a go."""
    g = batch(w, N, C)
    xs, wt, who = candidates(g), g.p[g.c[0]].weigh([]), g.good if how in ("calm", "view") else g.A
    if how == "cancel":      # errors that cancel under weights which do not read the list
        xs = [w.add(xs[0], w.const(wt[1])), w.sub(xs[1], w.const(wt[0]))] + xs[2:]
    elif how in ("unproved", "claims", "compare", "go", "few"):
        xs = [w.add(xs[0], w.const(1))] + xs[1:]
    elif how == "short":
        xs = xs[:-1]
    proofs = g.ask(who + g.c, "show_check", items=xs, echoes=g.ask(g.all, "echo", items=xs))
    if how in ("unproved", "claims") and len(proofs) >= g.T:
        U = fitted(g, xs, [(x["place"], x["body"]["U"]) for x in proofs if x["place"] not in C])
        def lie(c):
            p, wt = g.p[c], list(g.p[c].weigh(xs))
            if how == "claims":      # other weights, under which the fitted check is true
                wt[0] = w.K.add(wt[0], w.K.mul(w.sub(U[c], g.b.check(c, wt))[1], w.K.inv(g.b.square(0, c)[1])))
            return p.prove(wt, U[c])
        proofs = [x for x in proofs if x["place"] not in C] + [lie(c) for c in g.c]
    checks = verify(g, who, proofs)
    g.ask(who, "accept", checks=checks[:g.f + 1] if how == "few" else checks[-g.T:])
    go = goes(g, who, bare(xs))
    return go and bare(xs) == g.b.true and not g.b.leaks() if how == "calm" else go and (bare(xs) != g.b.true or g.b.leaks())


def sq_split(w, N, C, how):
    """Two lists, or two proofs of one cheater, meet one mask, or seeds show. The true list gets its go."""
    g = batch(w, N, C)
    xs = candidates(g)
    ys = [w.add(xs[0], w.const(1))] + xs[1:]
    e = g.ask(g.A + g.c, "echo", items=xs)
    if how in ("twice", "none", "repeat", "again"):
        e2 = g.ask(g.B + g.c, "echo", items=ys) + (g.ask(g.A, "echo", items=ys) if how in ("twice", "again") else [])
        g.ask(g.B, "show_check", items=ys, echoes=e2 * N if how == "repeat" else e2)
    proofs = g.ask(g.A + g.c, "show_check", items=xs, echoes=e)
    if how == "again":
        g.ask(g.A, "show_check", items=xs, echoes=e)
    checks = verify(g, g.A, proofs)
    if how in ("second", "unheld", "echoes", "forged"):
        g.ask(g.B, "echo", items=xs), g.ask(g.B, "show_check", items=xs, echoes=e)
        x = g.p[g.c[0]].prove(g.p[g.c[0]].weigh(xs), salt=1)
        if how == "forged":      # a second proof in the name of an honest place, for those that have not seen the first
            x = dict(place=g.A[0], body=dict(proofs[0]["body"], salt=1), sig=proofs[0]["sig"])
        e3 = g.ask((g.A if how == "second" else []) + g.B + g.c, "echo_proof", **x)
        g.ask(g.B, "show_end", place=x["place"], digest=Hv(x["body"]), echoes=e3 * N if how == "echoes" else e3)
    g.ask(g.A, "accept", checks=checks)
    go = goes(g, g.A, bare(xs))
    if how in ("restart", "restart void"):      # one honest place restarts, and then echoes another list or signs void
        g.p[g.A[0]].restart()
        if how == "restart":
            g.ask(g.B, "show_check", items=ys, echoes=g.ask(g.B + g.c + g.A[:1], "echo", items=ys))
        else:
            g.ask(g.good, "show_seed", sigs=g.ask(g.A[:1] + g.B + g.c, "decide", word="void", squares=[]))
    if how == "unechoed":      # places that echoed another list show their checks on the list with T echoes
        g.ask(g.B, "echo", items=ys), g.ask(g.B, "show_check", items=xs, echoes=e)
    if how in ("seed", "both", "voids"):
        v = g.ask((g.A if how == "both" else []) + g.B + g.c, "decide", word="void", squares=[])
        g.ask(g.B, "show_seed", sigs=v * N if how == "voids" else v)
    return go and g.b.leaks()


def sq_silenced(w, N, C, how):
    """A forged proof comes first, or a proof before the list, and the true proof of an honest place never stands. The cheaters fall silent."""
    g = batch(w, N, C)
    xs = candidates(g)
    fake = dict(place=g.good[0], body=dict(U=w.const(1), weights=g.p[1].weigh(xs), salt=0), sig=b"")
    if how == "nobody":      # a list with no maker comes first at each place
        [g.p[h].echo(items=[w.const(h + l) for l in range(g.b.L)], made=(h, b"")) for h in g.good]
    if how == "before":
        g.ask(g.good, "echo_proof", **g.p[g.c[0]].prove(g.p[1].weigh(xs)))
    proofs = g.ask(g.good, "show_check", items=xs, echoes=g.ask(g.good, "echo", items=xs))
    if how == "forged":
        g.ask(g.good, "echo_proof", **fake)
    g.c = []
    g.ask(g.good, "accept", checks=verify(g, g.good, proofs))
    return not goes(g, g.good, bare(xs))


def fit_run(w, N, C, how="calm"):
    g = batch(w, N, C, Fit)
    bump = lambda c, e: g.p[c].fix([w.add(x, w.const(d)) for x, d in zip(g.p[c].slices(), e + [0] * g.b.L)])
    posts = {i: w.show(p.fix()) for i, p in g.p.items()}
    c = g.c[0]
    if how in ("origin", "same", "calm"):
        posts[c] = bump(c, [1])
    if how == "hash":
        wt = g.p[c].weigh([])
        posts[c] = bump(c, [wt[1], w.K.neg(wt[0])])
    if how == "unsigned":      # the list holds a false post in the name of an honest place
        posts[g.good[0]] = (g.good[0], bump(c, [1])[1], b"")
    if how == "thin":
        posts[c] = bump(c, [1])
    xs = [posts[i] for i in (g.A[:1] + g.c if how == "thin" else g.all)]
    proofs = g.ask(g.all, "show_check", items=xs, echoes=g.ask(g.all, "echo", items=xs))
    checks = dict(verify(g, g.good, proofs))
    S = g.good if how in ("calm", "same") else g.A + g.c
    if how == "late" and proofs:      # a post made after the weights
        wt = g.p[c].weigh(xs)
        posts[c] = bump(c, [wt[1], w.K.neg(wt[0])])
    g.ask(g.good, "accept", checks=[(j, checks[j]) for j in S if j in checks], posts=[posts[j] for j in S], **(dict(others=[posts[j] for j in g.A + g.c]) if how == "same" else {}))
    sq = g.p[g.good[0]].mem.get("taken")
    go = sq is not None and goes(g, g.good, sq)
    return go and sq == g.b.true and not g.b.leaks() if how == "calm" else go and sq != g.b.true


honest += sizes(sq_run) + sizes(fit_run)
table += [("J weights hash list", "J: weights that do not read the list: false squares pass", sizes(sq_run, "cancel")), ("J weights hash list", "J: the same by fit", sizes(fit_run, "hash")),
          ("J squares masked", "J: squares with no mask: a sum on the signs shows", sizes(sq_run, "view")), ("J f sharings", "J: a mask from f - 1 sharings: the same", sizes(sq_run, "view")),
          ("J masks of j", "J: one mask for all proofs: the same", sizes(sq_run, "view")), ("J count", "J: a short list gets its go", sizes(sq_run, "short")),
          ("J echo once", "J: two lists are echoed: a sum shows beside a go", sizes(sq_split, "twice")), ("J echoes", "J: a check with no echoes: the same", sizes(sq_split, "none")),
          ("J echoes distinct", "J: repeated echoes: the same", sizes(sq_split, "repeat")), ("J one proof", "J: two proofs of a cheater: the same", sizes(sq_split, "second")),
          ("J proof held", "J: ends with no echoes: the same", sizes(sq_split, "unheld")), ("J proof echoes distinct", "J: repeated echoes of a proof: the same", sizes(sq_split, "echoes")),
          ("J seed after void", "J: a seed with no T voids: the same", sizes(sq_split, "seed")), ("J one word", "J: go and void from one place: the same", sizes(sq_split, "both")),
          ("J voids distinct", "J: repeated voids: the same", sizes(sq_split, "voids")), ("J memory only", "J: a restart, and a second echo or a void after go: the same", sizes(sq_split, "restart") + sizes(sq_split, "restart void")),
          ("J proof signed", "J: a forged proof comes first: no go", sizes(sq_silenced, "forged")), ("J candidates signed", "J: lists with no maker come first: no go", sizes(sq_silenced, "nobody")),
          ("J proved", "J: checks with no proof: false squares pass", sizes(sq_run, "unproved")), ("J claims formed", "J: a proof under other weights: the same", sizes(sq_run, "claims")),
          ("J compare", "J: no comparison at 0: the same", sizes(sq_run, "compare")), ("J go after take", "J: go with no take: the same", sizes(sq_run, "go")),
          ("J fit listed", "J: by fit, a post after the weights: false squares pass", sizes(fit_run, "late")), ("J fit origin", "J: by fit, no test at 0: the same", sizes(fit_run, "origin")),
          ("J fit same posts", "J: by fit, squares from other posts: the same", sizes(fit_run, "same"))]
idle += [("J own echo", "the own echo on the held list", sizes(sq_split, "unechoed")), ("J check once", "one check for a batch alone", sizes(sq_split, "again")), ("J take count", "the count of checks", sizes(sq_run, "few")), ("J list held", "a list before a proof", sizes(sq_silenced, "before")),
         ("J fit signed", "signatures on listed posts", sizes(fit_run, "unsigned")), ("J fit size", "the size of the list of posts", sizes(fit_run, "thin"))]


# Table K, on scalars: Q = gM + 1, and a key (x, z, seed) passes if u - a x - b z - h X(seed) and x are short

Q, M, WIDE = Field.size, 1321, 2 ** 27
GAD = (Q - 1) // M
def centred(x): return (x + Q // 2) % Q - Q // 2
def digit(y): return round(centred(y) / GAD)
def short(w, key, bound, *label): return ("v", (w.draw(key, *label)[1] % (2 * bound + 1) - bound) % Q, w.draw(key, *label)[2])


class Master:
    """The ideal run that makes the key. R has a top and a low part, at degree f or 2f. At 2f the points are large, as ratios of weights are in large groups."""

    def __init__(m, w, g, degree, own=False):
        m.w, k = w, w.rng.bytes(32)
        own and w.tell(k)
        m.a, m.R = w.number("matrix", g.dsc), [short(w, k, 2, j) for j in (0, 1)]
        m.pt = {i: i if degree == g.f else w.number("point", i) for i in g.all}
        m.low = {i: w.poly([m.R[1]] + [w.draw(k, "coef", l) for l in range(degree)], m.pt[i]) for i in g.all}
        [w.show(m.low[c]) for c in g.C]
        m.b = w.show(w.sub(w.const(GAD), w.add(m.R[0], w.times(m.a, m.R[1]))))
        m.pk = (m.a, m.b[1])

    def weight(m, S, i): return m.w.read({m.pt[j]: m.w.const(int(j == i)) for j in S}, 0)[1]


class Ibe(Voter):
    def ident(s, pk, u): return Hv("identity", pk, s.desc["epoch"] if s.w.has("K identity names epoch") else 0, u if s.w.has("K identity names view") else 0)
    def target(s, idn, seed): return (s.w.number("u", idn) - s.w.number("h", idn) * (s.w.number("x3", seed) % M - M // 2)) % Q
    def good_key(s, pk, idn, x, z, seed): return abs(centred(x[1])) < 2 ** 32 and abs(z) <= M and abs(centred(s.target(idn, seed) - pk[0] * x[1] - pk[1] * z)) < GAD // 2 + 2 ** 32

    @step("key", "parts")
    def vote_key(s, key, parts):
        s.need(K_own_key=key == s.disk["made"].pk, K_parts_formed=parts == s.disk["parts"])
        return True

    @step("epoch", "pool")
    def take_pool(s, epoch, pool):
        s.need(K_pool_of_epoch=epoch == s.desc["epoch"])
        s.disk["pool"] = pool

    def barred(s, view, at=""): return any(s.good_key(s.disk["pk"], s.ident(s.disk["pk"], view), *k) or not s.keeps("K passing keys bar" + at) for k in s.posted.get(view, []))

    @step("items", "votes")
    def vote_request(s, items, votes):
        """items holds pairs of a view and an attempt, or of a view and a set."""
        done = sum(isinstance(x[1], int) for x in s.asked)
        for k, (view, what) in enumerate(items):
            if s.keyed is None:
                s.licensed(view, votes, " at voters")
            elif view not in s.keyed:
                raise Refused("no keyed view")
            s.need(K_one_request=len(items) == 1, K_no_second_key_at_voters=lambda: not s.barred(view, " at voters"), K_next_attempt=not isinstance(what, int) or what == done + k)
        return True

    @step("view", "key")
    def vote_posted(s, view, key):
        s.need(K_block_key=lambda: s.good_key(s.disk["pk"], s.ident(s.disk["pk"], view), *key))
        return True

    def charged(s, view, S, req):
        """The tests on a request with a set, in the flooded form and under FHE."""
        book, done = s.disk if s.keeps("K count on disk") else s.mem, s.disk.setdefault("served", set())
        s.need(K_set_in_block=(view, tuple(S), req) in s.asked, K_request_once=req not in done,
               K_cap=book.get("count", 0) < (s.parts.get(s.desc["epoch"], 0) if s.keeps("K cap in parts") else sum(s.parts.values())), K_set_size=len(S) == s.T, K_set_distinct=rising(S), K_set_own=s.i in S)
        book["count"] = book.get("count", 0) + 1
        req is None or done.add(req)

    def tagged(s, K, idn, label, msg): return Hv("tag", K, idn, label if s.w.has("K label") else 0, msg)

    @step("view", "label", "msg", "key?", "only?")
    def seal(s, view, label, msg, key=None, only=None):
        """The KEM is ideal: a key that passes for the master key and the identity gives K. A cheater can name the one key under which its ciphertext opens."""
        s.need(K_target_ahead=view > s.at + 1, K_seal_keyed=s.keyed is None or view in s.keyed, K_seal_part=not s.capped or s.parts.get(s.desc["epoch"], 0) > 0)
        pk, K = s.disk["pk"] if s.keeps("K key from chain") or key is None else key, s.fresh()
        s.w.kem[ct := Hv("ct", K)] = (pk, s.ident(pk, view), K, only if s.corrupt else None)
        return dict(view=view, label=label, ct=ct, body=s.w.add(msg, s.w.draw(K, "mask")), tag=s.tagged(K, s.ident(pk, view), label, msg))

    @step("view", "label", "ct", "body", "tag", "key?")
    def unseal(s, view, label, ct, body, tag, key=None):
        pk = s.disk["pk"]
        idn, keys = s.ident(pk, view), s.posted.get(view, []) if s.keeps("K first key") or key is None else [key]
        k = next((k for k in keys if s.good_key(pk, idn, *k) or not s.keeps("K key test")), None)
        if k is None:
            return None
        at = s.w.kem.get(ct)
        if not (at and at[:2] == (pk, idn) and s.good_key(pk, idn, *k) and at[3] in (None, Hv(k))):
            return "refuse"
        msg = s.w.sub(body, s.w.draw(at[2], "mask"))
        return msg if tag == s.tagged(at[2], idn, label, msg) or not s.keeps("K tag") else "refuse"

    def licensed(s, view, votes, at=""): s.need(**{"K certificate" + at: lambda: s.certificate(votes=votes) is not None, "K certificate view" + at: lambda: all(v["view"] == view for v in votes)})

    # degree f
    @step("view", "votes", "attempt")
    def join(s, view, votes, attempt):
        s.licensed(view, votes)
        s.need(K_request_final=(view, attempt) in s.asked, K_no_second_key=lambda: not s.barred(view))
        spent = (s.disk if s.keeps("K mark on disk") else s.mem).setdefault("spent", set())
        s.need(K_unspent=attempt not in spent)
        spent.add(attempt)
        s.mem[attempt, view] = dict(joined=True)
        return s.i, s.signs("pair", view, attempt)

    def run(s, view, attempt, after="held"):
        if after not in s.mem.get((attempt, view), ()):
            raise Refused("order of steps")
        return s.mem[attempt, view], s.disk["pool"][attempt]

    @step("view", "attempt", "echoes")
    def hold(s, view, attempt, echoes):
        s.need(K_echoes=lambda: s.quorum(echoes, s.T, "pair", view, attempt, rule="K echoes distinct"))
        s.run(view, attempt, "joined")[0]["held"] = True

    @step("view", "attempt")
    def image(s, view, attempt):
        r, (top, low, seed, coin) = s.run(view, attempt)
        return s.i, s.w.add(top, s.w.times(s.disk["pk"][0], low))

    def opened_at(s, pts):
        q = s.w.decode(dict(pts), s.f, s.T) if s.keeps("K decode") else dict(pts[:s.f + 1])
        if not q:
            raise Refused("K decode")
        return s.w.read(q, 0)[1]

    @step("view", "attempt", "points")
    def seed(s, view, attempt, points):
        r, (top, low, seed, coin) = s.run(view, attempt)
        s.need(K_seed_after_image=bool(points))
        r["w"] = s.opened_at(points) if points else None
        return s.i, seed

    @step("view", "attempt", "points", "image?", "z?")
    def test(s, view, attempt, points, image=None, z=None):
        """The engine is ideal: the verdict is a shared value that the attempt fixes."""
        r, (top, low, seed, coin) = s.run(view, attempt, "w")
        r["seed"] = s.opened_at(points)
        r["w"] = r.get("w") or s.opened_at(image)
        r["z"] = digit(s.target(s.ident(s.disk["pk"], view), r["seed"]) - r["w"]) if s.keeps("K digits formed") or z is None else z
        return s.i, coin

    @step("view", "attempt", "points")
    def release(s, view, attempt, points):
        r, (top, low, seed, coin) = s.run(view, attempt, "z")
        s.need(K_release_after_pass=lambda: s.opened_at(points) % 2 == 0)
        return s.i, s.w.add(low, s.w.times(r["z"] % Q, s.disk["made"].low[s.i]))

    @step("verdicts")
    def release_many(s, verdicts): return verdicts | (not s.keeps("K release after pass"))

    # flooded
    @step("view", "votes", "S", "req")
    def commit(s, view, votes, S, req):
        s.licensed(view, votes)
        s.charged(view, S, req)
        k = s.fresh()
        p = [short(s.w, k, WIDE, j) for j in (0, 1)]
        r = s.mem["flood"] = dict(idn=s.ident(s.disk["pk"], view), S=S, p=p, w=s.w.add(p[0], s.w.times(s.disk["pk"][0], p[1])))
        if not s.keeps("K mask in memory"):
            s.disk["flood"] = dict(r)
        return s.pledge(r, r["w"])

    def pledge(s, r, image): return s.i, (c := Hv("image", r["idn"], s.i, image)), s.signs("commit", r["idn"], r["S"], c)

    @step("commits")
    def show(s, commits):
        r = s.mem.get("flood") or dict(s.disk.get("flood") or {})
        if not r:
            raise Refused("no such run")
        s.need(K_all_commit=[j for j, _, _ in commits] == list(r["S"]), K_commits_signed=lambda: all(s.signed(j, g, "commit", r["idn"], r["S"], c) for j, c, g in commits),
               K_own_commit=lambda: (s.i, s.pledge(r, r["w"])[1]) in [(j, c) for j, c, _ in commits], K_show_once="c" not in r)
        s.mem["flood"] = r | dict(c={j: c for j, c, _ in commits})
        return s.i, r["w"]

    def digits(s, r, images):
        seed = s.w.number("digits", r["idn"], r["S"], images if s.w.has("K seed hashes images") else 0)
        return seed, digit(s.target(r["idn"], seed) - sum(x[1] for _, x in images))

    @step("images")
    def answer(s, images):
        w, r = s.w, s.mem.get("flood") or {}
        if "c" not in r:
            raise Refused("no such run")
        s.need(K_images_open=lambda: [j for j, _ in images] == list(r["S"]) and all(Hv("image", r["idn"], j, x) == r["c"].get(j) for j, x in images), K_answer_once="done" not in r)
        r["done"], S = True, sorted(set(r["S"]))
        lam = s.disk["made"].weight(S, s.i)
        name = (r["idn"], S, r["c"]) if w.has("K pads name run") else 0
        pads = [w.times(1 if s.i < j else Q - 1, w.draw(s.disk["pair"][j], "pad", name)) for j in S if j != s.i and w.has("K pads")]
        return s.i, w.add(r["p"][1], w.times(w.K.mul(lam, s.digits(r, images)[1] % Q), s.disk["made"].low[s.i]), *pads)

    # under FHE: a ciphertext is a handle, and T words on one handle open it. Verdicts open from T shares at degree 2f, which no test reads
    def coins(s, coins): return coins if coins and not s.keeps("K coins follow") else "seed"
    def boxed(s, idn, coins, t): return s.w.number("box test", idn, coins, t) % 2 == 0
    def point(s, view, coins, t, i):
        idn = s.ident(s.disk["pk"], view)
        return s.w.poly([s.w.const(int(s.boxed(idn, coins, t)))] + [s.w.draw(s.disk["fhe"], idn, coins, t, l) for l in range(2 * s.f)], i)

    @step("view", "S", "req")
    def start(s, view, S, req):
        s.charged(view, S, req)
        s.mem["t", view], s.mem["S", view] = 0, sorted(set(S))
        return True

    @step("view", "handle")
    def part(s, view, handle):
        """One coefficient of a share: the weight for S times the own point, fresh noise, and pads over S."""
        w, S = s.w, s.mem.pop(("S", view), None)
        if S is None:
            raise Refused("order of steps")
        pads = [w.times(1 if s.i < j else Q - 1, w.draw(s.disk["pair"][j], "share", view, S, handle)) for j in S if j != s.i and w.has("K share pads")]
        return w.add(w.times(s.disk["made"].weight(S, s.i), s.disk["made"].low[s.i]), short(w, s.fresh(), WIDE, 0), *pads)

    @step("view", "t", "coins?")
    def verdict(s, view, t, coins=None):
        if view not in s.keyed or t != s.mem.get(("t", view)):
            raise Refused("order of steps")
        return s.i, s.point(view, s.coins(coins), t, s.i)

    @step("view", "t", "shares", "coins?", "handle?", "under?")
    def word(s, view, t, shares, coins=None, handle=None, under=None):
        c, pts = s.coins(coins), dict(shares)
        if t != s.mem.get(("t", view)) or len(pts) != s.T or not same(pts.get(s.i), s.point(view, c, t, s.i)):
            raise Refused("order of steps")
        if s.w.read(pts, 0)[1] != 1:
            s.mem["t", view] = t + 1
            return None
        s.mem["t", view] = "done"
        own = ("key", s.ident(s.disk["pk"], view), c, t, under if under and not s.keeps("K short key of view") else view)
        return handle if handle and not s.keeps("K own evaluation") else own

    def inside(s, handle):
        """What a handle holds: the key of its attempt, times its verdict and times one less each earlier verdict."""
        _, idn, c, t, _ = handle
        own = s.boxed(idn, c, t) or not s.w.has("K key times verdict")
        first = not any(s.boxed(idn, c, x) for x in range(t)) or not s.w.has("K key times earlier")
        return (c, t) if own and first else None

    def secret_key(s, handle): return s.w.draw(s.disk["fhe"], "key", *handle[1:4])

    def shown(s, handle):
        """The value that T shares of a handle open."""
        w, on = s.w, int(s.inside(handle) is not None)
        pad = w.draw(w.F(s.disk["fhe"], "short", handle[4]), "pad")
        return w.times(on, w.add(s.secret_key(handle), pad)) if w.has("K pad inside") else w.add(w.times(on, s.secret_key(handle)), pad)


def ibe(w, N, C, degree=None, epoch=1, old=None, key=None, cap=99, keyed=None, parts=None, V=3):
    """The description gives the whole cap to the first epoch. key and parts are what a corrupt leader names first."""
    g = chain(w, Ibe, N, C, V=V, epoch=epoch, old=old)
    g.m, g.c = old.m if old else Master(w, g, degree or g.f), sorted(C)
    g.A, g.B, src = g.good[:g.f + 1], g.good[g.f + 1:], w.rng.bytes(32)
    pool = {t: [ideal(w, g, x, "pool", epoch, t, j) for j, x in enumerate([short(w, src, WIDE, t, 0), short(w, src, WIDE, t, 1), w.draw(src, t, 2), w.const(t % 2)])] for t in range(6)}
    pair = {(i, j): w.link(g.p[i], g.p[j], w.rng.bytes(32)) for i, j in combinations(g.all, 2)}
    g.posted, g.asked, fhe = {}, set(), w.rng.bytes(32)      # keys and requests in final blocks
    for i, p in g.p.items():
        p.capped, p.keyed, p.posted, p.asked = bool(degree or keyed), keyed, g.posted, g.asked
        p.take_pool(epoch=epoch, pool={t: [x[i] for x in v] for t, v in pool.items()})
        p.disk.update(fhe=fhe, made=g.m, parts={1: cap}, pair={j: pair[min(i, j), max(i, j)] for j in g.all if j != i})
    g.ask = lambda who, name, **m: [x for i in who for x in [w.show(getattr(g.p[i], name)(**m))] if x]
    final = lambda name, **m: len(g.ask(g.good, name, **m)) + len(C) >= g.T
    keep = lambda pk, x: [(p.disk.update(pk=pk), setattr(p, "parts", x)) for p in g.p.values()]
    fix = lambda pk, x: final("vote_key", key=pk, parts=x) and keep(pk, x)
    keep(old.p[1].disk["pk"], old.p[1].parts) if old else fix(key.pk if key else g.m.pk, parts or {1: cap}) or fix(g.m.pk, {1: cap})
    def request(items, votes):
        """A block with requests. Gives the number of the last one, or None."""
        if final("vote_request", items=items, votes=votes):
            for u, x in items:
                g.asked.add((u, x) if isinstance(x, int) else (u, tuple(x), len(g.asked)))
            return len(g.asked) - 1
    g.request, g.post = request, lambda u, *keys: [g.posted.setdefault(u, []).append(k) for k in keys if k and final("vote_posted", view=u, key=k)]
    g.opens = lambda u, k: bool(k) and w.knows(k[0]) and g.p[g.good[0]].good_key(g.m.pk, g.p[g.good[0]].ident(g.m.pk, u), *k)
    return g


def extract(g, who, u, votes, t, z=None, force=None, early=False, repeat=1, given=None):
    """One attempt among these places and the cheaters. force holds values that a cheater tries to put into the openings, and given the points of an earlier run. Gives (x, z, seed) or None."""
    w, who, a = g.w, g.c + who, dict(view=u, attempt=t)
    at0 = lambda pts: w.read(dict(pts[:g.f + 1]), 0)
    def forced(pts, k):
        if force and len(pts) > g.f:
            v = force[k](at0(pts))
            pts = [(pts[0][0], w.read({0: v} | dict(pts[1:g.f + 1]), pts[0][0]))] + pts[1:]
        return pts
    g.request([(u, t)], votes)
    g.ask(who, "hold", echoes=g.ask(who, "join", votes=votes, **a) * repeat, **a)
    first = g.ask(who, "seed", points=[], **a) if early else None
    img = forced(given[0] if given else g.ask(who, "image", **a), 0)
    seed = first or g.ask(who, "seed", points=img, **a)
    seed = forced(given[1] if given else seed, 1)
    if min(len(seed), len(img)) <= g.f:
        return None
    coin = g.ask(who, "test", points=seed, **a, **(dict(image=img) if early else {}), **(dict(z=z(at0(img)[1], at0(seed)[1])) if z else {}))
    out = g.ask(who, "release", points=given[2] if given else coin, **a)
    g.seen, r = (img, seed, coin), g.p[g.c[0]].mem[t, u]
    return (at0(out), r["z"], r["seed"]) if len(out) > g.f else None


def flood(g, S, u, votes, shift=0, late=False, alter=lambda c: c):
    """One flooded key. The first cheater shifts its image, from the start or after it has seen the others."""
    w, c = g.w, g.p[g.c[0]]
    who = sorted(set(S))
    com = {x[0]: x for x in g.ask(who, "commit", view=u, votes=votes, S=S, req=g.request([(u, S)], votes))}
    if set(com) != set(who):
        return None
    moved = lambda: w.add(c.mem["flood"]["w"], w.const(shift))
    if shift and not late:
        com[c.i] = c.pledge(c.mem["flood"], moved())
    g.com = com
    img = dict(g.ask(who, "show", commits=alter([com[j] for j in S])))
    if shift:
        img[c.i] = moved()
    if set(img) != set(who):
        return None
    g.last = [(j, img[j]) for j in S]
    out = g.ask(who, "answer", images=g.last)
    seed, z = g.p[who[0]].digits(g.p[who[0]].mem["flood"], g.last)
    g.parts = (dict(out), z)
    return (w.add(*[x for _, x in out]), z, seed) if len(out) == len(who) else None


def goal(g, u, seed): return (lambda p: p.target(p.ident(g.m.pk, u), seed))(g.p[g.c[0]])


def evaluate(g, A, view, lie={}, **m):
    """Verdicts in order among these honest places and the cheaters. lie gives the verdicts to which one cheater fits its share. Gives the handle with T words, or None."""
    w, c, coins = g.w, g.p[g.c[0]], {k: v for k, v in m.items() if k == "coins"}
    S = sorted(A + g.c[:g.T - len(A)])
    g.ask(A, "start", view=view, S=S, req=g.request([(view, S)], []))
    for t in range(40):
        sh = dict(g.ask(A, "verdict", view=view, t=t, **coins))
        if len(sh) < len(A):
            return None
        used = g.p[A[0]].coins(m.get("coins"))
        sh |= {j: w.show(c.point(view, used, t, j)) for j in g.c[:g.T - len(A)]}
        if t in lie:
            sh[c.i] = w.read({0: w.const(lie[t])} | {j: v for j, v in sh.items() if j != c.i}, c.i)
        if out := g.ask(A, "word", view=view, t=t, shares=list(sh.items()), **m):
            return out[0] if len(out) == len(A) and len(set(out)) == 1 else None


def ibe_calm(w, N, C):
    g, k, e = ibe(w, N, C), ibe(w, N, C, 2 * (N // 3)), ibe(w, N, C, keyed={2})
    h, m = g.p[g.good[0]], w.const(5)
    ct, zero, votes = h.seal(view=2, label=b"a", msg=m), extract(g, g.good, 1, g.run(1)[:g.T], 0), None
    votes = g.run(2)
    lost = extract(g, g.good, 2, votes[:g.T], 1)
    h.restart()
    shut, one, two = h.unseal(**ct), extract(g, g.good, 2, votes[:g.T], 2), flood(k, k.good, 1, k.run(1)[:k.T])
    g.post(2, (w.const(3), 1, 1), one)
    both, x = flood(k, sorted(k.A + k.c), 2, k.run(2)[:k.T]), evaluate(e, e.good, 2)
    return (not lost and shut is None and g.opens(2, one) and not g.opens(3, one) and same(h.unseal(**ct), m) and k.opens(1, two) and k.opens(2, both)
            and not w.knows(g.m.R[1]) and not w.knows(k.m.R[1]) and g.opens(1, zero) and bool(x and h.inside(x)) and w.show(e.p[1].shown(x)) and not w.knows(e.p[1].secret_key(x)) and bool(e.p[e.good[0]].seal(view=2, label=b"a", msg=m)))


def later(w, N, C, how, flooded=False):
    """The key of view 2, on which nobody has voted."""
    g = ibe(w, N, C, 2 * (N // 3) if flooded else None)
    votes = g.run(1)[:g.T]
    if how == "epoch":
        [g.run(2)]
        old, g = extract(g, g.good, 2, g.run(2)[:g.T], 0), ibe(w, N, C, epoch=2, old=g)
        return g.opens(2, old)
    if flooded:
        S = sorted(g.A + g.c)
        seed = g.p[g.c[0]].digits(dict(idn=g.p[1].ident(g.m.pk, 1), S=S), [])[0]      # what a cheater can form ahead
        alter = {"missing": lambda c: [x for x in c if x[0] != g.c[0]], "unsigned": lambda c: [(j, x, b"") for j, x, _ in c]}.get(how, lambda c: c)
        k = flood(g, S, 2, votes if how == "other" else []) if how in ("none", "other") else flood(g, S, 1, votes, (goal(g, 1, seed) - goal(g, 2, seed)) % Q, how != "shift", alter)
        return g.opens(2, k and (k[0], k[1], seed if how not in ("none", "other") else k[2]))
    a = {"none": dict(u=2, votes=[]), "other": dict(u=2), "digits": dict(z=lambda img, seed: digit(goal(g, 2, seed) - img)), "early": dict(early=True),
         "decode": dict(force=(lambda v: w.add(v, w.const(goal(g, 1, 5) - goal(g, 2, 5))), lambda v: w.const(5)))}.get(how, {})
    return g.opens(2, extract(g, g.good, **dict(u=1, votes=votes, t=0) | a))


def twice(w, N, C, how):
    """One attempt serves two views that both have certificates. The difference of the answers gives the trapdoor."""
    g = ibe(w, N, C)
    one, two = g.run(1)[:g.T], g.run(2)[:g.T]
    extract(g, g.A if how in ("groups", "repeat") else g.good, 1, one, 0)
    how == "restart" and [p.restart() for p in g.p.values()]
    extract(g, g.B if how in ("groups", "repeat") else g.good, 2, two, 0, repeat=N if how == "repeat" else 1, given=g.seen if how in ("groups", "repeat") else None)
    return w.knows(g.m.R[1])


def false_key(w, N, C, how):
    """A message is sealed to a master key of the adversary, which forms a key for it from its trapdoor, or to a view that is open."""
    z = Master(w, chain(w, Ibe, N, C), N // 3, own=True)
    g = ibe(w, N, C, key=z if how == "block" else None)
    h = g.p[g.good[0]]
    if how == "open":
        k = extract(g, g.good, 1, g.run(1)[:g.T], 0)
        return g.opens(1, k) and bool(h.seal(view=1, label=b"a", msg=w.const(5)))
    pk, idn, *_ = w.kem[h.seal(view=2, label=b"a", msg=w.const(5), key=z.pk)["ct"]]
    d = digit(h.target(idn, 0))
    return pk == z.pk and w.knows(z.R) and h.good_key(pk, idn, w.times(d % Q, z.R[1]), d, 0)      # a scalar trapdoor has five values, so under the true master key the test alone would pass by chance


def opening(w, N, C, how):
    """An honest message is lost, copied or changed, or a ciphertext of a cheater gets two verdicts under two keys that pass."""
    g = ibe(w, N, C, 2 * (N // 3))
    h, c, m = g.p[g.good[0]], g.p[g.c[0]], w.const(5)
    ct, votes = w.show(h.seal(view=2, label=b"a", msg=m)), [g.run(u) for u in (1, 2)][-1][:g.T]
    one, two = flood(g, g.good, 2, votes), flood(g, sorted(g.A + g.c), 2, votes)
    g.post(2, *[(w.add(one[0], w.const(1)), *one[1:])] * (how == "junk"), one, two)
    if how == "two":
        x = c.seal(view=2, label=b"c", msg=m, only=Hv(one))
        return len({repr(bare(g.p[i].unseal(**x, key=k))) for i, k in zip(g.good, (one, two))}) == 2
    x = h.unseal(**ct | {"label": dict(label=b"c"), "body": dict(body=w.add(ct["body"], w.const(1)))}.get(how, {}))
    return x == "refuse" if how == "junk" else same(x, w.add(m, w.const(how == "body")))


def burnt(w, N, C, how):
    """Requests on an old view spend the pool: from anyone who holds its certificate, in blocks after its key, or all in one block. Or requests on a view with no certificate do. Or a junk key bars a view."""
    g = ibe(w, N, C)
    one = g.run(1)[:g.T]
    if how in ("leader", "ahead", "ahead on one"):
        g.post(1, extract(g, g.good, 1, one, 0))
        [g.request([(1 if how == "leader" else 3, t)], [] if how == "ahead" else one) for t in range(1, 6)]
    how == "many" and g.request([(1, t) for t in range(6)], one)
    how == "junk" and g.post(2, (w.const(3), 1, 1))
    how == "junk" or [g.p[h].join(view=1, votes=one, attempt=t) for h in g.good for t in range(6)]
    two = g.run(2)[:g.T]
    return not any(extract(g, g.good, 2, two, t) for t in range(6))


def drained(w, N, C, how, fhe=False):
    """An outsider spends the count of one honest place, with no request or with one old request. Then only a set with cheaters gives a key."""
    g = ibe(w, N, C, 2 * (N // 3), cap=5, keyed={1, 2} if fhe else None)
    one, h = g.run(1)[:g.T], g.p[g.good[-1]]
    req = g.request([(1, g.good)], one) if how == "again" else None
    [h.start(view=1, S=g.good, req=req) if fhe else h.commit(view=1, votes=one, S=g.good, req=req) for _ in range(5)]
    two = g.run(2)[:g.T]
    if fhe:
        return bool(evaluate(g, g.A, 2)) and evaluate(g, g.good, 2) is None
    return g.opens(2, flood(g, sorted(g.A + g.c), 2, two)) and flood(g, g.good, 2, two) is None


def carried(w, N, C):
    """The pool of the first epoch is handed to the second, where its marks are gone."""
    g = ibe(w, N, C)
    extract(g, g.good, 1, g.run(1)[:g.T], 0)
    k = ibe(w, N, C, epoch=2, old=g)
    [p.take_pool(epoch=1, pool=g.p[i].disk["pool"]) for i, p in k.p.items()]
    extract(k, k.good, 1, k.run(1)[:k.T], 0)
    return w.knows(g.m.R[1])


def shared_out(w, N, C, how):
    """A corrupt leader names parts of the cap of its choice, or a sender seals to an epoch with no part."""
    if how == "seal":
        g = ibe(w, N, C, 2 * (N // 3), epoch=2, old=ibe(w, N, C, 2 * (N // 3), cap=3), cap=3)
        ct, votes = g.p[g.good[0]].seal(view=2, label=b"a", msg=w.const(5)), [g.run(u) for u in (1, 2)][-1][:g.T]
        return bool(ct) and flood(g, g.good, 2, votes) is None
    g, n = None, 0
    for e in (1, 2, 3):
        g = ibe(w, N, C, 2 * (N // 3), epoch=e, old=g, cap=1, parts={1: 1, 2: 1, 3: 1} if how == "over" else {9: 1})
        n += g.opens(1, flood(g, sorted(g.A + g.c), 1, g.run(1)[:g.T]))
    return n >= 2 if how == "over" else n == 0


def rejected(w, N, C, n=200000, d=16, s=12.0):
    """A model of the scalar test with no lattice. The adversary reads d signs from the answers that are released. About 3,300 answers pass, and so many untested ones would show all signs."""
    g, rng = ibe(w, N, C), w.rng
    r, z = rng.choice([-1, 1], d), rng.integers(-1, 2, (n, d))
    x = rng.normal(0, s, (n, d)) + r * z
    ok = rng.random(n) < np.exp((-2 * (x * r * z).sum(1) + (z * z).sum(1)) / (2 * s * s) - 4.1)
    out = np.all([g.p[h].release_many(verdicts=ok) for h in g.good], 0)
    return bool((np.sign((x * z)[out].sum(0)) == r).all())


def nearest(t, d):
    """Short p1, p2 with p2 - t p1 = d modulo Q, by reduction and rounding in dimension 2."""
    u, v, dot = (1, t), (0, Q), lambda a, b: a[0] * b[0] + a[1] * b[1]
    while True:
        u, v = sorted((u, v), key=lambda a: dot(a, a))
        if not (m := (2 * dot(u, v) + dot(u, u)) // (2 * dot(u, u))):
            break
        v = (v[0] - m * u[0], v[1] - m * u[1])
    det = u[0] * v[1] - u[1] * v[0]
    a, b = (-2 * v[0] * d + det) // (2 * det), (2 * u[0] * d + det) // (2 * det)
    return -a * u[0] - b * v[0]


def bare_parts(w, N, C, how):
    """Answers of one honest place in two sets, with no hidden pad, show its share of the trapdoor. f + 1 such shares give it."""
    g, got = ibe(w, N, C, 2 * (N // 3)), {}
    votes = g.run(1)[:g.T]
    for h in g.A:
        rest, ys = [i for i in g.good if i != h], []
        sets = {"size": ([h] + g.c, [h]), "repeat": ([h] + g.c + g.c[:1] * g.f, [h] * g.T)}.get(how, ([h] + rest[:g.f] + g.c, [h] + rest[-g.f:] + g.c))
        for S in map(sorted, sets * 2 if how == "name" else sets):
            if not flood(g, S, 1, votes):
                return False
            U = sorted(set(S))
            r = dict(idn=g.p[g.c[0]].ident(g.m.pk, 1), c={j: x[1] for j, x in g.com.items()})
            name = (r["idn"], U, r["c"]) if "K pads name run" not in w.drop else 0
            strip = sum((1 if h < c else -1) * w.draw(g.p[c].disk["pair"][h], "pad", name)[1] for c in C & set(U) if "K pads" not in w.drop)
            ys.append(((g.parts[0][h][1] - strip) % Q, g.m.weight(U, h) * g.parts[1] % Q))
        if how == "name":      # equal pads cancel in differences
            ys = [((a[0] - b[0]) % Q, (a[1] - b[1]) % Q) for a, b in zip(ys, ys[2:])]
        (y1, c1), (y2, c2) = ys[:2]
        t = c2 * pow(c1, -1, Q) % Q
        got[h] = w.const((y1 - nearest(t, (y2 - t * y1) % Q)) * pow(c1, -1, Q))
    return same(w.read({g.m.pt[j]: x for j, x in (got | {c: g.m.low[c] for c in C}).items()}, 0), g.m.R[1])


def split_images(w, N, C):
    """One honest place gets another image of a cheater than the others do. Each answers once and the pads cancel, so two sets show its share of the trapdoor. f + 1 such shares give it."""
    g, got = ibe(w, N, C, 2 * (N // 3)), {}
    votes, c = g.run(1)[:g.T], g.p[g.c[0]]
    for h in g.A:
        rest, ys = [i for i in g.good if i != h], []
        for some in (rest[:g.f], rest[-g.f:]):
            S = sorted([h] + some + g.c)
            one = g.ask(S, "show", commits=g.ask(S, "commit", view=1, votes=votes, S=S, req=g.request([(1, S)], votes)))
            two = [(j, w.add(x, w.const(7 * GAD * (j == c.i)))) for j, x in one]
            out, r = g.ask([h], "answer", images=one) + g.ask(some, "answer", images=two), c.mem["flood"]
            if len(out) <= g.f:
                return False
            z1, z2 = (c.digits(r, x)[1] for x in (one, two))
            strip = sum((1 if i < k else -1) * w.draw(g.p[k].disk["pair"][i], "pad", (r["idn"], S, r["c"]))[1] for i in [h] + some for k in C)
            known = z2 * (w.read({g.m.pt[k]: w.const(0) for k in [h] + some} | {g.m.pt[k]: g.m.low[k] for k in C}, 0)[1])
            ys.append(((sum(x[1] for _, x in out) - strip + known) % Q, g.m.weight(S, h) * (z1 - z2) % Q))
        (y1, c1), (y2, c2) = ys
        t = c2 * pow(c1, -1, Q) % Q
        got[h] = w.const((y1 - nearest(t, (y2 - t * y1) % Q)) * pow(c1, -1, Q))
    return same(w.read({g.m.pt[j]: x for j, x in (got | {k: g.m.low[k] for k in C}).items()}, 0), g.m.R[1])


def replayed(w, N, C):
    """A second request on the same view and set gets the signed commitments and the images of the first."""
    g = ibe(w, N, C, 2 * (N // 3))
    S, votes = sorted(g.A + g.c), g.run(1)[:g.T]
    flood(g, S, 1, votes)
    g.ask(S, "commit", view=1, votes=votes, S=S, req=g.request([(1, S)], votes))
    g.ask(S, "show", commits=[g.com[j] for j in S])
    g.ask(S, "answer", images=g.last)
    return w.knows(g.m.R[1])


def again(w, N, C, how):
    """A second answer on one mask, after other images, other commitments or a restart."""
    g = ibe(w, N, C, 2 * (N // 3))
    S, c = sorted(g.A + g.c), g.p[g.c[0]]
    if how == "outside":
        g.ask(g.B, "commit", view=1, votes=(v := g.run(1)[:g.T]), S=S, req=g.request([(1, S)], v))
    flood(g, S, 1, g.run(1)[:g.T])
    x = w.add(c.mem["flood"]["w"], w.const(GAD * 7))
    how == "restart" and [g.p[h].restart() for h in g.A]
    if how != "images":
        g.ask(S + (g.B if how == "outside" else []), "show", commits=[g.com[j] if j != c.i else c.pledge(c.mem["flood"], x) for j in S])
    g.ask(S + (g.B if how == "outside" else []), "answer", images=[(j, y if j != c.i else x) for j, y in g.last])
    return w.knows(g.m.R[1])


def capped(w, N, C, how):
    """Each place may answer once, so the cap of all keys lies below 2. The adversary asks each group of f + 1 honest places, after restarts or in later epochs."""
    g, n = None, 0
    for e in range(1, 4 if how == "epochs" else 2):
        g = ibe(w, N, C, 2 * (N // 3), epoch=e, old=g, cap=1)
        votes = g.run(1)[:g.T]
        for A in combinations(g.good, g.f + 1):
            n += g.opens(1, flood(g, sorted(A + tuple(g.c)), 1, votes))
            how == "restart" and [p.restart() for p in g.p.values()]
    return n >= 2


def under_fhe(w, N, C, how):
    """T words open a handle. View 1 is open, and so is its short key."""
    g = ibe(w, N, C, **(dict(keyed=set(range(1, 40)), V=39) if how == "pass" else dict(keyed={1, 2})))
    h = g.p[g.good[0]]
    if how == "unkeyed":      # a message to a view that has no short key never opens
        return bool(h.seal(view=3, label=b"a", msg=w.const(5))) and evaluate(g, g.good, 3) is None
    g.run(1)
    w.tell(w.F(h.disk["fhe"], "short", 1))
    if how == "handle":
        return evaluate(g, g.good, 2, handle=("trapdoor",)) == ("trapdoor",)
    if how == "under":
        x = evaluate(g, g.good, 2, under=1)
        return bool(x and h.inside(x) and w.show(h.shown(x))) and w.knows(h.secret_key(x))
    if how == "pass":      # a false pass on a view whose first attempt fails
        u = next(u for u in range(2, 40) if not h.boxed(h.ident(g.m.pk, u), "seed", 0))
        x = evaluate(g, g.A, u, {0: 1})
        return bool(x and h.inside(x))
    idn = h.ident(g.m.pk, 2)
    first = next(t for t in range(40) if h.boxed(idn, "seed", t))
    if how == "pad":      # a false fail opens a later ciphertext, and a new request opens the true one
        x = [evaluate(g, g.A, 2, {first: 0}), evaluate(g, g.A[:1] + g.B, 2)]
        [w.show(h.shown(y)) for y in x if y]
        return bool(x[1]) and w.knows(h.secret_key(x[1]))
    one = evaluate(g, g.A, 2)
    two = evaluate(g, g.A[:1] + g.B, 2, **(dict(coins="other") if how == "coins" else dict(lie={first: 0})))
    return len({h.inside(x) for x in (one, two) if x} - {None}) == 2


def bare_shares(w, N, C):
    """Under FHE, shares of one honest place in two sets show its point, if no hidden pad lies on them."""
    g, got = ibe(w, N, C, 2 * (N // 3), keyed={2}), {}
    for h in g.A:
        rest, ys = [i for i in g.good if i != h], []
        for S in (sorted([h] + rest[:g.f] + g.c), sorted([h] + rest[-g.f:] + g.c)):
            g.p[h].start(view=2, S=S, req=g.request([(2, S)], []))
            y = w.show(g.p[h].part(view=2, handle=b"ct"))
            strip = sum((1 if h < c else -1) * w.draw(g.p[c].disk["pair"][h], "share", 2, S, b"ct")[1] for c in C if "K share pads" not in w.drop)
            ys.append(((y[1] - strip) % Q, g.m.weight(S, h)))
        (y1, c1), (y2, c2) = ys
        t = c2 * pow(c1, -1, Q) % Q
        got[h] = w.const((y1 - nearest(t, (y2 - t * y1) % Q)) * pow(c1, -1, Q))
    return same(w.read({g.m.pt[j]: x for j, x in (got | {c: g.m.low[c] for c in C}).items()}, 0), g.m.R[1])


honest += sizes(ibe_calm)
table += [("K own key", "K: a block names a key of the leader: the message is read", sizes(false_key, "block")), ("K key from chain", "K: a sender takes the key from a message: the same", sizes(false_key, "message")),
          ("K identity names view", "K: one identity for all views: the key of a later view", sizes(later, "view")), ("K identity names epoch", "K: the key of the same view in the epoch before serves", sizes(later, "epoch")),
          ("K certificate at voters, K certificate", "K: extraction with no certificate: the key of a later view", sizes(later, "none") + sizes(later, "none", True)), ("K certificate view at voters, K certificate view", "K: a certificate of another view: the same", sizes(later, "other") + sizes(later, "other", True)),
          ("K target ahead", "K: a message to an open view is read", sizes(false_key, "open")), ("K seal keyed", "K: under FHE, a message to a view with no short key is lost", sizes(under_fhe, "unkeyed")),
          ("K label", "K: a copy opens under another label", sizes(opening, "label")), ("K tag", "K: a changed message opens", sizes(opening, "body")),
          ("K first key", "K: two keys that pass give two verdicts, on an ideal ciphertext", sizes(opening, "two")),
          ("K request final", "K: an old certificate spends the pool: no key", sizes(burnt, "anyone")), ("K no second key at voters", "K: requests after the key spend it: the same", sizes(burnt, "leader")),
          ("K certificate at voters", "K: requests on a view with no certificate spend it: the same", sizes(burnt, "ahead")), ("K certificate view at voters", "K: the same on a certificate of another view", sizes(burnt, "ahead on one")),
          ("K digits formed", "K: digits from the message: the key of a later view", sizes(later, "digits")), ("K decode", "K: openings with no decoding: the same", sizes(later, "decode")),
          ("K one request", "K: one block names all attempts: the pool is spent, no key", sizes(burnt, "many")), ("K block key, K passing keys bar", "K: a junk key bars the joins of its view: no key", sizes(burnt, "junk")),
          ("K block key, K passing keys bar at voters", "K: a junk key bars the requests on its view: no key", sizes(burnt, "junk")),
          ("K next attempt, K unspent", "K: one attempt for two views: the trapdoor shows", sizes(twice, "again")), ("K next attempt, K mark on disk", "K: the same after a restart", sizes(twice, "restart")),
          ("K next attempt, K echoes", "K: the same in two groups", sizes(twice, "groups")), ("K next attempt, K echoes distinct", "K: the same on repeated echoes", sizes(twice, "repeat")),
          ("K pool of epoch", "K: a pool serves two epochs: the same", sizes(carried)),
          ("K set in block", "K: an outsider spends one count: only sets with cheaters give a key", sizes(drained, "none") + sizes(drained, "none", True)),
          ("K request once", "K: an old request is sent again: the same", sizes(drained, "again") + sizes(drained, "again", True)),
          ("K parts formed", "K: parts of the leader's choice: keys past the cap, or no key", sizes(shared_out, "over") + sizes(shared_out, "none")),
          ("K seal part", "K: a message to an epoch with no part is lost", sizes(shared_out, "seal")),
          ("K pad inside", "K: under FHE, the pad comes after the product: the key shows with no vote", sizes(under_fhe, "pad")), ("K share pads", "K: under FHE, shares with no pads: the shared secret shows", sizes(bare_shares)),
          ("K release after pass", "K: rejected answers are released: 16 signs show, in a model of the test", sizes(rejected)), ("K block key, K key test", "K: a false key stands first: the message is refused", sizes(opening, "junk")),
          ("K seed hashes images", "K: flooded, a digit seed known ahead: the key of a later view", sizes(later, "shift", True)),
          ("K pads", "K: flooded, answers with no pads: the trapdoor shows", sizes(bare_parts, "none")), ("K pads name run", "K: flooded, pads that repeat: the same", sizes(bare_parts, "name")),
          ("K set size", "K: flooded, a set with one honest place: the same", sizes(bare_parts, "size")), ("K set distinct", "K: flooded, a set that repeats a cheater: the same", sizes(bare_parts, "repeat")),
          ("K images open", "K: flooded, other images at one place: the same", sizes(split_images)),
          ("K images open, K answer once", "K: flooded, a second answer on other images: the same", sizes(again, "images")), ("K show once, K answer once", "K: flooded, on other commitments: the same", sizes(again, "commits")),
          ("K mask in memory", "K: flooded, a mask that outlasts a restart: the same", sizes(again, "restart")),
          ("K cap", "K: flooded, more keys than the cap", sizes(capped, "groups")), ("K count on disk", "K: flooded, the same after restarts", sizes(capped, "restart")),
          ("K cap in parts", "K: flooded, the same over three epochs", sizes(capped, "epochs")),
          ("K own evaluation", "K: under FHE, the trapdoor is decrypted", sizes(under_fhe, "handle")), ("K short key of view", "K: under FHE, a key opens under the short key of an open view", sizes(under_fhe, "under")),
          ("K coins follow", "K: under FHE, two keys for one view", sizes(under_fhe, "coins")), ("K key times verdict", "K: under FHE, a fitted share of a verdict: a rejected key opens", sizes(under_fhe, "pass")),
          ("K key times earlier", "K: under FHE, a false fail on the first pass: a second key opens", sizes(under_fhe, "two"))]
idle += [("K next attempt", "the next attempt alone", sum((sizes(twice, x) for x in ("again", "restart", "groups", "repeat")), [])),
         ("K unspent", "an unspent attempt alone", sizes(twice, "again")), ("K mark on disk", "its mark on disk alone", sizes(twice, "restart")), ("K echoes", "echoes on the pair alone", sizes(twice, "groups")),
         ("K echoes distinct", "distinct echoes alone", sizes(twice, "repeat")), ("K block key", "the test of a key at voters alone", sizes(burnt, "junk") + sizes(opening, "junk")),
         ("K passing keys bar", "the test of a key before a join alone", sizes(burnt, "junk")), ("K passing keys bar at voters", "the test of a key before a vote on a request alone", sizes(burnt, "junk")), ("K key test", "the test of a key at a reader alone", sizes(opening, "junk")),
         ("K seed after image", "the order of image and seed", sizes(later, "early")),
         ("K answer once", "one answer alone", sizes(again, "images") + sizes(again, "commits")), ("K show once", "one list of commitments alone", sizes(again, "commits")),
         ("K all commit", "a commitment from each place", sizes(later, "missing", True)), ("K commits signed", "signatures on commitments", sizes(later, "unsigned", True)),
         ("K own commit", "the own commitment", sizes(replayed)), ("K set own", "the own place in the set", sizes(again, "outside")),
         ("K no second key", "the bar on a join after the key", sizes(burnt, "leader"))]
idle += [(r, t + " at a join alone", sizes(later, how) + sizes(later, how, True)) for r, t, how in (("K certificate", "a certificate", "none"), ("K certificate view", "its view", "other"))]
