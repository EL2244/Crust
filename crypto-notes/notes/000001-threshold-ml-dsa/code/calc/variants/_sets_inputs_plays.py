"""Plays for sets_machinery_inputs.py. A case is (N, corrupt holders, m, l): the lemmas rest on the links of m, and l is another honest holder.

A play gives the set of its gains, or a truth value for the one gain of its row. A puppet is the attacker in the place of an honest holder.
"""
from _sets_inputs_batch import *

FIVE = tuple((5, C, m, l) for C in combinations(range(5), 2) for m in range(5) for l in range(5) if m != l and not {m, l} & set(C))      # all 60 cases
SEVEN = tuple((7, C, g[i % 5], g[(i + 1 + i // 5 % 4) % 5]) for i, C in enumerate(combinations(range(7), 2)) for g in [[j for j in range(7) if j not in C]])      # each pair of cheaters once
CASES = FIVE + SEVEN
PAIR, KEPT, STORE = "a pair key", "stored", "a store"
def off(m): return lambda x, j, l: m not in (j, l)                       # relays: all but the ciphertexts to and from m
def made(m): return lambda x, j, l: j != m                               # authentic: all but those that m makes
def first(m, auth=False): return lambda x, j, l: x == 1 or (made if auth else off)(m)(x, j, l)      # a second scheme: all of the first too
def every(x, j, l): return True                                          # strings: all
def hs(c, n=3): return tuple(sorted({c[2], *c[1]}))[:n] if n == 3 else c[1]
def broken(c, F): return every if F[2][3] else first(c[2], F[2][1]) if F[2][2] else made(c[2]) if F[2][1] else off(c[2])
def group(net, c, F, **kw): return Group(net, c[0], c[1], F, kw.pop("hand", None) or broken(c, F), **kw)
def each(play, *a, cases=CASES, **kw): return [(c, lambda net, c=c: play(net, c, *a, **kw)) for c in cases]
def maker(c): return (rest := [j for j in range(c[0]) if j not in c[1]])[sum(c[1]) % len(rest)]      # the maker of the one seed that the cheaters lack


def won(g, F=None):
    keys = g.ends(F)
    return {x for x, ok in ((PAIR, keys), (KEPT, g.kept(keys)), (STORE, g.falls())) if ok}


def form(c, what):
    N = c[0]
    return {"plain": four(), "signed": four(auth="signed"), "lasting": four(auth="lasting"), "two": four(two=True), "two signed": four(auth="signed", two=True),
            "two lasting": four(auth="lasting", two=True), "strings": four(hs=hs(c)), "strings alone": four(relays=False, hs=range(N - 1)), "base": four(relays=False),
            "all": four(col="fourth", auth="lasting", two=True, hs=hs(c)), "44": four(44, "lean", False, streams="aes"), "65": four(65, "spec", False, streams="white"),
            "white": four(streams="white"), "dealt": four(relays=False, auth="dealt"), "44 white": four(44, "spec", False, streams="white")}[what]


def honest(net, c, what, how="one run"):
    """All store one name and admit it, an outsider publishes, and no key shows. Two batches then show blocks under the seed that the cheaters lack."""
    F = form(c, what)
    g = group(net, c, F, further=how == "two runs" and what != "dealt", **(dict(hand=lambda *a: False) if not (F[2][0] or F[2][3]) else {}))
    lst = g.holders if how != "short" else tuple(sorted({*c[1], c[2], *g.good[:3]}))
    if what == "dealt":
        names = g.deal() if how == "one run" else g.drive(g.terms("joined", run=g.deal("pairs")[c[2]]))
    elif how == "two runs":
        run = g.drive(g.terms("pairs", g.all))
        names = g.drive(g.terms("joined", run=run[c[2]]))
    else:
        names = g.drive(g.terms(lst=lst))
    for p in g.p.values():
        p.restart()
    ok = g.key(names, lists=[lst]) == set(lst) and Outsider(net, lst, F, net.digest(lst, g.ent)).publish(reports={j: g.p[j].report(kid=KID) for j in lst})
    U, su = tuple(c[1]), g.p[c[2]].disk["stored"][names[c[2]]]
    return ok and not won(g) and (how != "one run" or all((y == blocks(g.p[c[2]], su, r, use, U)).all() for y, r, use in shown(g, names, 2, numbers=4)))


def passive(net, c, what, seeds=False, known=False, whole=False):
    """An honest run, or none if the form is refused. The attacker only listens. With known it has the fresh bytes of row 4, and with seeds the key seeds of the first scheme.
    With whole, or with known alone, no ciphertext is broken."""
    F = what(c) if callable(what) else what if isinstance(what, tuple) else form(c, what)
    if known:
        net.bytes = b"known"
        net.tell(net.bytes)
    g = group(net, c, F, **(dict(hand=lambda x, j, l: False) if whole or known and not seeds else {}))
    if seeds and g.ok:
        net.tell(*[p.disk["seed"][1] for p in g.p.values()])
    return g.ok and bool(g.key(g.drive(g.terms()))) and won(g)


def alone(g, cast, ent=None, hook=lambda s, v, x: x):
    """A set-up in which the attacker plays the honest holders that the cast lacks."""
    g.key({j: x for j, x in g.drive(g.terms(), cast, ent, hook).items() if cast[j] is g.p[j]})
    return won(g)


def but(g, m): return g.cast(*set(g.good) - {m})


def solo(net, c, what):
    g = group(net, c, form(c, what))
    return alone(g, but(g, c[2]))


def stranger(net, c, what, part):
    """The list in the request has a stranger's entry at the number of m, beside the true digest."""
    g, m = group(net, c, form(c, what)), c[2]
    cast, ent = but(g, m), g.copy()
    if part == "ct":
        g.make(m, ent, cast[m])
    elif part == "vk":
        ent[m]["vk"] = cast[m].entry()["vk"]
    else:
        ent[m]["ek"][part] = cast[m].entry()["ek"][part]
    return alone(g, cast, ent)


def later(net, c, published=True):
    """Row 6 is broken: all records hold a stranger's key for signing at the number of m. All run truly and an outsider publishes. The stranger then plays m in a second set-up.
    This second set-up needs no dropped rule. The test of m bars the publication only."""
    g, m = group(net, c, form(c, "signed")), c[2]
    cast = but(g, m)
    g.ent[m]["vk"] = cast[m].entry()["vk"]
    signed = lambda v, x: net.sign(cast[m].disk["sig"], *g.p[v].signed(m, g.p[v].run["name"], x["digs"][m]))
    g.key(g.drive(g.terms(), hook=lambda s, v, x: x | dict(sigs=x["sigs"] | {m: signed(v, x)}) if s == "one" and m in x["sigs"] else x))
    out = Outsider(net, g.holders, g.F, net.digest(g.holders, g.ent)).publish(reports={j: g.p[j].report(kid=KID) for j in g.holders})
    return (out or not published) and alone(g, cast)


def swapped(net, c, filed=False):
    """Row 6 is broken: the record lists, at all places of m, the lasting ciphertext that m made for a cheater. With filed, m reads each secret under l and the key of l, whatever digest stands there."""
    g, m = group(net, c, form(c, "lasting")), c[2]
    if filed:
        g.p[m].own = lambda p, ent: g.p[m].disk["kept"][p + (ent[p[1]]["ek"][1],)]
    for l in g.good:
        if l != m:
            g.ent[m]["cd"][1, l] = g.ent[m]["cd"][1, c[1][0]]
    return alone(g, g.cast(m))


def planted(net, c, stage):
    """Ciphertexts of the attacker stand for the lasting ones from m, at the start or in step 1."""
    g, m = group(net, c, form(c, "lasting")), c[2]
    cast, ent = but(g, m), g.copy()
    g.make(m, ent, cast[m])
    cast[m].own = lambda p, e: cast[m].disk["kept"][p + (e[p[1]]["ek"][1],)]
    return alone(g, cast, hook=lambda s, v, x: x | dict(cts=x["cts"] | {(1, m): g.ct[ent[m]["cd"][1, v]]}) if s == stage and v != m else x)


def repeated(net, c):
    """The source of bytes repeats, and m also makes lasting ciphertexts for a second list, which has a key of the attacker at the number of l."""
    net.bytes = net.rng.bytes(72)
    g, m, l = group(net, c, form(c, "lasting")), c[2], c[3]
    net.show(g.p[m].lasting(keys={(1, a): g.ent[a]["ek"][1] for a in g.all if a != m} | {(1, l): Puppet(g.p[l]).entry()["ek"][1]}))
    g.key(g.drive(g.terms()))
    return won(g)


def replay(net, c):
    """All secrets of an earlier run have shown, and the ciphertexts and the signature of m come again."""
    g, m, old = group(net, c, form(c, "signed"), hand=every), c[2], {}
    g.drive(g.terms(), hook=lambda s, v, x: old.update({v: x} if s == "one" else {}) or x, upto="two")
    net.hand, net.formed = made(m), []
    cast = but(g, m)

    def again(named=cast[m].named, **x):
        named(**x)
        cts = {(1, v): old[v]["cts"][1, m] for v in old if v != m}
        cast[m].run["sent"] = {p: (ct, cast[m].decaps(1, ct)) for p, ct in cts.items()}
        return dict(cts=cts, digs=old[c[3]]["digs"][m], sig=old[c[3]]["sigs"][m])
    cast[m].named = again
    return alone(g, cast)


def swap(net, c, what, x=1):
    """m signs truly. The attacker then replaces a ciphertext from m to l, and plays m toward l."""
    g, m, l = group(net, c, form(c, what)), c[2], c[3]
    pup, t = Puppet(g.p[m]), g.terms()

    def hook(s, v, msg):
        if v == m and s in ("start", "named"):
            out = getattr(pup, s)(**msg)
            if s == "named":
                hook.ct = out["cts"][x, l]
        if (s, v) == ("one", m):
            for p, (ct, e) in g.p[m].run["sent"].items():
                pup.run["sent"][p] = pup.run["sent"][p] if p == (x, l) else (ct, net.know(e))
            hook.parts = pup.one(**msg)
        if (s, v) == ("one", l):
            return msg | dict(cts=msg["cts"] | {(x, m): hook.ct})
        return dict(parts=msg["parts"] | {m: hook.parts[l]}) if (s, v) == ("two", l) else msg
    g.drive(t, hook=hook)
    return won(g)


def resent(net, c, what, x=1):
    """m signs truly. The attacker passes on its salt, digests and signature, puts ciphertexts of its own for those of m in scheme x, and plays m toward all."""
    g, m = group(net, c, form(c, what)), c[2]
    cast, real = but(g, m), g.p[m]
    pup = cast[m]

    def start(start=pup.start, **msg):
        start(**msg)
        return real.start(**msg)

    def named(named=pup.named, **msg):
        own, true = named(**msg), net.show(real.named(**msg))
        pup.run["sent"] |= {p: (ct, net.know(e)) for p, (ct, e) in real.run["sent"].items() if p[0] != x}
        return true | dict(cts={p: pup.run["sent"][p][0] for p in own["cts"]})
    pup.start, pup.named = start, named
    return alone(g, cast)


def bend(net, c, how):
    """The lists from m are cut, shifted, copied into the list of a cheater, or replaced by the receiver's own."""
    g, m = group(net, c, form(c, "plain")), c[2]
    y, own, lam = g.p[c[1][0]], {}, {}

    def hook(s, v, x):
        if s != "two":
            return x
        lam.update(y.run.get("lam", {}))
        if v == m or v in g.C:
            return x
        parts, (body, tag) = dict(x["parts"]), x["parts"][m]
        if how == "copied":
            at = (body + [bytes(36)] * 9)[:len(parts[y.j][0])]
            parts[y.j] = (at, y.mac(lam[v], y.j, v, at))
        else:
            parts[m] = {"cut": ([], tag), "shifted": ([xor(b, bytes([1] * len(b))) for b in body], tag), "own": own[v] if len(own[v][0]) == len(body) else parts[m]}[how]
        return dict(parts=parts)
    for j in set(g.good) - {m}:
        g.p[j].one = lambda j=j, one=g.p[j].one, **x: own.setdefault(j, (out := one(**x))[m]) and out
    g.drive(g.terms(), hook=hook)
    return won(g)


def ends_at(c, v): return {a for a in range(c[0]) if a not in (v, c[2]) and near(c[2], *lo(a, v)) == a}      # the near ends of the pairs whose far end is v, for the relay m


def starved(net, c, how, kind):
    """All run truly, but the part from m to one holder v is left out or cut. So v has no value of m in its keys toward near ends, and the attacker then speaks for these ends toward v.
    In a run for pair keys v is the far end of an honest pair. In a set-up v is the maker of the seed that the cheaters lack, and the copies of other seeds are shifted to fit those of v."""
    g, m = group(net, c, form(c, "plain")), c[2]
    p = lo(c[3], next(a for a in g.good if a not in c[2:]))
    v = sum(p) - near(m, *p) if kind == "pairs" or maker(c) == m else maker(c)
    V, Q = g.p[v], ends_at(c, v)

    def hook(s, to, x):
        if (s, to) == ("two", v):
            return dict(parts={j: y if j != m else ([], y[1]) for j, y in x["parts"].items() if j != m or how == "cut"})
        if s not in ("echo", "store") or not V.run:
            return x
        name, parts, key = V.run["name"], dict(x["parts"]), lambda a: net.know(V.run["k"][a])
        if (s, to) == ("store", v):
            both = lambda a: [H("seed", net.know(k), name, U) for U, k in sorted(V.run["seeds"].items()) if a not in U]
            return dict(parts=parts | {a: net.F(key(a), "echo", name, a, v, H(both(a)), size=32) for a in Q})
        for U, a, b, _ in V.makers() if s == "echo" else ():
            if a in Q and U in parts.get(a, {}):
                true = net.know(g.p[a].run["seeds"][U])
                new = xor(true, net.F(key(a), "send", name, U, a, v, size=36)) if to == v else xor(parts[a][U], xor(true, net.know(V.run["seeds"][U]))) if b == v else parts[a][U]
                parts[a] = parts[a] | {U: new}
        return dict(parts=parts)
    names = g.drive(g.terms(kind), hook=hook)
    g.key(names if kind == "setup" else {})
    return won(g)


def lists(net, c):
    """Three runs on lasting ciphertexts: on two shorter lists, each without one cheater, and then on the whole list."""
    g = group(net, c, form(c, "lasting"))
    for out in c[1]:
        g.drive(g.terms(lst=tuple(j for j in g.all if j != out)))
    g.key(g.drive(g.terms()))
    return won(g)


def lacks(net, c):
    F = form(c, "strings")
    g = group(net, c, F, lack=[lo(c[2], l) for l in range(c[0])])
    g.key(g.drive(g.terms()))
    return won(g)


def share(net, p, other, entry):
    """A string between the holder p and a cheater, which stands at the number other with this entry."""
    x = p.draw(other=other, entry=entry) if p.j < other else net.rng.bytes(36)
    if p.j > other:
        p.carry(other=other, entry=entry, string=x)
    net.tell(x)
    return x


def filed(net, c):
    """l sits in a second record too, where a cheater at the number of m lists a copy of the ML-KEM key of m. Their string comes first."""
    g, m, l = group(net, c, form(c, "strings"), lack=[lo(c[2], c[3])]), c[2], c[3]
    cast = g.cast(l)
    cast[m].disk["string"][l] = share(net, g.p[l], m, g.ent[m] | dict(link=cast[m].link))
    g.hand_over(*lo(m, l))
    for a in set(g.good) - {m, l}:                                               # puppets agree on a string of their own
        net.tell(x := net.rng.bytes(36))
        cast[m].disk["string"][a] = cast[a].disk["string"][m] = x
    return alone(g, cast)


def twice(net, c):
    """m makes second seeds under the same link, and takes strings for them. The first record moves, and the attacker reads the second store once."""
    g, m = group(net, c, form(c, "strings")), c[2]
    p = Holder(net, m)
    e = p.take(four=g.F, link=g.p[m].link)
    for l in set(g.good) - {m}:                                                  # the lower end draws
        if l < m:
            p.carry(other=l, entry=g.ent[l], string=g.p[l].draw(other=m, entry=e))
        else:
            g.p[l].carry(other=m, entry=e, string=p.draw(other=l, entry=g.ent[l]))
    g.key(g.drive(g.terms()))
    for j in g.good:
        g.p[j].move()
    p.read()
    return g.falls()


def mirror(net, c, what, kind="setup", true=False):
    """Cheaters copy all entries of the true record into a second one, under links of their own. l shares strings with them and runs there."""
    g, l = group(net, c, form(c, what)), c[3]
    cast, B = g.cast(l), g.copy()
    for p in set(g.good) - {l}:
        B[p]["link"] = cast[p].link
    for p, q in combinations(g.all, 2):
        if cast[p] is not g.p[p] or cast[q] is not g.p[q]:
            real, other = (p, q) if cast[p] is g.p[p] else (q, p)
            x = cast[other].disk["string"][real] = share(net, cast[real], other, B[other])
            if cast[real] is not g.p[real]:
                cast[real].disk["string"][other] = x
    names = g.drive(g.terms(kind, ent=B), cast, B)
    if kind == "pairs":
        names = g.drive(g.terms("joined", ent=None if true else B, run=names.get(l)), cast, None if true else B)
    g.key({j: x for j, x in names.items() if j == l})
    return g.falls()


def second(net, c, what, how="run"):
    """l also sits in a record of strangers. A set-up or a deal for them is offered to the true key, or their dealt pair keys lie under a set-up on the true list."""
    F, l = form(c, what), c[3]
    g, B = group(net, c, F, hand=lambda *a: False), Group(net, c[0], set(range(c[0])) - {l}, F)
    B.p[l], B.ent[l] = g.p[l], g.ent[l]
    names = B.drive(B.terms()) if how == "run" else B.deal() if how == "deal" else g.drive(g.terms("joined", run=B.deal("pairs")[l]), B.p)
    g.key({j: x for j, x in names.items() if j == l})
    return g.falls()


def further(net, c, more=3, early=False):
    """The holders with strings are three further parties of the run for pair keys, all corrupt, or the two cheaters. With early, the keys of this run count before any set-up joins it."""
    g = group(net, c, four(hs=range(c[0], c[0] + 3) if more else c[1]), further=more)
    run = g.drive(g.terms("pairs", g.all))
    if early:
        return won(g)
    g.key(g.drive(g.terms("joined", run=run[c[2]])))
    return g.falls()


def under(net, c, told=False):
    """The run for pair keys lists a stranger's key for signing at the number of m. The set-up on it has the true digest, beside the true entries or those of the run."""
    g, m = group(net, c, form(c, "signed")), c[2]
    cast, ent = but(g, m), g.copy()
    ent[m]["vk"] = cast[m].entry()["vk"]
    run = g.drive(g.terms("pairs", ent=ent), cast, ent)
    g.key({j: x for j, x in g.drive(g.terms("joined", run=run[m]), cast, ent if told else None).items() if j != m})
    return g.falls()


def undealt(net, c):
    """The key relies on a dealer and admits its deal. The callers then pass on an own run in the form of the base, with all ciphertexts broken."""
    g = group(net, c, form(c, "dealt"), hand=every)
    assert g.key(g.deal()) == set(g.holders)
    g.key(g.drive(g.terms(F=form(c, "base"))))
    return g.falls()


def two_lists(net, c, what):
    """m runs a list with strangers at all honest numbers but those of m and l, and l the true list, on the same salts."""
    g, m, l = group(net, c, form(c, what)), c[2], c[3]
    cast, B = g.cast(m, l), g.copy()
    for a in set(g.good) - {m, l}:
        B[a] |= dict(ek=cast[a].entry()["ek"], vk=g.ent[a]["vk"] and cast[a].entry()["vk"])
    names = g.drive(g.terms(), cast, hook=lambda s, v, x: x | dict(terms=g.terms(ent=B), ent=B) if (s, v) == ("start", m) else x)
    net.formed = [x for x in net.formed if x[0] is g.p[l]]                       # the other ends of m are strangers
    g.key({j: x for j, x in names.items() if j == l})
    return won(g)


def weaker(net, c, how, there=False):
    """A request names the form of the base, and the callers pass it on: for a set-up, or for the run under a set-up. With there, what no key admits counts: the pair keys of the weaker run, or the seeds of a set-up stored on it."""
    g = group(net, c, form(c, "plain"))
    if how == "set-up":
        names = g.drive(g.terms(F=form(c, "base")))
    else:
        run = g.drive(g.terms("pairs", F=form(c, "base")))
        names = g.drive(g.terms("joined", run=run[c[2]])) if c[2] in run else {}
    admitted = g.key(names) - g.C
    if there == "stored":
        return not admitted and any(set(g.p[j].disk["stored"][x]["seeds"].values()) <= net.close() for j, x in names.items() if j in g.good)
    return not admitted and won(g, form(c, "base")) if there else won(g)


def relied(net, c):
    """The holders run the form of the base, and the outsider's record names relays."""
    g = group(net, c, form(c, "base"), hand=off(c[2]))
    g.key(g.drive(g.terms()))
    return Outsider(net, g.holders, form(c, "plain"), net.digest(g.holders, g.ent)).publish(reports={j: g.p[j].report(kid=KID) for j in g.holders}) and g.falls()


def late(net, c, what, how=None, reads=1, hand=lambda *a: False):
    """The key moves, and the attacker then reads what one honest holder, or each, still holds."""
    g, m = group(net, c, form(c, what), hand=hand), c[2 if hand else 3]
    g.key(g.drive(g.terms()))
    if how:
        g.drive(g.terms(), upto="two" if how == "open" else "echo", hook=lambda s, v, x: dict(parts={}) if s == "two" else x)
    for j in g.good:
        g.p[j].move()
    for j in [m] if reads == 1 else g.good:
        g.p[j].read()
    return g.falls()


def cipher(net, c, what, run=None, numbers=4, told=None, restart=False, cap=4):
    """A search on the blocks that 64 batches show. run names the streams of the set-up, if they are not those of the profile. With restart all holders load their stores first."""
    F = what if isinstance(what, tuple) else form(c, what)
    g = group(net, c, F, hand=lambda *a: False)
    names = g.drive(g.terms(F=F[:3] + (run or F[3],))) if g.ok else {}
    g.key(names, numbers=cap)
    for p in g.p.values() if restart else ():
        p.restart()
    return len(names) == c[0] and found(g, shown(g, names, numbers=numbers, **(dict(form=told) if told else {})))


def checked(net, c, col, values, shape, lie, dot=False):
    g = group(net, c, four(87 if col == "fourth" else 44, col, False), hand=lambda *a: False)
    g.key(names := g.drive(g.terms()))
    return batch(g, names, values, shape, dot, lie)


def fair(net, c, *a, **kw):
    """A batch passes with true products, and one false lane in each row fails it."""
    return checked(net, c, *a, lambda reply, rid: 0, **kw) == (True, True) and checked(net, c, *a, lambda reply, rid: np.eye(*reply.shape, 3, int), **kw) == (False, False)


def cancel(net, c, col, values, shape, dot=False):
    """The coordinator adds the coefficients of the modulus to the first lanes of the reply."""
    m, d, low = RINGS[87 if col == "fourth" else 44, col, values][:3]
    lie = np.zeros(shape, np.int64)
    lie[0, :d + 1] = [(i == d) - low.get(i, 0) for i in range(d + 1)]
    return checked(net, c, col, values, shape, lambda reply, rid: lie, dot) == (True, False)


def split(net, c):
    """X^26 - X - 9 has the root 247 modulo 509. The coordinator adds multiples of its cofactor to two groups, and hashes up to 4,000 such replies until the weighted sum has this root."""
    R, cofactor, carry = ring("for 1021"), [], 0
    for a in [1] + [0] * 24 + [-1]:
        carry = (carry * 247 + a) % 509
        cofactor.insert(0, carry)

    def lie(reply, rid):
        for x in net.rng.integers(1, 509, (4000, 2)):
            out = np.outer(x, cofactor).reshape(1, 52) % 509
            if x @ R.weights(H("chain", rid, (reply + out) % 509), 2) @ [pow(247, i, 509) for i in range(26)] % 509 == 0:
                break
        return out
    return checked(net, c, "spec", "509", (1, 52), lie) == (True, False)


def claims(net, how):
    """More than CAP claims leave under one key."""
    disk, out = {}, []
    ps = [Claimer(net, disk) for _ in range(3)]
    for i in range(3 * CAP):
        if how == "lost" and i == CAP:
            del disk["count"]
        p = ps[i % 3] if how == "twins" else ps[0] if how in ("one", "lost") else Claimer(net, disk, crash=how == "crash")
        out.append(p.claim(question=i))
    return sum(x is not None for x in out) > CAP


def enrolled(net, c, how):
    """A record lists the key of a signing group as the key for signing of m. One approval of an opaque string gives the signature of m."""
    g, m, A = group(net, c, form(c, "signed")), c[2], Approver(net, *[()] * (how == "no list"))
    g.ent[m]["vk"] = A.vk
    cast = but(g, m)

    def approved(named=cast[m].named, **x):
        out = named(**x)
        w = cast[m].signed(m, cast[m].run["name"], out["digs"])
        return out | dict(sig=A.formatted(whole=w) if how == "whole" else A.pair(context=w[0], message=w[1:]))
    cast[m].named = approved
    return alone(g, cast)


def claimed(net):
    A, w = Approver(net), ("frazil-robust/claim, set-up 7", "a claim")
    return net.valid(A.vk, A.pair(context=w[0], message=w[1:]), *w)


def unseen(net, c):
    """Limit 6. A cheater sends the far end of an honest pair another value, under a MAC that holds. True if no test fails before the echoes are compared,
    both ends refuse there, and each honest holder that refuses has a failed echo from an honest holder."""
    g, p = group(net, c, form(c, "plain"), hand=lambda *a: False), lo(c[2], c[3])
    y, lam, failed = g.p[c[1][0]], {}, {}
    v = sum(p) - near(y.j, *p)

    def hook(s, to, x):
        if s == "two":
            lam.update(y.run.get("lam", {}))
            if to == v:
                body = list(x["parts"][y.j][0])
                at = far(g.holders, y.j, v).index(p)
                body[at] = xor(body[at], bytes([1] * len(body[at])))
                return dict(parts=x["parts"] | {y.j: (body, y.mac(lam[v], y.j, v, body))})
        if s == "store" and to in g.good:                                        # for the judge
            failed[to] = {l for l in g.p[to].run["others"] if x["parts"].get(l) != g.p[to].echoed(l, to)}
        return x
    names = g.drive(g.terms(), hook=hook)
    return {f for _, f, _ in net.refused} == {"store"} and not set(p) & set(names) and all(f & set(g.good) for f in failed.values() if f)


def copies(net, c, what):
    """Limit 6. Each holder is copied before a run, so both copies draw the same bytes and reach one name. One cheater takes other coins in the second run.
    True if all store twice under one name, with two values of a pair key between honest holders and of the seed that the cheaters lack."""
    g = group(net, c, form(c, what), hand=lambda *a: False)
    for p in g.p.values():
        p.fresh = lambda size=32, drawn=p.fresh(80): drawn[:size]
    held = lambda names: {j: dict(g.p[j].disk["stored"][names[j]]) for j in g.good}
    one = held(first := g.drive(g.terms()))
    y = g.p[c[1][0]]
    y.coin = lambda *a, **k: net.rng.bytes(32)
    two = held(second := g.drive(g.terms()))
    assert first == second and len(first) == c[0]
    return all(one[j]["seeds"][c[1]] != two[j]["seeds"][c[1]] and any(one[j]["k"][l] != two[j]["k"][l] for l in g.good if l != j) for j in g.good)


def retired(N, what):
    """Limit 7. Nobody is corrupt and no ciphertext is broken. After two set-ups the attacker reads stored forms of the first, and what holders keep for the record:
    the seed of the ML-KEM key and the secrets of lasting ciphertexts. Gives the number of holders whose two stores follow from their own kept secrets, and the fewest holders
    whose kept secrets give all seeds of the first set-up, beside f stores (the least and the most over the choices of these) and alone."""
    net = World(N)
    g = Group(net, N, (), form((N, (), 0, 1), what))
    runs = [g.drive(g.terms()), g.drive(g.terms())]
    seen, store = set(net.known), lambda j, r=0: g.p[j].disk["stored"][runs[r][j]]

    def shows(goal, S, T=()):
        net.known = seen | set(leaves([[g.p[j].disk["seed"], g.p[j].disk["kept"]] for j in S] + [[store(j)["k"], store(j)["seeds"]] for j in T]))
        return set(goal) <= net.close()
    seeds = leaves([store(j)["seeds"] for j in g.all])
    fewest = lambda T: next(n for n in range(N + 1) if any(shows(seeds, S, T) for S in combinations(g.all, n)))
    beside = [fewest(T) for T in list(combinations(g.all, g.f))[::1 if N == 5 else 7]]
    return sum(shows(leaves([store(j, r)["seeds"] for r in (0, 1)]), [j]) for j in g.all), min(beside), max(beside), fewest(())
