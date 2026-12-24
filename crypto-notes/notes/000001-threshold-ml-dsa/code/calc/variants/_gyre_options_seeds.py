"""Plays on Table C for gyre_options_inputs.py: shared seeds. As a rule party 4 is corrupt, the hidden set is (4,), and party 1 makes its seed."""
from _gyre_options_import import *

HID = (4,)


def tape(g, b, seeds):
    """The tape at 0, from one seed for each set."""
    n = g.n
    return sum(vals(need(b.t), "tape", H("batch key", k, n.part("sid in key", b.sid), n.part("U in key", U)), n.part("sid in stream", b.sid), n.part("U in stream", U)) for U, k in seeds.items()) % p


def held(g, h, r): return {U: k for (c, U), (k, _) in g.H[h].disk["at"][r["label"]]["seeds"].items() if c == g.n.record(r)}
def made(g, b, seeds): return bool(g.k) and same(tape(g, b, seeds)[7:7 + n1], g.truth())


def guessed(n, how):
    """The adversary finds the hidden seed, and so the tape of a key generation."""
    g = Game(n, ("seeds",))
    c = g.keys()
    t, rec, mine = g.task("make", c), n.record(c), g.H[4].disk["at"][1]
    x, k = g.handed[rec, HID], None
    if how == "sibling": k = held(g, 4, c)[(2,)]
    if how == "public": k = g.H[4].own(dict(link=ZERO), rec, HID)
    if how == "masks": k = xor(xor(x["parcels"][2][1], g.handed[rec, (3,)]["parcels"][2][1]), held(g, 4, c)[(3,)])
    if how in ("receiver", "record"):
        u, seed, to = t, mine["link"], 4
        if how == "record":
            seed, to = n.rng.bytes(64), 2
            u = dict(t, rec=dict(c, links=[(n.keys("kem", H("kem", seed)), b"") if j == 1 else y for j, y in enumerate(c["links"])]))
        y = (g.H[1].hand(t=u, which="rec", to=[to]) or {}).get(HID)
        if y and to in y["parcels"]:
            ct, z = y["parcels"][to]
            k = xor(z, n.cover(n.decaps(H("kem", seed), ct), ct, n.record(u["rec"]), HID, 1, to, y["kappa"]))
    b = Run(g, t).start()
    g.held(b, b.drive())
    return bool(k) and made(g, b, {**held(g, 4, c), HID: k})


def false_first(n, signed):
    """A seed of the adversary for the hidden set reaches parties 2 and 3 first."""
    g = Game(n, ("seeds",))
    c = g.keys()
    t, rec, k, i = g.task("make", c, hand=False), n.record(c), n.rng.bytes(32), 4 if signed else 1
    kappa, parcels = n.kappa(k, rec, HID), {}
    for l in (2, 3):
        ct, K = n.encaps(c["links"][l - 1][0], n.rng.bytes(32))
        parcels[l] = ct, xor(k, n.cover(K, ct, rec, HID, i, l, kappa))
    sums = {l: H(x) for l, x in parcels.items()}
    sig = g.H[4].sign(g.H[4].disk["at"][1], "handed", rec, HID, kappa, sums)
    [g.H[l].handed(t=t, which="rec", U=HID, kappa=kappa, sums=sums, sig=sig, parcel=parcels[l], **(dict(frm=4) if signed else {})) for l in (2, 3)]
    g.hand(t, "rec")
    told = {**g.hashes(c), HID: kappa}
    b = Run(g, t, (2, 3, 4)).start(hashes=lambda l: told)
    g.held(b, b.drive())
    return made(g, b, {**held(g, 4, c), HID: k})


def second_maker(n):
    """Party 2 is asked to make the seed of party 1. The play wins if the three honest parties make no key."""
    g = Game(n, ("seeds",))
    c = g.keys()
    g.H[2].hand(t=g.task("make", c, hand=False), which="rec", sets=[HID])
    return not g.make(c, (1, 2, 3))


def unequal(n, how):
    """A key moves to a record whose party 1 is corrupt and gives party 2 another seed for the set (4,). Two groups on one product show a point of the nonce."""
    g = Game(n, ("seeds",), bad=(1,))
    old, other = g.make(g.keys((8, 9, 10, 11), form=())), n.rng.bytes(32)
    plain = g.hand

    def alter(i, U, l, x):
        if (U, l) != (HID, 2) or how == "torn": return x
        t = g.now
        rec, e = n.record(t["new"]), g.H[1].disk["at"][2]
        ct, K = n.link(e["link"], t["new"]["links"][1][0])
        kappa = n.kappa(other, rec, U)
        parcel = ct, xor(other, n.cover(K, ct, rec, U, 1, 2, kappa))
        return dict(U=U, kappa=kappa, sums={2: H(parcel)}, sig=g.H[1].sign(e, "handed", rec, U, kappa, {2: H(parcel)}), parcel=parcel)
    g.hand = lambda t, which: (setattr(g, "now", t), plain(t, which, alter))
    fits = lambda r, l: {**g.hashes(r), HID: n.kappa(other, n.record(r), HID)} if l == 2 and how in ("list", "lists") else g.hashes(r)
    k = g.k = g.move(old, (1, 2, 3, 4), erase=False, hashes=fits).k
    told = g.hashes(k["rec"])
    g.H[2].disk["torn"] = how == "torn" and HID
    b = Run(g, g.task("sign", B=1, W=1, **k))
    b.start(hashes=lambda l: fits(k["rec"], l) if how == "lists" else told)
    if not {1, 2, 3} <= b.last.keys(): return False
    first, b.group = b.sum(b.last), (1, 3, 4)
    b.last = b.each("again", (1, 3, 4), group=b.group)
    delta = (tape(g, b, {HID: other}) * (how != "torn") - tape(g, b, {HID: held(g, 1, k["rec"])[HID]}))[2 * n1 + 2:] * weight(HID, 2) % p
    da, dl, gap = delta[:n1], delta[n1:2 * n1], (first - b.sum(b.last)) * pow(int(lag((1, 2, 3), (0,))[0][1]), -1, p) % p
    point = np.array([(int(y) + int(l) - int(a) ** 2) * pow(2 * int(a), -1, p) % p for y, a, l in zip(gap, da, dl)])
    nonce = at0({2: point, 1: b.x[1].a})
    b.drive(), b.sign(b"m", (1, 3, 4))
    return bool(seconds(b)) and same((b.value()[:n1] - nonce) * pow(expand(k["key"], b"m", b.value(-2)[0]), -1, p) % p, g.truth({**k}))


def squares(n):
    """An import, which has no newcomers. Corrupt maker 1 gives party 2 another seed beside the true hash, and two groups on the squares show the random bits."""
    g, h, other = Game(n, ("seeds",), bad=(1,)), Holder(n, "holder"), n.rng.bytes(32)
    plain, s = g.hand, h.disk["stock"]["s"].copy()
    g.hand = lambda t, which: plain(t, which, lambda i, U, l, x: other_seed(g, t, which, U, l, other, x["kappa"]) if (U, l) == (HID, 2) else x)
    t = g.importing(h)
    b = Run(g, t).start()
    if not {1, 2, 3} <= b.last.keys(): return False
    first, b.group = b.sum(b.last), (1, 3, 4)
    b.last = b.each("again", (1, 3, 4), group=b.group)
    sq = b.sum(b.last)
    da = (tape(g, b, {HID: other}) - tape(g, b, {HID: held(g, 1, t["rec"])[HID]}))[2 * claims(t) + 2:] * weight(HID, 2) % p
    gap = (first - sq) * pow(int(lag((1, 2, 3), (0,))[0][1]), -1, p) % p
    a = at0({2: np.array([(int(y) - int(x) ** 2) * pow(2 * int(x), -1, p) % p for y, x in zip(gap, da)]), 1: b.x[1].a})
    r = np.array([(1 + int(x) * pow(root(y), -1, p)) * ((p + 1) // 2) % p for x, y in zip(a, sq)][:BITS])
    gifts = {j: (x[1], x[2], x[3][0]) for j, x in b.drive().items() if x[0] == "gift"}
    d = h.mask(t=t, sid=b.sid, V=b.V, gifts=gifts)
    return bool(d) and same(unmasked(d[0], r), s)


def same_tape(n, B):
    g = Game(n, ("seeds",))
    g.make()
    for _ in range(12):
        a = g.signing(B=B)
        a.sign(b"one")
        if B == 1 or len(seconds(a)) == 1:      # with two attempts, the first must pass
            b = g.signing(B=1) if B == 1 else a
            b.sign(b"two")
            return same(two(a, b, b"one", b"two"), g.truth())
    return False


def named_sets(n):
    g = Game(n, ("seeds",))
    c = g.keys()
    b = Run(g, g.task("make", c)).start(sets=[(1,), (2,), (3,)])
    g.held(b, b.drive())
    return made(g, b, held(g, 4, c))


def disclosed(n):
    g = Game(n, ("seeds",))
    k = g.make()
    b = g.runs[-1]
    shown = {U: x[0] for y in Run(g, g.task("sign", B=1, W=1, **k)).start().spoil().values() for U, x in y[3].items()}
    return made(g, b, {**held(g, 4, k["rec"]), **shown})


def shown_keys(n):
    """A disclosure shows the keys of a signing batch, which the play tries on the recorded key generation."""
    g = Game(n, ("seeds",))
    k = g.make()
    b = g.runs[-1]
    keys = {U: H("batch key", x, n.part("sid in key", b.sid), n.part("U in key", U)) for U, x in held(g, 4, k["rec"]).items()}
    keys[HID] = Run(g, g.task("sign", B=1, W=1, **k)).start().spoil()[1][2][HID]
    return same(sum(vals(need(b.t), "tape", x, n.part("sid in stream", b.sid), n.part("U in stream", U)) for U, x in keys.items())[7:7 + n1], g.truth())


def late_seeds(n):
    """Two disks are read after a move, one of them of a party that was never listed."""
    g = Game(n, ("seeds",), (5, 3, 1), ())
    k = g.make()
    b, new = g.runs[-1], g.move(k, (8, 9, 10, 11)).k
    found = {U: x[0] for h in (1, 5) for y in g.H[h].read()["left"] for (_, U), x in y.items()}
    return bool(found) and same(tape(g, b, found)[7:7 + n1], g.truth(new))


def other_seed(g, t, which, U, l, seed, told=None):
    """A handing of corrupt party 1 with a seed of its choice, beside its hash or the hash told."""
    n, r = g.n, t[which]
    rec, e = n.record(r), g.H[1].disk["at"][r["label"]]
    ct, K = n.link(e["link"], r["links"][l - 1][0])
    kappa = told or n.kappa(seed, rec, U)
    parcel = ct, xor(seed, n.cover(K, ct, rec, U, 1, l, kappa))
    return dict(U=U, kappa=kappa, sums={l: H(parcel)}, sig=g.H[1].sign(e, "handed", rec, U, kappa, {l: H(parcel)}), parcel=parcel)


def barred(g, k, lists):
    """Whether parties 2 to 4 pass the test of a signing batch on none of these lists."""
    return not any(len(Run(g, g.task("sign", B=1, W=1, **k), (2, 3, 4)).start(hashes=lambda l: x).last) == 3 for x in lists)


def hostage(n, how):
    """Newcomer 1 makes three seeds, hands none or unequal ones, and acknowledges. The play wins if the old name is erased and the honest newcomers run no batch."""
    g = Game(n, ("seeds",), bad=(1,))
    old, plain = g.make(g.keys((8, 9, 10, 11), form=())), g.hand
    g.hand = lambda t, which: plain(t, which, lambda i, U, l, x: x if i != 1 else None if how == "none" else other_seed(g, t, which, U, l, H("other", U, l), how == "told" and x["kappa"]))
    fits = lambda r, l: {U: x if how in ("none", "told") or maker(r, U) != 1 else n.kappa(H("other", U, l), n.record(r), U) for U, x in g.hashes(r).items()}
    k = g.move(old, (1, 2, 3, 4), hashes=None if how == "one" else fits, claim=H("one") if how == "claimed" else None).k
    return not g.shares(old) and barred(g, k, [fits(k["rec"], l) for l in (2, 3, 4)])


def lost_list(n):
    """After an import the coordinator and party 1 fall silent. A new coordinator has the handings of honest makers and what holders show."""
    g, h = Game(n, ("seeds",), bad=(1,)), Holder(n, "holder")
    done, r = whole(g, h, g.importing(h)), g.k["rec"]
    made_ = g.H[2].hand(t=g.task("sign", B=1, W=1, **g.k), which="rec")
    shown = [x for j in (2, 3, 4) for x in [g.H[j].show_list(r=r, name=g.k["name"])] if x]
    return bool(done) and barred(g, g.k, [{U: made_[U]["kappa"] if U in made_ else H("guess", U) for U in sets(r)}] + [x for x in shown if shown.count(x) > 1])


def later_seed(n):
    """After a key with four certificates, maker 1 hands other seeds."""
    g = Game(n, ("seeds",), bad=(1,))
    k = g.make()
    t, told = g.task("sign", B=1, W=1, **k), g.hashes(k["rec"])
    more = {l: other_seed(g, t, "rec", HID, l, H("other", l)) for l in (2, 3)}
    [g.H[l].handed(t=t, which="rec", **x) for l, x in more.items()]
    return barred(g, k, [told] + [{**told, HID: x["kappa"]} for x in more.values()])
