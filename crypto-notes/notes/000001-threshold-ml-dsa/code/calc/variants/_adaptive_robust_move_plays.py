"""Plays on Table A, for adaptive_robust_inputs.py."""
from _adaptive_robust_moves import *


def both(play, *a): return [lambda n, f=f: play(n, f, *a) for f in (1, 2)]
def three(play, *a): return [lambda n, f=f, four=four: play(n, f, four, *a) for f, four in ((1, False), (2, False), (1, True))]
def low(f): return range(1, f + 1)
def high(f): return range(f + 1, 2 * f + 1)


def honest(net, f, four):
    """Two moves beside false gifts, with erasure. On seeds each new committee signs. In the form among four parties, a place of the last committee checks a key tag."""
    K, ok = first(net, f, four), True
    for turn in range(2):
        new, desc = born(net, K, bad=high(f) if turn == 0 else low(f))
        bad = [j for j in K if K[j].corrupt]
        tr = move(K, new, desc, lie=lambda j, items: [m for m in items if m["by"] not in bad] + [forged(K[c], desc, j, [7] * len(items[0]["body"])) for c in bad])
        ok &= bool(tr) and true(net, new) and len(ask(K, "erase", trigger=tr)) == len(K)
        K = new
        approve(K, b"m")
        ok &= four or verify(net, desc["t"], b"m", sign(K, b"m"))
    if four:
        u = K[2].key_tags(prover=1, w=3)
        pad = [draw(net, K[1].d["pairs"][2], rec(K)["digest"], "tags", 2, 3, i) for i in range(D)]
        ok &= bool(K[3].check_piece(prover=1, piece=K[1].d["share"][3], tag=[a - b for a, b in zip(u, pad)]))
    return ok and not knows(net, *net.keys[desc["t"]])


def kept(net, f):
    """The last opening of a message moves, and the new committee gives the signature of the old one."""
    K = first(net, f)
    R = run_ahead(K, b"r")
    new, desc = born(net, K, bad=high(f), values=("key", b"r"))
    tr = move(K, new, desc, R=R, a=R["a"])
    ask(K, "erase", trigger=tr), approve(new, b"r")
    return bool(moved(new, b"r", f, good(new), 2 * f + 1)) and not knows(net, *net.keys[desc["t"]])


def seeds_kept(net, f):
    """f reads in one committee, and one more after the move."""
    K = first(net, f)
    new, desc = born(net, K)
    ask(K, "erase", trigger=move(K, new, desc))
    fall(net, new[f + 1].d)
    approve(new, b"m"), sign(new, b"m")
    return the_key(net, new)


def other_key(net, f, four):
    K = first(net, f, four)
    new, desc = born(net, K, t=key(net, "other")[1])
    move(K, new, desc)
    return false(net, new, 1)


def strangers(net, f, four):
    K = first(net, f, four)
    new, desc = born(net, K, bad=range(1, 3 * f + 2))
    [gifts(K, desc, j) for j in new]
    return the_key(net, K)


def asks(net, f, four, field):
    """Requests with a field of the coordinator's choice."""
    K = first(net, f, four)
    new, desc = born(net, K, bad=low(f))
    ask(K, "to_give", desc=desc)
    sk, ek = net.pair("kem")
    net.tell(sk)
    [gifts(K, desc, j, **{field: dict(ek=ek, point=0, degree=0, also=True)[field]}) for j in (new if field == "ek" else low(f))]
    return the_key(net, K)


def two_targets(net, f, four):
    """A move is given up, and the next one has its cheaters at other places."""
    K = first(net, f, four, bad=())
    for bad in (low(f), high(f)):
        new, desc = born(net, K, bad=bad)
        move(K, new, desc)
    return the_key(net, K)


def one_move(net, f, four, some=False):
    K = first(net, f, four)
    new, desc = born(net, K, bad=high(f) if four else low(f))      # the first of four lines lacks the value that holds the key
    move(K, new, desc)
    return knows(net, *net.keys[desc["t"]]) if some else the_key(net, K)


def with_round(net, f, bad):
    """The key and a last opening move, and the round is released."""
    K = first(net, f, bad=())
    R = run_ahead(K, b"r")
    new, desc = born(net, K, bad=low(f) if bad else (), values=("key", b"r"))
    move(K, new, desc, R=R, a=R["a"])
    approve(new, b"r"), ask(new, "open_moved", mu=b"r")
    return the_key(net, K)


def runs(K, want):
    """A message whose first attempts have the wanted ends."""
    for n in range(99):
        mu = b"r%d" % n
        if [passes([secret(K[1].net, rec(K), 1, mu, a, "y", i) + number("c", K[1].psi(mu, a)[0], mu) * K[1].net.keys[rec(K)["t"]][i] for i in range(D)]) for a in range(len(want))] == want:
            return run_ahead(K, mu, upto=len(want))


def other_attempt(net, f, want, a):
    """The mask of a rejected or a later attempt moves and opens. In the second case the old places, which have not erased, sign with the first attempt."""
    K = first(net, f)
    R = runs(K, want)
    new, desc = born(net, K, bad=low(f), values=("key", R["mu"]))
    move(K, new, desc, R=R, a=a)
    approve(new, R["mu"]), approve(K, R["mu"])
    one = finish(R, a, ask(new, "open_moved", good(new), mu=R["mu"]), f)
    if not R["runs"][a]["ok"]:
        return verify(net, desc["t"], R["mu"], one)
    two = finish(R, 0, ask(K, "last", good(K), lambda j: dict(cookies=R["cookies"][j]), mu=R["mu"], a=0), f)
    return verify(net, desc["t"], R["mu"], one) and verify(net, desc["t"], R["mu"], two) and one != two


def versions(net, f):
    """The last opening of one message moves under two versions, so under one pad, and the first value opens."""
    K = first(net, f, bad=())
    R = run_ahead(K, b"r")
    new, desc = born(net, K, values=("key", b"r"))
    move(K, new, desc, R=R, a=R["a"])
    for p in K.values():
        p.version = 2
    S = ahead(K, b"r")
    [gifts(K, desc, j, b"r", R=S, a=S["a"]) for j in new]
    approve(new, b"r"), ask(new, "open_moved", mu=b"r")
    return all_known(net, [secret(net, rec(K), 2, b"r", S["a"], "m", i) for i in range(D)])


def unlisted(net, f):
    K = first(net, f)
    R = run_ahead(K, b"r")
    new, desc = born(net, K, bad=low(f))
    move(K, new, desc)
    [new[j].take(value=b"r", items=gifts(K, desc, j, b"r", R=R, a=R["a"])) for j in new]
    return knows(net, *[secret(net, rec(K), 1, b"r", R["a"], "m", i) for i in range(D)])


def new_side(net, f, what):
    K = first(net, f)
    R = run_ahead(K, b"r")
    new, desc = born(net, K, bad=low(f), values=("key", b"r"))
    move(K, new, desc, R=R, a=R["a"])
    if what == "old":
        return verify(net, desc["t"], b"r", finish(R, R["a"], ask(K, "last", good(K), lambda j: dict(cookies=R["cookies"][j]), mu=b"r", a=R["a"]), f))
    what == "early" or approve(new, b"r")
    one = finish(R, R["a"], ask(new, "open_moved", good(new), mu=b"r"), f)
    two = what == "second" and sign(new, b"r")
    return verify(net, desc["t"], b"r", one) and (what == "early" or verify(net, desc["t"], b"r", two) and one != two)


def lost(net, f, how):
    """The old places erase, and the new ones cannot give the signature on a listed message."""
    K = first(net, f)
    R = run_ahead(K, b"r")
    new, desc = born(net, K, values=("key", b"r"))

    def lie(j, items):      # the cheaters sign another public part, and their items come first
        if not items[0]["a"] is None:
            for m in items[:f]:
                m["pub"] = [H(0), m["pub"][1]]
                m["sig"] = net.sign(K[m["by"]].sk, *gift(K[1], m["source"], H(desc), j, b"r", m["a"], m["pub"], m["ct"], m["body"]))
        return items
    tr = move(K, new, desc, R=R, a=R["a"], only=["key"] if how == "key" else None, lie=lie if how == "false" else None)
    approve(new, b"r")
    return bool(tr) and len(ask(K, "erase", trigger=tr)) == len(K) and not moved(new, b"r", f)


def newer(net, f):
    """The description names another version, under which attempt 0 fails."""
    K = first(net, f)
    end = lambda v, mu: [setattr(p, "version", v) for p in K.values()] and run_ahead(K, mu, upto=9)["runs"][0]["ok"]
    mu = next(m for m in (b"r%d" % n for n in range(99)) if not end(2, m) and end(1, m))
    R = run_ahead(K, mu)
    new, desc = born(net, K, bad=low(f), values=("key", mu), version=2)
    move(K, new, desc, R=R, a=0), end(2, mu), approve(new, mu)
    return verify(net, desc["t"], mu, finish(ahead(K, mu), 0, ask(new, "open_moved", good(new), mu=mu), f))


def wide(net, f, other=False):
    """Among 3f + 2 new places, two names stand at f + 1 honest places each."""
    K = first(net, f, bad=())
    new, desc = born(net, K, N=3 * f + 2, bad=low(f))
    d2 = dict(desc, version=2) if other else desc
    twin, parts = again(net, K, new[1].keys, d2, low(f), Mover), []
    for G, d, who in ((new, desc, [*low(f), *range(f + 1, 2 * f + 2)]), (twin, d2, [*low(f), *range(2 * f + 2, 3 * f + 3)])):
        ask(K, "to_give", desc=d), ask(G, "to_take", desc=d, source=rec(K))
        [G[j].take(value="key", items=gifts(K, d, j)) for j in who]
        ask(G, "store", who, commits=list(ask(G, "commit").values())), approve(G, b"m")
        parts.append({j: G[j] for j in who})
    if not all("share" in p.d for G in parts for p in G.values()):
        return False
    a, b = (sign(G, b"m") for G in parts)
    return verify(net, desc["t"], b"m", a) and verify(net, desc["t"], b"m", b) and a != b


def no_bytes(net, f, some=False):
    """A listed dealer of part A sends no item to the honest places, or to f of them, and then falls silent."""
    K = first(net, f)
    new, desc = born(net, K, bad=low(f))
    for j in good(new)[:f if some else None]:
        new[j].d["holds"] = False
    tr = move(K, new, desc)
    approve(new, b"m")
    return bool(tr) and len(ask(K, "erase", trigger=tr)) == len(K) and not verify(net, desc["t"], b"m", sign(new, b"m", good(new)))


def two_lists(net, f):
    """Two lists of part A under one description."""
    K = first(net, f, bad=())
    new, desc = born(net, K)
    twin = again(net, K, new[1].keys, desc, (), Mover)
    if not (move(K, new, desc) and move(K, twin, desc)):
        return False
    approve(new, b"m"), approve(twin, b"m")
    a, b = sign(new, b"m"), sign(twin, b"m")
    return verify(net, desc["t"], b"m", a) and verify(net, desc["t"], b"m", b) and a != b


def marks(net, f, split):
    """Three lists of part A under one description. With split, f, f and 1 honest places are asked first on one list each. Then all places, the cheaters too, are served on each list. True if no trigger forms."""
    K = first(net, f)
    new, desc = born(net, K, bad=low(f))
    lists, g = [new] + [again(net, K, new[1].keys, desc, low(f), Mover) for _ in range(2)], good(new)
    for G, who in zip(lists, (g[:f], g[f:2 * f], g[2 * f:]) if split else ()):
        ask(G, "to_take", desc=desc, source=rec(K)), ask(G, "commit", who)
    return not any([move(K, G, desc) for G in lists])


def odd(net, f, how):
    """An approved description with a line at the point 0, or with a listed message at four parties."""
    K = first(net, f, how == "four", bad=())
    new, desc = born(net, K, bad=[1] * (how == "zero"), values=("key", b"r") if how == "four" else ("key",))
    if how == "zero":
        desc["ek"][0] = desc["ek"].pop(1)
        ask(K, "to_give", desc=desc), gifts(K, desc, 0)
    else:      # the pieces of the key move under the name of the message, and each new place gives out the three values that it holds
        ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
        move(K, new, desc), approve(new, b"r"), ask(new, "open_moved", mu=b"r")
    return the_key(net, K)


def last_line(net, x):
    """The line of the cheater has the point x, which is none of the numbers 0 to 3."""
    K = first(net, 1, True, bad=())
    new, desc = born(net, K, bad=[4])
    desc["ek"][x], desc["vk"][x] = desc["ek"].pop(4), desc["vk"].pop(4)
    ask(K, "to_give", desc=desc), gifts(K, desc, x)
    return the_key(net, K)


def late_mark(net, f):
    """A new place stores on the commits of others, and writes its mark later."""
    K, j = first(net, f), 3 * f + 1
    new, desc = born(net, K)
    ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
    new[j].take(value="key", items=gifts(K, desc, j)), new[j].store(commits=list(ask(new, "commit", range(1, j)).values()))
    one, _, two = new[j].show_mark(), new[j].commit(), new[j].show_mark()
    return "sig" in one and bool(Judge(net, new[j].rec).two_bodies(accused=j, one=one, two=two))


def unapproved(net, f, four):
    """Strangers acknowledge a name, and the old places are asked to sign as dealers."""
    K = first(net, f, four)
    new, desc = born(net, K, bad=range(1, 3 * f + 2))
    acks = [dict(by=j, name=H(1), sig=net.sign(new[j].sk, "stored", H(desc), H(1))) for j in new]
    return len(ask(K, "erase", trigger=dict(desc=desc, name=H(1), acks=acks, dealers=list(ask(K, "dealt", desc=desc).values())))) == len(K)


def mauled(net, f, four):
    """The network shifts the masked points of all items."""
    K = first(net, f, four, bad=())
    new, desc = born(net, K)
    return bool(move(K, new, desc, lie=lambda j, items: [dict(m, body=[x + 5 for x in m["body"]]) for m in items])) and not true(net, new)


def upgrade(net, f, four):
    """The old places change their version between two gifts."""
    K = first(net, f, four, bad=())
    new, desc = born(net, K)
    ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
    for j in new:
        for p in K.values():
            p.version = 1 + (j > f + 1)
        new[j].take(value="key", items=gifts(K, desc, j))
    return bool(close(K, new, desc)) and not true(net, new)


def false_share(net, f, four, how):
    """The coordinator picks the gifts that the last newcomer gets."""
    K, j = first(net, f, four), 3 * f + 1
    new, desc = born(net, K, bad=low(f))
    ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
    [new[i].take(value="key", items=gifts(K, desc, i)) for i in new if i != j]
    real, n, src = {m["by"]: m for m in gifts(K, desc, j)}, 9 * D if four else D, None
    ss = lambda c: net.kem[desc["ek"][j], real[c]["ct"]]      # a cheater knows the secret of its own gift
    mine = {c: [x - draw(net, ss(c), "pad", H(desc), c, j, "key" if "value in the pad" not in net.drop else 0, k) for k, x in enumerate(real[c]["body"])] for c in low(f)}
    shift = lambda c: [int(x) + (c - f - 1 if not four else 1) for x in mine[c]]      # off by a polynomial that vanishes at f + 1
    lies = [forged(K[c], desc, j, shift(c)) for c in low(f)]
    if how == "names":
        items = [forged(K[1], desc, j, [5] * n, by=i) for i in K]
    elif how == "record":
        Z = outsiders(net, f, four)
        src, items = dict(rec(Z), digest=rec(K)["digest"]), [forged(Z[i], desc, j, [5] * n, source=rec(K)["digest"]) for i in Z]
    elif four:
        items = lies * (2 if how == "twice" else 1) + [real[i] for i in (2, 3, 4)]
    elif how == "points":      # each point moves by one, so that a cheater stands at 0
        items = [real[i] for i in K if i != 1]
    else:
        items = dict(few=lies + [real[f + 1]], twice=lies * (f + 1) + [real[f + 1]], misfit=lies + [real[i] for i in range(f + 1, 2 * f + 2)])[how]
    new[j].take(value="key", items=items, **dict(source=src) if src else dict(points={i: i - 1 for i in K}) if how == "points" else {})
    close(K, new, desc)
    return false(net, new, j)


def two_sources(net, f, four):
    """K0 has moved to K1 and is not yet erased. Both give to one description."""
    K0 = first(net, f, four)
    K1, d1 = born(net, K0, bad=low(f))
    move(K0, K1, d1)
    new, desc = born(net, K1, bad=low(f))
    for K in (K0, K1):
        ask(K, "to_give", desc=desc), ask(new, "to_take", desc=desc, source=rec(K))
    half = lambda j: K0 if j in ((2,) if four else range(f + 1, 2 * f + 1)) else K1
    [new[j].take(value="key", items=gifts(half(j), desc, j)) or new[j].take(value="key", items=gifts(K1, desc, j)) for j in new]
    tr = close(K1, new, desc)
    if not four:
        approve(new, b"m")
        return bool(tr) and not sign(new, b"m", good(new))
    dg, w = rec(new)["digest"], 3
    u = {g: [int(x - draw(net, new[1].d["pairs"][g], dg, "tags", g, w, i)) for i, x in enumerate(new[g].key_tags(prover=1, w=w))] for g in (2, 4)}
    twin = Mover(net, dict(new[1].d), True)      # the cheater takes the gifts of both sources
    twin.desc, twin.source = desc, {rec(K0)["digest"]: rec(K0)}
    if not (items := gifts(K0, desc, 1)) or not twin.take(value="key", items=items) or u[2] == u[4]:
        return False
    a, b = twin.got["key"][0][w], new[1].d["share"][w]
    chi = [(u[2][i] - u[4][i]) * inv(a[i] - b[i]) % P for i in range(D)]
    lie = [(int(x) + 9) % P for x in b]
    return bool(new[w].check_piece(prover=1, piece=lie, tag=[(u[4][i] + 9 * chi[i]) % P for i in range(D)]))


four = lambda play, *a: [lambda n: play(n, 1, True, *a)] * 2
seeded = lambda play, *a: [lambda n, f=f: play(n, f, False, *a) for f in (1, 2)]
ROWS = [
    ("new seeds", "seeds are new in each committee: the key", both(seeds_kept)),
    ("key at an old party", "the description names the stored key: shares under a false key", three(other_key)),
    ("source at an old party, source at a newcomer", "the source, at both ends: two sharings under one name, or a forged key tag", three(two_sources)),
    ("commits of one list, holds its bytes", "commits, with the own bytes: old places erase, and the new ones cannot sign", both(no_bytes)),
    ("holds its bytes", "the own bytes: the same, while nothing is forwarded", both(no_bytes, True)),
    ("commits of one list", "commits of one list: two signatures, among five and eight", both(wide)),
    ("mark of step 8", "the mark of step 8: the same", both(wide)),
    ("one description", "one description for a place: the same", both(wide, True)),
    ("mark of step 8, one name", "the mark, with one name for a place: two signatures", both(two_lists)),
    ("version of the attempt", "the share of a last opening takes the version of its attempt: a rejected response", both(newer)),
    ("nonzero points", "points are nonzero: the key", both(odd, "zero")),
    ("values of the form", "four parties move the key alone: the key", [lambda n: odd(n, 1, "four")] * 2),
    ("approval of a dealer", "a dealer signs on an approval: old places erase for strangers", three(unapproved)),
    ("version of the description", "labels read the version of the description: shares off one sharing, under one name", three(upgrade)),
    ("masked points signed", "the signature covers the masked points: a false share", three(mauled)),
    ("points of the source", "the points of the source come from the caller: a false share", seeded(false_share, "points")),
    ("second approval at an old place", "the last step needs a second approval at an old place: a signature before it", both(new_side, "old")),
    ("values before the echo", "all values are stored before the echo: a listed message is lost", both(lost, "key")),
    ("public part moves", "the public part moves: the same", both(lost, "none")),
    ("one attempt and public part", "gifts agree on it: the same", both(lost, "false")),
    ("approved description", "an approved description: the key", three(strangers)),
    ("key of the newcomer", "the key of a newcomer comes from its line: the key", three(asks, "ek")),
    ("point of the newcomer", "so does its point: the key", seeded(asks, "point")),
    ("count of masks", "the count of masks is formed: the key", seeded(asks, "degree")),
    ("version of the source", "the version of the source: the mask of a second signature", both(versions)),
    ("attempt passed", "the attempt has passed: a rejected response", both(other_attempt, [False, True], 0)),
    ("earlier attempts failed", "earlier attempts have failed: a second signature", both(other_attempt, [True, True], 1)),
    ("description in the masks", "masks read the description: the key", three(two_targets)),
    ("value in the masks", "masks read the value: the key", both(with_round, True)),
    ("number in the masks", "masks read their number: the key", [lambda n: one_move(n, 2, False), lambda n: one_move(n, 1, True)]),
    ("a draw for each coefficient", "one draw for each coefficient: a sum on the key", three(one_move, True)),
    ("value in the pad", "coins and pad read the value: the key, with no corrupt party", both(with_round, False)),
    ("gift signed", "gifts are signed: a false share", three(false_share, "names")),
    ("record of the source", "the record of the source comes from the caller: a false share", three(false_share, "record")),
    ("count of gifts", "2f + 1 gifts: a false share", seeded(false_share, "few")),
    ("gifts of distinct lines", "of distinct lines: a false share", seeded(false_share, "twice")),
    ("gifts fit", "on one polynomial: a false share", seeded(false_share, "misfit")),
    ("approval at a new place", "a moved value opens on an approval: a signature before it", both(new_side, "early")),
    ("no attempt on a listed message", "no attempt on a listed message: a second signature", both(new_side, "second")),
    ("no own number", "no value under the own number: the key", four(asks, "also")),
    ("place of a line", "the number of a newcomer is the place of its line: the key", [lambda n: last_line(n, 4), lambda n: last_line(n, 5)]),
    ("messages of a move", "messages of a move are not signed: an honest party is named", both(late_mark)),
    ("two equal copies", "two equal copies: a false piece", four(false_share, "one")),
    ("copies of distinct lines", "from distinct lines: a false piece", four(false_share, "twice")),
]
IDLE = [("source at an old party", "the source at an old party alone", three(two_sources)), ("source at a newcomer", "the source at a newcomer alone", three(two_sources)),
        ("listed value", "a listed value", both(unlisted)), ("one name", "one name alone", both(two_lists) + both(wide))]
HONEST = three(honest) + both(kept)
LIMITS = [("a coordinator splits the marks over three lists, and no trigger forms, also where the cheaters answer", both(marks, True), both(marks, False))]      # a move that works under all rules, and the same run without it
