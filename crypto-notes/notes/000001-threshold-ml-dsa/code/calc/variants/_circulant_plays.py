"""The coordinator and its plays for Tables A and B of proofs/cores-circulant.md."""
from functools import partial

from _circulant_cores import BELOW, BENT, CELL, HEAVY, LIGHT, LONE, MINUS, SWAPPED, TURNED, TWO, WEAK, R, Gates, Preparer, lay, profile
from _circulant_parts import Q, whole, word
from _inputs_kit import Lin


class Group:
    """Holders under one profile, and a coordinator that sees all messages. It reads the public program of a batch from the box."""

    def __init__(g, n, P, corrupt=(4, 5)):
        store = n.set_up(P["N"], P["f"], sum(map(len, P["blocks"])))
        for x in n.s2:
            n.num[next(iter(x.c))] = int(n.rng.integers(-P["eta"], P["eta"] + 1)) % Q
        n.words, n.numbers, n.box, n.honest = {}, {}, Gates(n), [j for j in store if j not in corrupt]
        g.n, g.P, g.p = n, P, {j: Preparer(n, j, store[j], j in corrupt) for j in store}
        g.kid = [x.take(P=P) for x in g.p.values()]
        g.seeds = {U: k for j in corrupt for U, k in store[j]["seeds"].items()}

    def all(g, name, among=None, **m):
        out = {j: g.n.show(getattr(x, name)(**m)) for j, x in g.p.items() if among is None or j in among}
        return out if None not in out.values() else None

    def name(g, names, spare=(), turn=0, turns=None, nonce=False, **more):
        if None in g.kid:
            return None
        salts = [x.hello() for x in g.p.values()]
        g.rids = {j: x.request(kid=g.kid[0], salts=salts, turn=(turns or {}).get(j, turn), names=names, spare=list(spare), nonce=nonce, **more) for j, x in g.p.items()}
        return g.rids[1] if len(set(g.rids.values())) == 1 else None

    def batch(g, names=None, shift=None, fill=None, **more):
        """One batch. Gives its name if all pass. names=None asks for new items on all blocks."""
        rid = g.rid = g.name([None] * len(g.P["blocks"]) if names is None else names, **more)
        if not rid or not (first := g.all("lists", rid=rid)):
            return None
        G = g.G = g.n.box.joined[rid][1]
        given = {at: v for m in first.values() for at, v in m["lists"].items()}
        lists = [[given.get((a, col), 0) for col in range(len(x["mask"]))] for a, x in enumerate(G["groups"])]
        sums = {at: (g.n.val(sum((m["terms"].get(at, Lin()) for m in first.values()), Lin())) + (shift or {}).get(at, 0)) % Q for at in G["senders"] if not G["seeds"]}
        if (terms := g.all("terms", rid=rid, lists=lists, sums=sums)) is None:
            return None
        g.J = {p: (sum(g.n.val(terms[j][w, i]) // CELL for j in G["S"]) + (1 << R - 5) + 1) % (1 << R) for w, lanes in enumerate(G["wires"]) for i, (p, _, _) in enumerate(lanes) if p is not None}
        return rid if g.all("close", rid=rid, J=g.J, **({} if fill is None else dict(fill=fill))) and g.all("verdict", rid=rid) else None

    def sign(g, rid, move=None, fill=None):
        """The steps after the message. move adds one to the top at this place. Gives True if all signers release."""
        S, n, wires = g.P["S"], g.n, g.G["wires"]
        asked = g.all("top", S, rid=rid, message=b"m")
        if not asked or not n.box.called("top", rid, [j for j in S if j in n.honest]):
            return False
        got = {(w, i): n.box.out[rid]["W"][w][i] for w, i in asked[S[0]]}
        g.filled = [v for (w, i), v in got.items() if wires[w][i][0] is None]
        W = {wires[w][i][0]: (v + (wires[w][i][0] == move)) % 16 for (w, i), v in got.items() if wires[w][i][0] is not None}
        low = g.all("low", S, rid=rid, W=W, **({} if fill is None else dict(fill=fill)))
        if not low:
            return False
        psi = {p: (n.val(sum((low[j][w, i] for j in S), Lin())) + 16 * CELL * g.J[p]) % Q for w, lanes in enumerate(wires) for i, (p, _, _) in enumerate(lanes) if p is not None}
        return bool(g.all("check", S, rid=rid, psi=psi) and g.all("release", S, rid=rid, shift=0))

    def fill(g, rid):
        """The residue of the first lane of fill, or its drawn part under an exact sum."""
        at = next(low for w in g.G["wires"] for p, _, low in w if p is None)
        if g.P["notes"]:
            return sum((g.n.numbers[rid, at[2], col] * int(e) for col, e in enumerate(whole(g.G["codes"][g.G["groups"][at[2]]["code"]])[at[3]]) if e), Lin())
        return sum((g.n.one(k, "sum", rid, *at[2:]) for k in g.n.seeds.values()), Lin())


six, seven, two = [list(range(6))], [list(range(7))], [[0, 1, 2], [3, 4]]
dealt = partial(profile, supply="dealt")


def key(n, P, corrupt=(4, 5), **more):
    """Opens one attempt under each turn. True if the view fixes a sum on the key."""
    g = Group(n, P, corrupt)
    for turn in range(P["N"]):
        if rid := g.batch(turn=turn, **more):
            g.sign(rid)
    return n.fixes() > 0


def until(n, P, what, count, first=None, then=lambda g, a: {}, **more):
    """Up to count attempts. first names spare blocks, which a second batch carries. True if a release shows what."""
    g = Group(n, P)
    for _ in range(count):
        a = g.batch([], spare=first) if first else None
        if first and not a:
            break
        rid = g.batch(**then(g, a)) if not first else g.batch([(a, first.index(i)) if i in first else None for i in range(len(P["blocks"]))], **then(g, a))
        if not rid:
            break
        g.sign(rid, **more)
        if what in n.seen:
            return True
    return False


def signs(n, P, corrupt=(), first=None):
    """An honest coordinator gets three releases under changing turns, with no false lift and no refused tag."""
    g, done = Group(n, P, corrupt), 0
    for turn in range(60):
        a = first and g.batch([], spare=first, turn=turn % P["N"])
        rid = g.batch(first and [(a, first.index(i)) if i in first else None for i in range(len(P["blocks"]))], turn=(turn + 1) % P["N"])
        done += g.sign(rid)
        if done == 3:
            return n.seen == {"released"} and n.fixes() == 0 and not any(r[2] == "tag" for r in n.refused)


def again(n):
    """An attempt that is not opened gives its block to a new batch, and a restart drops it."""
    g = Group(n, dealt(blocks=seven), ())
    a = g.batch()
    b = g.batch([(a, 0)])
    g.p[1].restart()
    return bool(a and b) and not g.batch([(a, 0)])


def words(n, P, turns=None):
    """Each holder is asked for its lists under the name that it has formed. True if two honest lists lie under one hidden mask, so that the sum of two words shows."""
    g = Group(n, P)
    g.name([None], turns=turns)
    got = [(g.rids[j], j, at, v) for j in n.honest if (m := g.p[j].lists(rid=g.rids[j])) for at, v in m["lists"].items()]
    bare = [(v ^ word(g.seeds, j, 27, n.box.joined[rid][j]["groups"][at[0]]["mask"][at[1]]), n.words[(rid, j) + at]) for rid, j, at, v in got]
    return any(x[0] ^ y[0] == x[1] ^ y[1] for i, x in enumerate(bare) for y in bare[:i])


def spoil(n, P, of=False):
    """All blocks are made as spares. A batch with a new nonce names the first and is spoiled. True if digits show of a group with a line in the second block, which stays free, or with of=True of such a line itself."""
    g = Group(n, P)
    a = g.batch([], spare=range(len(P["blocks"])))
    rid = a and g.name([(a, 0)] + [None] * (len(P["blocks"]) - 1), nonce=True)
    shown = n.shown = n.box.spoil(rid, n.honest) if rid else {}
    live = [at for j in n.honest for w in g.p[j].items[a, 1]["lanes"] for p, at in w if p is not None and g.p[j].items[a, 1]["state"] == "free"] if shown else []
    return any((at[0], at[2], at[3]) in shown if of else (at[0], at[2]) in {x[:2] for x in shown} for at in live)


def apart(n, P):
    """The same spoil under a profile that keeps all rules. True if digits show, and none of a group with a line in the second block."""
    return not spoil(n, P) and len(n.shown) > 0


def cancel(n, supply, gap=Q // 80 * 16):
    """Two gaps that cancel under one weight. A multiple of 16 moves no top by a known arc, so only a residue that it carries over the cut counts."""
    g = Group(n, profile(supply=supply, blocks=[[0, 1, 2, 3, 4, 5][:5 + (supply == "dealt")]]))
    g.p[4].lie = {(0, 3): gap, (0, 8): -gap} if supply == "seeds" else {}
    for _ in range(40):
        rid = g.batch(shift={(0, 0): gap, (0, 1): -gap})
        if not rid or g.sign(rid) and "false lift" in n.seen:
            return bool(rid)


def carried(n, col):
    """A carried block reads the number of a corrupt dealer."""
    g = Group(n, profile())
    a = g.batch([], spare=[0])
    rid = g.batch([(a, 0)], lows={0: (a, "number", 0, col)})
    return bool(rid) and (g.sign(rid), n.fixes() > 0)[1]


def borrowed(n):
    """A carried block reads a line of another item, which stays unspent and opens in a later attempt. No wire is named twice."""
    g = Group(n, profile())
    a, b = g.batch([], spare=[0]), g.batch([], spare=[0])
    for name, lows in (((a, 0), {0: (b, "line", 0, 0)}), ((b, 0), {})):
        if not (rid := g.batch([name], lows=lows)):
            return False
        g.sign(rid)
    return n.fixes() > 0


def at_fill(n, low=False, notes=False):
    """True if the view fixes the residue of fill. The toy counts the dither in a term as known, so a term shows the residue up to its dither."""
    g = Group(n, dealt(blocks=seven, notes=notes))
    rid = g.batch()
    return bool(rid) and (low and g.sign(rid), n.spans(g.fill(rid)))[1]


def stalls(n):
    """No party lies. True if a signer refuses a tag in one of 30 attempts."""
    g = Group(n, dealt(blocks=seven), ())
    for _ in range(30):
        g.sign(g.batch())
    return any(r[2] == "tag" for r in n.refused)


def top_of_fill(n):
    g = Group(n, dealt(blocks=[list(range(5))]))
    return any((g.sign(g.batch()), any(g.filled))[1] for _ in range(30))


def senders(n, named=(1, 6)):
    """The request names the senders of exact sums among seven holders. The weights of 1 and 6, who are fewer than f + 1, cancel the hidden part of the mask. True if a number of an honest dealer shows."""
    g = Group(n, dealt(N=7, blocks=six), (2, 3))
    n.passed = g.batch(senders=list(named))
    return any(n.spans(v) for (r, a, col), v in n.numbers.items() if g.G["groups"][a]["dealers"][col % 5] in n.honest)


def clean(n, P, count):
    """True if some of count attempts are released, and each on true lifts."""
    return not until(n, P, "false lift", count) and n.seen == {"released"}


named = lambda rule: lambda n: key(n, profile(blocks=six, codes=[LIGHT, LIGHT]), layout=lay(profile(blocks=six, rule=rule, codes=[LIGHT, LIGHT]), [1, 2, 3, 4, 5], [0], 0))
swap = lambda g, a: dict(tops={0: (a, "line", 1, 0), 1: (a, "line", 0, 0)})
wide = partial(profile, wide=True, blocks=two)
fourteen = [list(range(14))]

HONEST = [partial(signs, P=P, **more) for P, more in [
    (profile(blocks=six), {}), (profile(blocks=six, codes=[MINUS, HEAVY]), dict(corrupt=(4, 5))), (profile(N=7, codes=[TWO], blocks=fourteen), {}), (profile(N=7, blocks=six), dict(corrupt=(4, 5))),
    (profile(blocks=two, nonce=True), dict(first=[0])), (dealt(blocks=seven), {}), (dealt(blocks=seven, notes=True), dict(corrupt=(4, 5), first=[0])), (dealt(blocks=[[0, 1, 2, 3], [4, 5, 6, 7]]), dict(corrupt=(4, 5), first=[1])),
    (wide(codes=[LIGHT, HEAVY]), dict(first=[0])), (wide(supply="dealt", blocks=[[0, 1, 2, 3], [4, 5]]), dict(corrupt=(4, 5), first=[0, 1]))]] + [again]

TABLE = [
    ("more than f", "a code on one dealer has no set to test: the key", [partial(key, P=profile(codes=[LONE]), corrupt=(1, 2))]),
    ("rank", "a code that does not bear f: the key", [partial(key, P=profile(codes=[WEAK]))]),
    ("size, distinct", "seven positions among five preparers: the key", [partial(key, P=profile(codes=[TWO], blocks=fourteen), corrupt=(1, 2))]),
    ("nc on adders", "n_c on the steps: a false lift is released", [partial(until, P=profile(codes=[MINUS]), what="false lift", count=400)]),
    ("range by place", "one range for all places: a false lift is released", [partial(until, P=profile(codes=[LIGHT, HEAVY], blocks=[list(range(9))]), what="false lift", count=200)]),
    ("tag length", "a key for tags that leaves out a wire: a false top is released", [partial(until, P=dealt(blocks=[[0, 1, 2, 3], [4, 5, 6, 7]]), what="steered", count=30, move=7)]),
    ("turn in name", "two turns under one name: two words under one mask", [partial(words, P=profile(), turns={2: 1})]),
    ("one line", "a place with no line: the key", [partial(key, P=profile(blocks=six, codes=[LIGHT, LIGHT], rule="short"))]),
    ("one place", "a line at two places: the key", [partial(key, P=profile(blocks=six, rule="twice"))]),
    ("distinct", "two positions at one preparer: the key", [partial(key, P=profile(rule="same"))]),
    ("layout formed, one place", "the request names a line for two places: the key", [named("twice")]),
    ("one item", "a group over two items: a spoil shows digits beside a live block", [partial(spoil, P=profile(nonce=True, rule="cross", blocks=two))]),
    ("lanes in one item", "lanes over two items: a spoil shows digits of a live block", [partial(spoil, P=dealt(nonce=True, rule="lanes", blocks=[[0, 1, 2], [3, 4, 5], [6, 7, 8]]), of=True)]),
    ("all sets", "numbers over a family of sets: the key", [partial(key, P=profile())]),
    ("positions", "one position for the numbers of a dealer: the key", [partial(key, P=profile()), partial(key, P=dealt(blocks=[list(range(15))]))]),
    ("own mu", "one owned residue for the notes of a dealer: the key", [partial(key, P=dealt(blocks=[list(range(15))], notes=True))]),
    ("masks", "one mask for the numbers of a dealer: two words under one mask", [partial(words, P=profile())]),
    ("senders", "two senders of an exact sum from the request: numbers of an honest dealer show", [senders]),
    ("tie weights", "one weight for two ties: a false lift is released", [partial(cancel, supply="seeds"), partial(cancel, supply="dealt")]),
    ("no sum at fill, no term at fill", "a sum and a term at fill: its residue shows, up to the dither", [at_fill]),
    ("no term at fill", "a term at fill, with inputs of residues: the same", [partial(at_fill, notes=True)]),
    ("zero at fill", "digits kept at fill: an honest run fails its tag", [stalls]),
    ("zero at fill, no top at fill", "the top of fill opens, under its dither", [top_of_fill]),
    ("no sum at fill, erase, no low part at fill", "a sum and a low part at fill: its residue shows", [partial(at_fill, low=True)]),
    ("erase, no low part at fill", "a low part at fill, with inputs of residues: the same", [partial(at_fill, low=True, notes=True)]),
    ("addresses", "a carried place reads a line of another item, which opens later: the key", [borrowed]),
    ("erase, addresses", "a carried place reads the number of a cheater: the key", [partial(carried, col=3)]),
    ("kept ranges", "ranges from the request, zero or so far below zero that they cancel the margin: a false lift is released",
     [partial(until, P=profile(), what="false lift", count=100, first=[0], then=lambda g, a: dict(ranges=(0, 0))),
      partial(until, P=profile(eta=30000, margin=48 * 30000), what="false lift", count=100, first=[0], then=lambda g, a: dict(ranges=(-48 * 30000, -48 * 30000)))]),
    ("kept lanes", "lanes from the request: a false lift is released", [partial(until, P=dealt(blocks=six), what="false lift", count=30, first=[0], then=swap)]),
    ("blocks alone", "groups over blocks beside a nonce: a spoil shows digits beside a live block", [partial(spoil, P=wide(nonce=True))]),
    ("whole margin", "no margin, on a key with wide entries, with groups over blocks or without: a false lift is released", [partial(until, P=P(eta=30000, margin=0), what="false lift", count=200) for P in (wide, profile)]),
    ("first batch", "ranges from the list of a later batch: a false lift is released", [partial(until, P=wide(codes=[LIGHT, HEAVY]), what="false lift", count=200, first=[0])]),
]
IDLE = [
    ("form", "the form", [partial(key, P=profile(codes=[BENT])), partial(key, P=profile(codes=[TURNED], blocks=[list(range(10))])), partial(key, P=profile(codes=[SWAPPED])), partial(until, P=profile(codes=[SWAPPED]), what="false lift", count=200)]),
    ("size", "M' <= M", [partial(key, P=profile(codes=[TWO], blocks=fourteen), corrupt=(1, 2))]),
    ("negative range", "the refusal of a negative range", [partial(until, P=profile(codes=[BELOW], eta=5000, margin=240000), what="false lift", count=300)]),
    ("layout formed", "the formed layout", [named("twice"), named("short"), named("same")]),
    ("senders", "the formed senders, if f + 1 are named", [partial(senders, named=x) for x in ((1, 4, 6), (1, 2, 3), (1, 2, 6))]),
    ("one wire with fill", "the count of lines with fill", [partial(until, P=dealt(blocks=[list(range(5))], rule="loose"), what="steered", count=30, move=x) for x in (2, 4)]),
    ("no sum at fill", "the rule on exact sums at fill", [at_fill, partial(at_fill, low=True)]),
    ("no term at fill", "the rule on terms at fill, with exact sums", [at_fill]),
    ("J at fill", "J = 0 at fill", [lambda n: any(x in n.seen for x in ("false lift", "steered")) if until(n, dealt(blocks=seven), "released", 30, then=lambda g, a: dict(fill=77)) else True]),
    ("no top at fill", "the closed top at fill", [top_of_fill]),
    ("star at fill", "W* = 0 at fill", [partial(until, P=dealt(blocks=seven), what="steered", count=20, fill=x, move=6) for x in (0, 1, 3, 15)]),
    ("no low part at fill", "the closed low part at fill", [partial(at_fill, low=True), partial(at_fill, low=True, notes=True)]),
    ("erase", "the erasure of numbers", [partial(carried, col=3), partial(at_fill, low=True), partial(at_fill, low=True, notes=True)]),
]
