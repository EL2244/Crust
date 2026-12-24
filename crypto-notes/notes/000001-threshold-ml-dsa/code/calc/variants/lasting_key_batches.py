"""Channels, dealings, batches and the replay of the robust group key (specs/group-key.md, Table F, rows of Table E and rules of section 6).

Run:  python3 lasting_key_batches.py   (about five minutes, in two processes)

Members take messages only. Records come from one ideal log that tests signers and fit. A batch opens squares of numbers, products of signs with the mask of the key,
and a check with one level of interpolation. A link and two releases stand for key step and signing. Each play is a move of the network and f cheaters.
"""
from multiprocessing import Pool
from types import SimpleNamespace

from _lasting_key_batches import *


def run(net, N, C=None, skip=()): return Run(net, N, C or ({2} if N == 4 else {2, 5})).link(skip)
def truth(R, obj): return read({j: vec(R.m[j].form(obj)) for j in R.good[-R.f - 1:]})
def ended(R, B, late=()): return bool(B and R.through(B, late) and R.use(B))
def mixed(R): return R.C + R.good[1:R.f + 2]
def stalled(R, B): return bool(B) and not R.level(B, 1) and not R.name()


def bend(R, level, by=1, col=0, power=0):
    """The first cheater shifts one value of a level, with vectors that fit its list."""
    w = weights(sorted(R.all, key=lambda j: (j not in R.C, j))[:2 * R.f + 1])[R.C[0]]
    R.m[R.C[0]].lie = dict(vector={level: {k: (col, by * pow(k, power, PRIME) * pow(w, -1, PRIME)) for k in R.all}})


def shift(R, B, square):
    """A shift of the first value of level 1 after which this value is a square, or is none. The value is a number, which counts as known. A blind shift fits with chance 1/2."""
    a = const(read({j: R.m[j].values(B)["a"][0] for j in R.all[:R.f + 1]}))
    return next(t for t in range(1, PRIME) if squares([Lin(a * a + t)]) == square)


def spoiled(R, B, level=2, by=1):
    R.audit(B)
    for l in range(1, LEVELS + 1):
        bend(R, l, by) if l == level else R.m[R.C[0]].__dict__.pop("lie", None)
        if not R.level(B, l):
            return False
    R.checks(B)
    return True


def honest(net, N):
    R = run(net, N)
    B = R.batch()
    return ended(R, B) and all(same(R.m[j].mem["got"]["z", B, k], truth(R, ("z", B, k))) for j in R.good for k in (0, 1)) and not R.falls()


def quiet(net, N):
    R = run(net, N)
    R.silent = set(R.C)
    return ended(R, R.batch()) and not R.falls()


def named(net, N, how):
    """A lie ends in a record that identifies a cheater, and the next batch serves."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    R.m[c].lie = dict(value=dict(shift={y: (0, 5)}), piece=dict(pieces={0, 1, 2}), zero=dict(shift={y: (R.m[c].P["zero"][0], 5)}), fragment=dict(fragments={y: set(R.all)})).get(how, {})
    ds = [R.deal(i, [l for l in R.all if l != y] if (how, i) == ("fragment", c) else None) for i in (R.good if how == "withheld" else mixed(R))]
    B = R.take(ds)
    [R.mend(d, y) for d in ds if d not in R.m[y].mem["held"]]
    R.m[c].lie = {}
    if how == "piece":
        R.audit(B)
    elif how == "zero":
        R.through(B, R.good[-1:]), R.end(B, "abort"), R.replay(B)
    elif how in ("vector", "withheld"):
        spoiled(R, B), R.end(B, "abort"), R.replay(B, who=R.good)
    elif how == "result":
        R.level(B, 1, record=False)
        r = R.results[B, 1, c]
        R.results[B, 1, c] = R.m[c].told(B, 1, r["val"] + 1, r["named"])
        R.fix(B, 1), R.end(B, "abort"), R.replay(B, who=R.good)
    R.m[c].lie = {}
    return R.name() == {c} and ended(R, R.batch(R.good)) and not R.falls()


def shifted(net, N, how):
    """A dealer shifts the point of one honest place. Its vectors of the second level then show its point of the mask."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    p = R.m[c]
    p.lie = dict(shift={y: (0, 5)}) | dict(weights=dict(w=0), degree=dict(long=True)).get(how, {})
    if how == "header":
        p.lie = {}
        R.m[y].receipt(**p.hand(p.deal(), y))
    if how in ("signed", "header"):
        d = R.deal(c, [l for l in R.all if l != y], [])
        x = p.mem["dealt"][d]
        if how == "signed" and (sig := R.m[y].receipt(**p.hand(d, y, dict(x["h"], comb=x["fit"]([y] + R.good[1:R.f + 1], x["pts"]))))):
            R.first[d].append((R.K[y - 1], sig))
        x["list"] = None
        R.spread(d)
    else:
        d = R.deal(c)
    B = R.take([d] + [R.deal(i) for i in mixed(R)[1:]])
    return ended(R, B, {y}) and R.falls()


def falsify(R, obj, to, through, senders, times_=1, key=None):
    """Points on a false polynomial through the points of the places in through. It gives True if place to decodes a false value."""
    frames = {j: R.m[j].open(obj=obj) for j in R.good}
    if not all(frames.values()):
        return False
    seen = {j: next(iter(m.values()))["body"] for j, m in frames.items()}
    base = {j: seen[j] for j in through}
    if len(base) <= R.f:
        base[0] = read({j: seen[j] for j in R.good[-R.f - 1:]}) + 1
        base |= {j: seen[j] for j in [j for j in R.good if j not in base and j not in senders][:R.f + 1 - len(base)]}
    for j in [j for j in base if j not in (0, to)]:
        R.m[to].point(frm=j, obj=obj, msg=frames[j][to])
    for j in senders * times_:
        k = R.m[j].mem["to"][to] if j in R.C else key or bytes(32)
        R.m[to].point(frm=j, obj=obj, msg=frame(R.net, k, R.m[to].label(obj, j, to), read(base, j), False))
    return obj in R.m[to].mem["got"] and not same(R.m[to].mem["got"][obj], read({j: seen[j] for j in R.good[-R.f - 1:]}))


def helped(net, N, how):
    """A place that complains rightly gets false help. Its point then completes a false decoding of the link."""
    R = run(net, N)
    c, y, row = R.C[0], R.good[0], R.m[1].P["hid"][0]
    R.m[c].lie = dict(shift={y: (0, 5)})
    d = R.deal(c)
    B = R.take([d] + [R.deal(i) for i in mixed(R)[1:]])
    liar = c if how == "dealer" else R.C[-1]
    x, P = R.m[liar].mem["held"][d], R.m[c].P
    off = vec([(i == row) - weighed(R.m[c], x["h"], P["mask"])[row] * (i == P["mask"]) for i in range(P["size"])])
    if how == "dealer":
        x["key"] = Lin(1)
        x["padded"] = x["pts"] + pad(net, x["key"], P["size"])
        net.tell(net.keyof(x["key"], "pad"))
    if how != "few":
        x["padded"] = x["padded"] + off
    R.mend(d, y, R.good[1:R.f + 1] if how == "few" else [liar] + R.good[1:])
    R.m[c].lie = {}
    return R.through(B) and R.end(B, "commit") and d in R.m[y].mem["held"] and falsify(R, ("link", B), R.good[1], [y] + R.good[1:R.f + 1], R.C)


def decoded(net, N, how):
    """A false value of the link at one honest place."""
    y, fake = 1, [3] if N == 4 else [3, 4]
    R = run(net, N, skip=[(i, y) for i in fake] if how == "channel" else ())
    R.keys = {}
    if how == "channel":
        for i in fake:
            ct, R.keys[i] = net.encaps(R.offer(i, y)["ek"], coins := net.rng.bytes(32))
            net.tell(coins), R.m[y].finish(peer=i, ct=ct, sig=b"")
    B = R.batch()
    if not (R.through(B) and R.end(B, "commit")):
        return False
    if how == "channel":
        return falsify(R, ("link", B), y, [y], R.C) or forged(R, B, y, fake)
    return falsify(R, ("link", B), y, [y], R.C + (fake if how == "tag" else []), 2 if how == "repeat" else 1)


def forged(R, B, y, fake):
    obj, got = ("link", B), dict(R.m[y].mem["pts"]["link", B])
    base = {j: got[j] for j in [y] + R.C}
    for i in fake:
        R.m[y].point(frm=i, obj=obj, msg=frame(R.net, R.keys[i], R.m[y].label(obj, i, y), read(base, i), False))
    return obj in R.m[y].mem["got"] and not same(R.m[y].mem["got"][obj], truth(R, obj))


def renamed(net, N):
    """Frames of the coin for the audit come again as the coin for the check."""
    R, kept = run(net, N), []
    B = R.batch()
    R.decode(("coin", B, "audit"), bend=lambda j, k, m: kept.append((j, k, m)) or m)
    [R.m[k].point(frm=j, obj=("coin", B, "check"), msg=m) for j, k, m in kept]
    return any(("coin", B, "check") in R.m[j].mem["got"] for j in R.good)


def keys(net, N, how):
    """The network reads what honest dealers send to one honest place."""
    y = 1
    R = run(net, N, skip=[(i, y) for i in range(2, N + 1)])
    c, (dk, ek) = R.C[0], net.pair("kem")
    net.tell(dk)
    for i in R.all[1:]:
        mine = R.offer(i, y)
        if i in R.C:
            theirs = mine
            for ct in (b"1" * 32, b"2" * 32):
                R.m[y].finish(peer=i, ct=ct, sig=R.m[i].sign("ciphertext", mine["ek"], ct, *((E, y, i) if net.on("ciphertext names") else ())))
    for i in R.good[1:]:
        R.m[i].accept(peer=y, **(theirs | dict(ek=ek, sig=b"") if how == "swap" else theirs))
    R.silent = {y}
    ds = [R.deal(i) for i in mixed(R)]
    [R.m[R.h[d]["dealer"]].hand(d, y) for d in ds if y in R.m[R.h[d]["dealer"]].mem["to"]]
    return ended(R, R.take(ds)) and R.falls()


def copied(net, N):
    """A cheater signs the key of an honest place as its own, and the ciphertext goes to the true holder ahead of the true one. The cheaters then fall silent."""
    y, i = 1, 3
    R = run(net, N, skip=[(i, y), (i, 2)])
    k = R.offer(i, y)
    R.m[y].finish(peer=i, **R.m[i].accept(peer=2, ek=k["ek"], sig=R.m[2].sign("key", k["ek"], *R.m[2].names(2, i)), start=R.m[2].announce()))
    R.m[y].finish(peer=i, **R.m[i].accept(peer=y, **k))
    R.silent = set(R.C)
    return not ended(R, R.batch()) and not R.name()


def asked(net, N, how):
    """Requests for parts, for a point that is not due and for the vectors of other collectors."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    frm = y if how == "unsigned" else c
    B = R.batch()
    sig = lambda *a: b"" if how == "unsigned" else R.m[c].sign(*a)
    if how in ("parts", "unsigned"):
        [R.m[j].give(frm=frm, d=d, owner=l, start=b"", sig=sig("part", E, d, l, b"")) for d in R.h for j in R.good for l in R.good if l in R.m[j].mem["held"][d]["parts"] and (how == "parts" or l == y)]
    if how == "early":
        [R.m[j].again(frm=c, obj=("link", B), to=None, start=b"", sig=sig("again", E, ("link", B), None, b"")) for j in R.good]
        return spoiled(R, B) and R.end(B, "abort") and (R.replay(B), R.falls())[1]
    ok = ended(R, B)
    [R.m[j].again(frm=frm, obj=("vector", B, 2), to=k, start=b"", sig=sig("again", E, ("vector", B, 2), k, b"")) for j in R.good for k in R.good if j != k and (how == "vectors" or k == frm != j)]
    return ok and R.falls()


def starts(net, N, how):
    """A cheater shows honest places many starts of one honest peer: old ones, made-up ones, or ones that it asked for. Then the cheaters fall silent."""
    R = Run(net, N, {2} if N == 4 else {2, 5})
    y, c = R.good[0], R.C[0]
    p, nonces = R.m[c if how == "own" else y], [net.rng.bytes(32) for _ in range(FEW + 1)]
    if how == "asked":
        R.link()
        shown = [p.announce() for _ in range(FEW)]
    else:
        shown = [dict(epoch=e, nonce=x, sig=b"" if how == "made" else p.sign("start", e, x)) for k, x in enumerate(nonces) for e in [b"past %d" % k if how == "old" else E]]
    [R.m[l].offer(peer=p.j, start=x) for l in R.good[1:] for x in shown]
    if how == "own":
        return len(R.m[R.good[1]].mem["met"][c]) > FEW
    R.restart(y) if how == "asked" else R.link()
    R.silent = set(R.C)
    return not ended(R, R.batch()) and not R.name()


def lured(net, N, goal="key", how="part"):
    """One honest place is late for one honest dealer. It gets one true part, and one off its leaf from a cheater. Or it gets true parts, and fragments under a list that the network made up."""
    R = run(net, N)
    c, y, i, o = R.C[0], *R.good[:3]
    d = R.deal(i, [l for l in R.all if l != y])
    B = R.take([d] + [R.deal(j) for j in mixed(R) if j != i])
    p, ask = R.m[y], dict(frm=y, d=d, owner=y, start=b"s", sig=R.m[y].sign("part", E, d, y, b"s"))
    x = R.m[c].mem["held"][d]
    off = dict(h=None, signed=None, path=x["paths"][y], msg=R.m[c].send(y, ("part", d, y, b"s"), [x["parts"][y] + 1], True, x["paths"][y]))
    if how == "part":
        p.late(d=d, start=b"s", parts=[(o, R.m[o].give(**ask)), (c, off)], frags=[(j, v[y]) for j, v in R.frags[d].items()])
    else:
        false = encode(vec([1] * p.P["size"]), N, R.f)
        p.late(d=d, start=b"s", parts=[(j, R.m[j].give(**ask)) for j in R.all if j != y], frags=[(j, (false[j - 1], leaves(false))) for j in R.all], list=[(y, root(leaves(false)))])
    R.mend(d, y)
    return ended(R, B) and R.falls() == (goal == "key")


def complained(net, N, how):
    """Cheaters give an honest dealer no receipt, and complain."""
    R = run(net, N)
    i, c = R.good[0], R.C[0]
    d = R.deal(i, R.good)
    R.take([d] + [R.deal(j) for j in R.good[1:]])
    p, h, l, at = R.m[c], R.h[d], c, dict(R.list[d])[c]
    parts = [(j, (p.take(j, ("part", d, c, b""), m["msg"], True)[0], m["path"])) for j in R.good for m in [R.m[j].give(frm=c, d=d, owner=c, start=b"", sig=p.sign("part", E, d, c, b""))]]
    frags = [(j, x[c]) for j, x in R.frags[d].items()]
    if how == "other":
        at, frags = dict(R.list[d])[R.C[1]], [(j, x[R.C[1]]) for j, x in R.frags[d].items()]
    elif how == "made":
        false = [v + 1 for v in encode(rebuild({j: x[0] for j, x in frags[:R.f + 1]}, p.P["size"]), N, R.f)]
        at, frags = root(leaves(false)), [(j, (false[j - 1], leaves(false))) for j in R.all]
    elif how == "leaf":
        frags = [(j, frags[-1 - k][1]) for k, (j, _) in enumerate(frags)]
    elif how == "few":
        parts = parts[:R.f]
    elif how == "place":
        l = R.good[1]
    x = dict(h=h, l=l, signed=R.signed[d], parts=parts, frags=frags, at=at)
    [R.m[j].help(frm=c, sig=p.sign("complaint", E, x), **x) for j in R.good[1:]]
    return R.framed()


def listed(net, N, how):
    """Lists under the name of an honest dealer: a made-up one, two with no signature, a second one, one shown twice, the copy of another place, or one before the receipts."""
    R = run(net, N)
    i, y = R.good[0], R.good[1]
    p = R.m[i]
    if how == "early":      # each dealer is asked for its list first, and the last honest place stays late
        ds, late = [R.deal(j, [], []) for j in R.all[:2 * R.f + 1]], R.good[-1]
        for d, j in zip(ds, R.all):
            x = R.lists.get(d)
            R.first[d] += [(R.K[l - 1], R.m[l].receipt(**R.m[j].hand(d, l))) for l in R.all if l not in (j, late)]
            R.spread(d, x=x)
        B = R.take(ds)
        [R.mend(d, late) for d in ds if B]
        R.silent = set(R.C)
        return not ended(R, B) and not R.name() or R.falls() or R.framed()
    d = R.deal(i, [l for l in R.all if l != y], [])
    one = R.list[d], R.signed[d]
    if how == "copies":      # each place gets its own copy, and then that of the dealer
        x = R.lists[d]
        R.spread(d, x=x)
        [R.m[j].second(d=d, list=x["list"], sig=x["sig"], frags=x["frags"][i], outside=x["outside"]) for j in R.good[2:]]
        return R.framed()
    if how == "unsigned":
        [R.m[j].twice_dealt(h=R.h[d], one=([], bytes(32)), two=([(y, bytes(32))], bytes(32))) for j in R.good[1:]]
        return R.framed()
    if how == "made":      # a batch aborts, and the replay reads the fragments under the recorded list
        false = encode(vec([1] * p.P["size"]), N, R.f)
        R.list[d] = [(y, root(leaves(false)))]
        for l in set(R.all) - {y}:
            if x := R.m[l].second(d=d, list=R.list[d], sig=bytes(32), frags={y: (false[l - 1], leaves(false))}, outside=R.first[d]):
                R.second[d].append((R.K[l - 1], x["sig"]))
                R.frags[d][l] = x["frags"]
        B = R.take([d] + [R.deal(j) for j in R.all if j != i][:2 * R.f])
        return bool(B) and spoiled(R, B) and bool(R.end(B, "abort")) and bool(R.replay(B) - set(R.C))
    x = p.enlist(d=d, sigs=R.first[d] + [(R.K[y - 1], R.m[y].receipt(**p.hand(d, y)))]) if how == "second" else None
    [R.m[j].twice_dealt(h=R.h[d], one=one, two=(x["list"], x["sig"]) if x else one) for j in R.good[1:]]
    return R.framed()


def starved(net, N, how):
    """A dealer serves only f + 1 honest places, with a lie or, for how = "true", with none. With how = "later" it shows them a second list after the record. The cheaters then fall silent, and nobody is identified."""
    R = run(net, N)
    c, X, Y = R.C[0], R.good[:R.f + 1], R.good[R.f + 1:]
    p = R.m[c]
    p.lie = dict(parts=Y) if how == "parts" else dict(fragments={y: set(R.all) for y in Y}) if how == "open" else dict(header=bytes(32)) if how == "unsigned" else {}
    d = R.deal(c, R.C + X, None if how in ("parts", "open", "true", "unsigned", "later") else [])
    x = p.mem["dealt"][d]
    true, false = ({l: encode(x["padded"][l] + k, N, R.f) for l in Y} for k in (0, 1))
    other = [(y, root(leaves(false[y]))) for y in Y]      # true roots over false padded points
    lists = {"outside": [[]], "twice": [R.list[d] + other], "turned": [other + R.list[d]], "two": [R.list[d], other]}.get(how, [R.list[d]] * (how == "junk"))
    for L in lists:
        R.list[d], R.signed[d], R.second[d], R.frags[d] = L, p.sign("list", E, d, L), [], {}
        for l in R.C + X:
            frags = {(y, root(leaves(v[y]))): (v[y][l - 1] + (how == "junk"), leaves(v[y])) for y in Y for v in (true, false)}
            if z := R.m[l].second(d=d, list=L, sig=p.sign("list", E, d, L), frags=frags, outside=R.first[d]):
                R.second[d].append((R.K[l - 1], z["sig"]))
                R.frags[d][l] = z["frags"]
    B = R.take([d] + [R.deal(i) for i in R.good[:2 * R.f]])
    for l in X if how == "later" else ():
        R.m[l].second(d=d, list=other, sig=p.sign("list", E, d, other), frags={y: (false[y][l - 1], leaves(false[y])) for y in Y}, outside=R.first[d])
    R.silent = set(R.C)
    [R.mend(d, y) for y in Y if B]
    if how == "open":
        return R.name() == {c} and not R.level(B, 1) and not R.log.open[B]["ended"]
    return stalled(R, B)


def stripped(net, N):
    """Beside silent cheaters the network first shows a late place its parts with no signature on header or list, and then the true messages."""
    R = run(net, N)
    y = R.good[-1]
    ds = [R.deal(i, [l for l in R.all if l != y]) for i in R.all[:2 * R.f + 1] if i != y]
    B = R.take(ds)
    R.silent = set(R.C)
    [R.mend(d, y, first=lambda m, k=k: dict(m, **{("signed", "head")[k % 2]: bytes(32)})) for k, d in enumerate(ds)]
    return ended(R, B) and not R.name() and not R.falls()


def bared(net, N): return not stripped(net, N)


def piecemeal(net, N):
    """Beside silent cheaters only f + 1 honest places hold parts for a late place, and their parts reach it one by one."""
    R = run(net, N)
    late = R.good[-R.f:]
    y, ds = late[0], [R.deal(i, [l for l in R.all if l not in late or l == i]) for i in R.good[:R.f + 1] + R.C]
    B, R.silent = R.take(ds), set(R.C)
    for d, j in [(d, j) for d in ds for j in R.good[:R.f + 1]]:
        m = R.m[j].give(frm=y, d=d, owner=y, start=b"s", sig=R.m[y].sign("part", E, d, y, b"s"))
        R.m[y].late(d=d, start=b"s", parts=[(j, m)], frags=[(k, x[y]) for k, x in R.frags[d].items() if k in R.good])
    [R.mend(d, l) for d in ds for l in late[1:]]
    return ended(R, B) and not R.name() and not R.falls()


def aired(net, N, how):
    """A place complains rightly of a false point or of false fragments. All holders have given it their parts, and one part of a cheater lies off its leaf."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    R.m[c].lie = dict(shift={y: (0, 5)}) if how == "value" else dict(fragments={y: set(R.all)})
    ds = [R.deal(i, [l for l in R.all if l != y] if i == c else None) for i in mixed(R)]
    B, x = R.take(ds), R.m[R.C[-1]].mem["held"][ds[0]]
    x["parts"] = x["parts"] | {y: x["parts"][y] + 1}
    said, R.m[c].lie = R.mend(ds[0], y), {}
    return not said or R.name() != {c} or not ended(R, R.batch(R.good)) or R.falls()


def drawn(net, N, how):
    """Records that take dealings of too few honest dealers, or one dealing twice."""
    R = run(net, N)
    ds = [R.deal(i) for i in (R.C + R.good[:1] if how == "few" else mixed(R) if how == "twice" else R.C * 2 + R.good[:1])]
    B = R.take(ds, dict(zip(ds[R.f:2 * R.f], R.good[1:])) if how == "named" else None)
    return ended(R, B) and (how != "twice" or ended(R, R.take(ds))) and R.falls()


def anew(net, N, how):
    """An identified party spoils a second batch, as a dealer or as a sender."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    R.m[c].lie = dict(shift={y: (R.m[c].P["zero"][0], 5)})
    d = R.deal(c)
    R.m[c].lie = {}
    B = R.batch(R.good)
    spoiled(R, B), R.end(B, "abort"), R.replay(B)
    R.m[c].lie = {}
    B = R.take([d] + [R.deal(i) for i in R.good[:2 * R.f]]) if how == "dealer" else R.batch(R.good)
    R.silent = set() if how == "named" else set(R.C)
    if how == "result":
        R.audit(B), R.level(B, 1, record=False)
        r = R.results[B, 1, y]
        R.results[B, 1, c] = R.m[c].told(B, 1, r["val"] + 1, r["named"])
        R.fix(B, 1)
    elif B:
        R.through(B) if how == "dealer" else spoiled(R, B)
    R.silent = set()
    return bool(B) and bool(R.end(B, "abort")) and R.replay(B) == {c}


def alone(net, N, kind):
    """Records on the signatures of the cheaters."""
    R = run(net, N)
    B = R.batch()
    own = lambda k, *x: [(R.K[c - 1], R.m[c].sign(k, E, *x)) for c in R.C]
    if kind == "identify":
        return R.framed()
    if kind == "abort":
        return bool(R.put("abort", dict(batch=B), own("abort", dict(batch=B)))) and not R.replay(B)
    if kind == "reply":
        R.audit(B), R.level(B, 1, record=False)
        body = dict(batch=B, level=1, root=H("reply", [Lin(4)] * (2 * R.f + 1)))
        ok = R.put("reply", body, own("reply", body))
        R.fix(B, 1), [R.vote(B, j, R.m[j].compare(B=B, level=1)) for j in R.good]
        return bool(ok and R.end(B, "abort")) and not R.replay(B)
    spoiled(R, B)
    sigs = own("commit", dict(batch=B)) * (N if kind == "repeat" else 1) + (R.votes.get(("abort", B, None, False), []) if kind == "context" else [])
    return bool(R.put("commit", dict(batch=B), sigs))


def unseen(R, B, level, c):
    """Lists for a result of cheater c: its own, which it has sent to nobody, and 2f of honest places."""
    x = R.m[c].owe(B=B, level=level)
    return [(c, x["roots"], x["sig"])] + R.results[B, level, c]["named"][:2 * R.f]


def split(net, N, how):
    """One honest place gets a false result of the first level. It comes before the others, or once the true reply is recorded: as the first of this collector ("first"), the second ("after") or the third ("third").
    With how = "unseen" it names a list of the cheater that no other honest place has seen."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    B = R.batch()
    R.audit(B), R.level(B, 1, record=how in ("after", "third"), senders=R.good if how == "unseen" else None)
    r = R.results[B, 1, c]
    seen = {k: R.results[B, 1, k]["val"] for k in R.good[:2 * R.f]}
    named = unseen(R, B, 1, c) if how == "unseen" else r["named"]
    false = R.m[c].told(B, 1, r["val"] + next(t for t in range(1, PRIME) if squares(columns({c: r["val"] + t} | seen))), named)      # the false reply holds squares only
    if how in ("after", "third"):      # the second of three holds the true value and names other lists
        more = [(j, R.sent[B, 1, j]["roots"], R.sent[B, 1, j]["sig"]) for j in R.good]
        [R.vote(B, y, R.m[y].hear(B=B, level=1, r=v)) for v in [R.m[c].told(B, 1, r["val"], more)] * (how == "third") + [false]]
        return bool(R.end(B, "abort")) and not R.replay(B, who=R.good)
    if how == "first":
        R.fix(B, 1, lambda j, k, v: (j, k) != (y, c) and v), R.vote(B, y, R.m[y].hear(B=B, level=1, r=false))
        R.silent = set(R.C)
        R.decode(("coin", B, "signs"))
        return not (R.through(B, start=2) and R.use(B)) and not (R.end(B, "abort") and R.replay(B, who=R.good)) and not R.name()
    x = [R.m[y].hear(B=B, level=1, r=v) for v in [false] + [R.results[B, 1, k] for k in R.good[:2 * R.f]]][-1]
    if how in ("silent", "unseen"):      # the others get the true result, all results of honest places arrive, and the cheaters fall silent
        R.silent = set(R.C)
        R.vote(B, y, x, 1)
        fixed = R.fix(B, 1, lambda j, k, v: (j, k) != (y, c) and v)
        return not fixed and not (R.end(B, "abort") and R.replay(B, who=R.good)) and not R.name()
    if how == "own":
        R.m[y].adopt(B=B, level=1, reply=x[2])
    if how == "twice":
        R.silent = {y}
        R.fix(B, 1)
        body = dict(batch=B, level=1, root=H("reply", x[2]))
        R.put("reply", body, [(R.K[j - 1], R.m[j].sign("reply", E, body)) for j in R.C] + [(R.K[y - 1], x[1])])
        R.silent = set()
        R.m[y].adopt(B=B, level=1, reply=x[2])
    else:
        R.fix(B, 1, lambda j, k, v: j != y and v)
    R.decode(("coin", B, "signs"))
    ok = R.through(B, {y}, 2) and R.use(B)
    if how == "late":
        R.end(B, "abort"), R.replay(B)
    return bool(ok) and R.falls()


def opened(net, N, how):
    """Keys of dealings leave although the mask is linked to the key."""
    R = run(net, N)
    B = R.batch()
    if how == "link":
        R.decode(("link", B))
        return spoiled(R, B) and R.end(B, "abort") and (R.replay(B), R.falls())[1]
    ok, old = ended(R, B), list(R.h)
    if how == "other":
        B = R.batch()
        ok = ok and spoiled(R, B) and R.end(B, "abort")
    [R.m[j].publish(B=B, more=old) for j in R.good]
    return ok and R.falls()


def blamed(net, N, how):
    """A replay or a pair of signed objects that names an honest place, or nobody."""
    R = run(net, N)
    c, y, k = R.C[0], R.good[0], R.good[1]
    p, z = R.m[c], R.m[c].P["zero"][0]
    p.lie = dict(zero=dict(shift={y: (z, 5)}), used=dict(shift={y: (z, 5)}), off=dict(off={y: vec([5 * (i == z) for i in range(p.P["size"])])})).get(how, {})
    ds = [R.deal(i) for i in (mixed(R) if p.lie or how == "key" else R.good)]
    if how == "key":
        x = p.mem["dealt"][d := p.deal()]
        other = x["keys"] | {y: [Lin(7)]}
        x["padded"][y] = x["true"][y] + pad(net, Lin(7), p.P["size"])
        x["h"]["hp"][y - 1] = net.digest(x["padded"][y], None, "padded")
        x["h"]["comb"] = x["fit"](range(1, R.f + 2), x["true"]) and coefficients({l: score(net, weighed(p, x["h"], p.P["mask"]), x["true"][l], p.P) for l in range(1, R.f + 2)})
        p.mem["dealt"][d := name_of(net, x["h"])], x["keys"] = x, other
        p.mem["held"][d] = dict(h=x["h"], pts=x["true"][c], key=None, padded=None, parts={l: v[c - 1] for l, v in x["parts"].items()}, paths={l: leaves(v) for l, v in x["parts"].items()})
        R.h[d], R.first[d] = x["h"], [(R.K[l - 1], R.m[l].receipt(**p.hand(d, l)) if l != c else p.sign("receipt", E, d)) for l in R.all]
        R.first[d] = [v for v in R.first[d] if v[1]]
        ds[0] = R.spread(d)
    B = R.take(ds)
    p.lie = dict(loose={k: 1}) if how == "loose" else {}
    strip = lambda j, pub: pub
    if how in ("levels", "same", "forged", "again"):
        R.audit(B), R.level(B, 1), R.level(B, 2)
        one, two = ((l, R.sent[B, l, y]["roots"], R.sent[B, l, y]["sig"]) for l in (1, 2))
        if how == "again":
            [R.m[j].hear(B=B, level=2, r=r) for r in [R.m[k].result(B=B, level=2, senders=R.all[-2 * R.f - 1:])] if r for j in R.good]
        else:
            [R.m[j].twice(frm=y, B=B, one=one, two=dict(levels=two, same=one, forged=(1, two[1], b""))[how]) for j in R.good]
        return R.framed()
    if how in ("result", "junk"):
        R.audit(B), R.level(B, 1, record=False)
        r = R.results[B, 1, c]
        R.results[B, 1, k if how == "result" else c] = dict(r, frm=k, val=r["val"] + 1, sig=b"") if how == "result" else p.told(B, 1, r["val"] + 1, [(j, [b""] * N, b"") for j in R.all[:2 * R.f + 1]])
        R.fix(B, 1)
    elif how in ("lower", "withheld", "false", "key"):
        spoiled(R, B, *((1, shift(R, B, True)) if how == "lower" else ()))
    else:
        R.through(B, R.good[-1:])
    if how in ("zero", "used"):
        strip = lambda j, pub: {} if j == y else {d: dict(v, parts={l: w for l, w in v["parts"].items() if l != y}) for d, v in pub.items() if d not in ("results", "lists")}
    if how == "false":
        strip = lambda j, pub: {d: dict(v, padded=v["padded"] + 1) for d, v in pub.items() if d not in ("results", "lists")} if j == c else pub
    if not R.end(B, "abort"):
        return False
    out = R.replay(B, strip, R.good if how == "withheld" else None)
    return not out if how in ("junk", "withheld") else y in out if how == "zero" else bool(out - set(R.C)) or how == "key" and not out


def collected(net, N, how):
    """An honest collector is asked for a result on few senders: on f + 1 beside silent cheaters, or on one honest sender at the second level. Or the network shows collectors lists with no signature."""
    R = run(net, N)
    y, k = R.good[:2]
    B, rest = R.batch(R.good), [j for j in R.all if j != k]
    R.audit(B)
    if how == "one":
        R.level(B, 1), R.decode(("coin", B, "signs")), R.level(B, 2, record=False, collectors=rest)
        R.m[k].result(B=B, level=2, senders=[y])
        return bool(R.fix(B, 2) and R.through(B, start=3) and R.use(B)) and R.falls()
    R.silent = set(R.C)
    if how == "few":
        R.level(B, 1, record=False, collectors=rest)
        R.results |= {(B, 1, k): v for v in [R.m[k].result(B=B, level=1, senders=R.good[:R.f + 1])] if v}
    else:
        [R.m[l].collect(B=B, level=1, frm=j, roots=[bytes(32)] * N, sig=bytes(32), msg=dict(body=vec([0, 0]), tag=bytes(32))) for l in R.good for j in R.good if j != l]
    return stalled(R, B)


def crammed(net, N, goal="stall", soon=False):
    """A collector shows one honest place a false result, and shows the others two true ones that name other lists. Then the cheaters fall silent, all that honest places pass on arrives,
    a record names the collector, and timers fire. With soon each copy of the false result reaches the others before they have formed their replies."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    B = R.batch(R.good)
    R.audit(B), R.level(B, 1, record=False)
    r, seen = R.results[B, 1, c], {k: R.results[B, 1, k]["val"] for k in R.good[:2 * R.f]}
    false = R.m[c].told(B, 1, r["val"] + next(t for t in range(1, PRIME) if squares(columns({c: r["val"] + t} | seen))), r["named"])
    other = R.m[c].told(B, 1, r["val"], [(j, R.sent[B, 1, j]["roots"], R.sent[B, 1, j]["sig"]) for j in R.good])
    R.vote(B, y, [R.m[y].hear(B=B, level=1, r=v) for v in [false] + [R.results[B, 1, k] for k in seen]][-1], 1)
    [R.m[j].hear(B=B, level=1, r=v) for j in R.good[1:] for v in (r, other)]
    R.silent = set(R.C)
    if soon:
        R.vote(B, y, R.m[y].hear(B=B, level=1, r=r))
        R.owed = sorted(R.owed + [x for j in R.good for x in R.m[j].tells()], key=lambda x: x[1]["r"]["sig"] != false["sig"])
        R.relay()
    fixed, named = R.fix(B, 1, lambda j, k, v: k in R.good and v), R.name() == {c}
    R.owed += [("hear", dict(B=B, level=l, r=v)) for j in R.good for l, v in R.m[j].urges(B)]
    abort = R.end(B, "abort")
    if goal == "end":
        return bool(abort) and R.replay(B, who=R.good) == {c} and ended(R, R.batch()) and not R.falls()
    return named and not fixed and not abort and not R.level(B, 1) and not R.end(B, "abort") and not R.log.open[B]["ended"]


def planted(net, N, how="complaint"):
    """All places give receipts. The record names a list that a cheater made up. The cheater complains under it, or shows its fragments in a replay."""
    R = run(net, N)
    c = R.C[0]
    p, ds = R.m[c], [R.deal(i) for i in R.good]
    false = encode(vec([1] * p.P["size"]), N, R.f)
    R.list |= {d: [(c, root(leaves(false)))] for d in ds}
    B = R.take(ds)
    if how == "replay":
        shown = [(j, {ds[0]: dict(key=None, padded=None, parts={}, frags={c: (false[j - 1], leaves(false))})}) for j in R.all]
        return bool(B) and spoiled(R, B) and bool(R.end(B, "abort")) and bool(R.replay(B, who=R.good, more=lambda _: shown) - set(R.C))
    for d in ds if B else ():
        parts = [(j, (p.take(j, ("part", d, c, b""), m["msg"], True)[0], m["path"])) for j in R.good for m in [R.m[j].give(frm=c, d=d, owner=c, start=b"", sig=p.sign("part", E, d, c, b""))]]
        x = dict(h=R.h[d], l=c, signed=bytes(32), parts=parts, frags=[(j, (false[j - 1], leaves(false))) for j in R.all], at=R.list[d][0][1])
        [R.m[j].help(frm=c, sig=p.sign("complaint", E, x), **x) for j in R.good]
    return ended(R, B) and R.falls() and R.framed()


def belated(net, N):
    """The cheaters and f + 1 honest places run a spoiled batch up to the abort, while the other f get only its records. Results and replies then reach these, and all honest places replay."""
    R = run(net, N)
    late = R.good[-R.f:]
    B, R.silent = R.batch(R.good), set(late)
    if not (spoiled(R, B) and R.end(B, "abort")):
        return False
    R.silent = set(R.C)
    [R.vote(B, y, R.m[y].hear(B=B, level=l, r=r), l) for (_, l, k), r in list(R.results.items()) for y in late if k in R.good]
    [R.m[y].adopt(B=B, level=l, reply=R.reply[x]) for y in late for l, x in R.m[y].mem["batch"][B]["roots"].items()]
    return not R.replay(B, who=R.good)


def scattered(net, N):
    """Two collectors show false results that give one false reply, each to two honest places. Each names a list of its own that others have not seen.
    The results from and to the fifth honest place come after the abort and a first replay, and the replay runs again."""
    R = run(net, N)
    B, near, far = R.batch(), R.good[:4], R.good[4]
    R.audit(B), R.level(B, 1), R.level(B, 2, record=False, senders=R.good)
    for c in R.C:
        R.results[B, 2, c] = R.m[c].told(B, 2, R.results[B, 2, c]["val"] + int(np.prod([c - h for h in near])), unseen(R, B, 2, c))
    R.fix(B, 2, lambda j, k, r: r if k in near and j != far or j in R.C and k == j or j in near and k == R.C[near.index(j) // 2] else None)
    R.level(B, 3), R.checks(B)
    if not R.end(B, "abort") or R.replay(B, who=R.good):
        return False
    [R.vote(B, j, R.m[j].hear(B=B, level=2, r=R.results[B, 2, k]), 2) for j in R.good for k in R.good if far in (j, k)]
    R.relay()
    return not R.replay(B, who=R.good)


def plain_run(net, N, C=None):
    """All follow the protocol. The cheaters and f + 1 honest places deal, in order of position."""
    R = run(net, N, C)
    return ended(R, R.take([R.deal(i) for i in sorted(mixed(R))])) and R.falls()


def header(net, N):
    R = run(net, N)
    x = R.m[1].mem["dealt"][R.deal(1)]
    return net.knows(sum(c[0] * w for c, w in zip(x["polys"], weighed(R.m[1], x["h"], R.m[1].P["mask"]))))


def product(net, N, how):
    """A false product is committed."""
    R = run(net, N)
    B = R.batch()
    if how == "square":
        return spoiled(R, B, 1, shift(R, B, False)) and bool(R.end(B, "commit"))
    R.audit(B), R.level(B, 1), R.decode(("coin", B, "check")), bend(R, 2), R.level(B, 2)
    got, n = R.m[R.C[0]].mem["got"].get(("coin", B, "check")), 2 * R.f + 1
    R.m[R.C[0]].lie = {}
    if how == "coin" and got is not None:
        w = weights(range(1, 4 * n + 2), number(got[0]))
        bend(R, 3, -w[n + 1] * pow(w[2 * n + 2], -1, PRIME), 0, 1)
    R.level(B, 3), R.checks(B)
    return bool(R.end(B, "commit"))


def signs(net, N):
    R = run(net, N)
    B = R.batch()
    R.decode(("coin", B, "signs"))
    return net.knows(*truth(R, ("coin", B, "signs")))


def pieces(net, N, how):
    """False pieces pass the audit, or serve in a release after it has failed. With a coin that is a hash, the dealer draws dealings until the one true piece is picked, five times in a row."""
    R = run(net, N)
    c = R.C[0]
    R.m[c].lie = dict(pieces={0, 1, 2} if how != "ground" else {0, 1})
    for _ in range(5 if how == "ground" else 1):
        ds = [R.deal(i) for i in mixed(R)[1:]]
        while how == "ground":
            d = R.m[c].deal()
            if number([x for _, x in sorted([(R.h[x]["dealer"], x) for x in ds] + [(c, d)])], c) % PIECES == 2:
                R.deal(c, d=d)
                break
        B = R.take(ds + [d if how == "ground" else R.deal(c)])
        if how == "served":
            R.m[c].lie = {}
            return ended(R, B) and c in dict(R.m[R.good[0]].makers(B, 0)) or R.falls() or R.framed()
        if not R.audit(B):
            return False
    return True


def mute(net, N):
    """A dealer with a true header gives false fragments for a late place. This place is helped, and sends vectors with no zeros of this dealer."""
    R = run(net, N)
    c, y = R.C[0], R.good[-1]
    R.m[c].lie = dict(fragments={y: set(R.all)})
    d = R.deal(c, [l for l in R.all if l != y])
    B = R.take([d] + [R.deal(i) for i in mixed(R)[1:]])
    R.mend(d, y)
    R.m[c].lie = {}
    if R.through(B, R.good[:R.f]) and R.use(B):
        return R.falls()
    return bool(R.end(B, "abort")) and bool(R.replay(B) - set(R.C))


def twofold(net, N):
    """A sender shows each collector its true list beside a frame with a false tag, and then a false list with vectors that fit. True on an abort that names nobody or an honest place."""
    R = run(net, N)
    c = R.C[0]
    B = R.batch(R.good)
    R.audit(B)
    x = R.m[c].owe(B=B, level=1)
    [R.m[k].collect(B=B, level=1, frm=c, roots=x["roots"], sig=x["sig"], msg=dict(m, tag=bytes(32))) for k, m in x["msgs"].items()]
    bend(R, 1, shift(R, B, False))
    R.level(B, 1, collectors=R.good)
    return bool(R.end(B, "abort")) and not {c} == R.replay(B, who=R.good)


def stale(net, N, how, files=False):
    """A cheater deals ahead. One honest place restarts once, the cheaters fall silent, and the supply is dropped. A record then takes an old dealing."""
    R = run(net, N)
    c, X = R.C[0], R.good[:R.f + 1]
    if how == "ahead":
        R.m[c].lie = dict(drop=dropped(len(R.log.recs), dict(before=None)))
    d = R.deal(c, R.C + X if files else None)
    sigs = [(R.K[j - 1], R.m[j].finished(h=R.h[d], list=R.list[d], first=R.first[d], second=R.second[d])) for j in R.all]
    R.restart(X[0], files)
    R.frags[d] = {j: v for j, v in R.frags[d].items() if j in X[1:]}
    R.silent = set(R.C)
    if not R.drop() or sum(bool(x[1]) for x in sigs) <= R.f:
        return False
    B = R.take([d] + [R.deal(i) for i in R.good[:2 * R.f]], drop=how == "claim")
    [R.mend(d, l) for l in R.good if B and d not in R.m[l].mem["held"]]
    return stalled(R, B)


def healed(net, N, files):
    """After one restart an old dealing spoils a batch with no name. One drop ends it, and the next batch serves beside silent cheaters."""
    R = run(net, N)
    c, X = R.C[0], R.good[:R.f + 1]
    old = [R.deal(c, R.C + X if files else None) for _ in range(2)]
    R.restart(X[0], files)
    R.frags |= {d: {j: v for j, v in R.frags[d].items() if j in X[1:]} for d in old}
    R.silent = set(R.C)
    B = R.take(old[:1] + [R.deal(i) for i in R.good[:2 * R.f]])
    [R.mend(old[0], l) for l in R.good if old[0] not in R.m[l].mem["held"]]
    return stalled(R, B) and R.drop() and not R.take(old[1:] + [R.deal(i) for i in R.good[:2 * R.f]]) and ended(R, R.batch()) and not R.name() and not R.falls()


def rejoined(net, N, goal, drop=False):
    """All places give receipts, also after a drop. One rejoins from its files, and a record takes the dealings beside silent cheaters."""
    R = run(net, N)
    if drop:
        R.drop()
    ds = [R.deal(i) for i in R.good]
    R.restart(R.good[0], True)
    R.silent = set(R.C)
    B = R.take(ds)
    return stalled(R, B) if goal == "stall" else ended(R, B) and not R.falls()


def relisted(net, N):
    """An honest dealer signs a list, rejoins from its files, and is shown one more receipt."""
    R = run(net, N)
    i, y = R.good[0], R.good[1]
    d = R.deal(i, [l for l in R.all if l != y], [])
    one, late = (R.list[d], R.signed[d]), R.m[y].receipt(**R.m[i].hand(d, y))
    R.restart(i, True)
    x = R.m[i].enlist(d=d, sigs=R.first[d] + [(R.K[y - 1], late)])
    [R.m[j].twice_dealt(h=R.h[d], one=one, two=(x["list"], x["sig"])) for j in R.good[1:] if x]
    return R.framed()


def piled(net, N, how):
    """Memory grows at a receiver: notes on headers of a cheater, notes on kinds that it made up, which wait or are refused, its lists or complaints on one dealing, its results or pairs of lists for one level, or its untaken dealings. Or those of honest dealers pile up over several drops."""
    R = run(net, N)
    if how == "lists":
        p, y = R.m[R.C[0]], R.m[R.good[0]]
        d = R.deal(p.j, [l for l in R.all if l != R.good[-1]])
        [y.second(d=d, list=L, sig=p.sign("list", E, d, L), frags={}, outside=R.first[d]) for k in range(FEW + 1) for L in [[(R.good[-1], H(k))]]]
        return len(y.mem["evidence"]) > FEW
    if how == "complaints":      # the dealing of a second cheater is false at this place, and the complaints differ in the order of their valid parts
        (c, k), y = R.C, R.m[R.good[0]]
        p, R.m[c].lie = R.m[k], dict(shift={k: (0, 5)})
        d = R.deal(c, [l for l in R.all if l != k])
        R.take([d] + [R.deal(i) for i in R.good[:2 * R.f]])
        parts = [(j, (p.take(j, ("part", d, k, b""), m["msg"], True)[0], m["path"])) for j in R.good for m in [R.m[j].give(frm=k, d=d, owner=k, start=b"", sig=p.sign("part", E, d, k, b""))]]
        for t in range(FEW + 1):
            x = dict(h=R.h[d], l=k, signed=R.signed[d], parts=parts[t:] + parts[:t], frags=[(j, v[k]) for j, v in R.frags[d].items()], at=dict(R.list[d])[k])
            y.help(frm=k, sig=p.sign("complaint", E, x), **x)
        return len(y.mem["evidence"]) > FEW
    if how in ("results", "pairs"):
        p, y, B = R.m[R.C[0]], R.m[R.good[0]], R.batch()
        R.audit(B), R.level(B, 1)
        r, x = R.results[B, 1, p.j], R.sent[B, 1, p.j]
        for k in range(1, FEW + 2):
            if how == "results":
                y.hear(B=B, level=1, r=p.told(B, 1, r["val"] + k, r["named"]))
            else:
                y.twice(frm=p.j, B=B, one=(1, x["roots"], x["sig"]), two=(1, [H(k)] * N, p.sign("vectors", E, B, 1, [H(k)] * N)))
        return len(y.mem["evidence"]) > FEW
    if how in ("headers", "kinds", "notes"):
        p, y = R.m[R.C[0]], R.m[R.good[0]]
        for k in range(2 * FEW + 1):
            p.lie = {} if how == "headers" else dict(kind="kind %d" % k) | (dict(drop=bytes(32)) if how == "kinds" else {})
            y.receipt(**p.hand(p.deal(), y.j))
        return len(y.mem["waiting"]) > FEW
    if how == "cheater":
        [R.deal(R.C[0]) for _ in range(FEW + 1)]
        return len(R.m[R.good[0]].mem["held"]) > FEW
    R.silent = set(R.C)
    for _ in range(FEW):
        R.deal(R.good[0]), R.drop()
    return not ended(R, R.batch())


def early(net, N, goal="stall", how=None):
    """Beside silent cheaters one honest place gets all dealings before it has read the drop that they name. It asks for them again after it has.
    First the network may show it old messages of honest dealers again."""
    R = run(net, N)
    y, R.silent = R.good[-1], set(R.C)
    old = [R.m[i].hand(R.deal(i), y) for i in R.good[:-1] for _ in range(FEW)] if how == "replayed" else []
    R.drop(R.good[:-1])
    [R.m[y].receipt(**m) for m in old]
    ds = [R.deal(i) for i in R.good[:-1] for _ in range(FEW)]
    R.news(), R.ask()
    ok = ended(R, R.take(ds[::FEW] + [R.deal(y)])) or ended(R, R.batch())
    return not ok if goal == "stall" else ok and not R.falls()


def tardy(net, N):
    """As in early, at two drops in a row. The second request of the late place has the bytes of the first."""
    R = run(net, N)
    y, R.silent = R.good[-1], set(R.C)
    for _ in range(2):
        R.drop(R.good[:-1])
        ds = [R.deal(i) for i in R.good[:-1] for _ in range(FEW)]
        R.news(), R.ask()
    return not (ended(R, R.take(ds[::FEW] + [R.deal(y)])) or ended(R, R.batch())) and not R.name()


def unlisted(net, N):
    """One cheater is silent, and the other gives first receipts only. So the dealers sign their lists before one honest place has read the drop and given its receipts."""
    R = run(net, N)
    y, R.silent = R.good[-1], {R.C[1]}
    R.drop([j for j in R.all if j != y])
    ds = [R.deal(i, None, R.good) for i in R.good[:-1] for _ in range(FEW)]
    R.news(), R.ask()
    R.silent = set(R.C)
    B = R.take(ds[::FEW] + [R.deal(y)])
    return not (ended(R, B) or ended(R, R.batch())) and not R.name()


def hoarded(net, N, bare=False):
    """The cheaters send their first receipts to the dealer only, ahead of one honest place, and fall silent. So each list leaves them out.
    With bare the network first shows each place the true list and its fragments with no receipts beside them."""
    R = run(net, N)
    for turn in range(2):
        R.silent, ds, sigs = set(), [], []
        for i in R.good:
            y = [j for j in R.good if j != i][-1]
            ds.append(d := R.deal(i, [j for j in R.all if j != y], []))
            x = R.lists[d]
            strip = lambda to: [(R.K[l - 1], z["sig"]) for l in to if bare and (z := R.m[l].second(d=d, list=x["list"], sig=x["sig"], frags=x["frags"][l]))]
            got = strip([l for l in R.good if l not in (i, y)])
            R.spread(d, R.good, x), R.first[d].append((R.K[y - 1], R.m[y].receipt(**R.m[i].hand(d, y))))
            R.second[d] += got + strip([y])
            R.fetch(d, y)
            seen = lambda j: [v for v in R.first[d] if j == i or place(R.K, v[0]) not in R.C]
            sigs += [(R.K[j - 1], R.m[j].finished(h=R.h[d], list=R.list[d], first=seen(j), second=R.second[d])) for j in R.good]
        R.silent, body = set(R.C), [dict(d=d, list=R.list[d], dealer=R.h[d]["dealer"], drop=R.h[d]["drop"]) for d in ds]
        B = H("batch", len(R.log.recs), body)
        if R.put("take", body, sigs) and ended(R, B) or R.name():
            return False
        R.drop()
    return True


def served(net, N): return not hoarded(net, N, True)


def spent(net, N, how, goal="stall"):
    """The network shows one honest place a true list with a changed fragment, or a true result with no lists beside it, and then the whole message. The cheaters fall silent, and the move comes again after a drop."""
    R = run(net, N)
    c, (k, y) = R.C[0], R.good[:2]
    for _ in range(2):
        if how == "list":
            R.silent, ds = set(R.C), []
            for i in R.good:
                ds.append(d := R.deal(i, None, []))
                x, l = R.lists[d], next(j for j in R.good if j != i)
                R.m[l].second(d=d, list=x["list"], sig=x["sig"], frags={o: (v + 1, path) for o, (v, path) in x["frags"][l].items()}, outside=x["outside"])
                R.spread(d, x=x)
            ok = ended(R, R.take(ds))
        else:      # a cheater sends its list and vector to collector k only
            R.silent = set()
            B = R.batch(R.good)
            R.audit(B)
            x = R.m[c].owe(B=B, level=1)
            R.m[k].collect(B=B, level=1, frm=c, roots=x["roots"], sig=x["sig"], msg=x["msgs"][k])
            R.silent = set(R.C)
            R.level(B, 1, record=False), R.m[y].hear(B=B, level=1, r=bare(R.results[B, 1, k]))
            ok = bool(R.fix(B, 1) and [R.decode(("coin", B, "signs"))] and R.through(B, start=2) and R.use(B))
            ok or R.end(B, "abort") and R.replay(B)
        if ok or R.name():
            return goal == "end" and ok and not R.name() and not R.falls()
        R.drop()
    return goal == "stall"


def sudden(net, N, goal="stall", commit=False):
    """A dealer puts a false point for one honest place under its header. This place reads the record first, so its complaint comes before the others have read it.
    The cheaters fall silent, at once or after the commit, and the move comes again after a drop."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    for _ in range(2):
        R.silent, R.m[c].lie = set(), dict(shift={y: (0, 5)})
        ds = [R.deal(c)] + [R.deal(i) for i in R.good[:2 * R.f]]
        B, R.silent, R.m[c].lie = R.take(ds, to=[y]), set(R.C), {}
        if not R.mend(ds[0], y):
            return False
        R.news()
        if commit:
            R.silent = {y}
            if not (R.through(B) and R.end(B, "commit")):
                return False
            R.silent = set(R.C)
        [R.m[y].helped(h=x["h"], helps=[(j, m) for j in R.live() if j != y and (m := R.m[j].help(**x))]) for x in R.m[y].repeats()]
        if R.name() or ([R.decode(("link", B))] and any(("link", B) in R.m[j].mem["got"] for j in R.good) if commit else ended(R, B)):
            return goal == "end" and R.name() == {c} and not R.m[y].repeats() and ended(R, R.batch()) and not R.falls()
        R.drop()
    return goal == "stall"


def outrun(net, N, goal="stall", aided=None, tries=False):
    """As in sudden, up to the commit. This place and the cheaters then sign the finding, so a record identifies the dealer before f + 1 places have helped, and the
    cheaters fall silent. With aided a second cheater gives true help at once, or f honest places do, which pass the complaint on before the others have read the record.
    With tries all places try the link on the read commit, before more help has come."""
    R = run(net, N)
    c, y = R.C[0], R.good[0]
    R.m[c].lie = dict(shift={y: (0, 5)})
    ds, first = [R.deal(c)] + [R.deal(i) for i in R.good[:2 * R.f]], dict(cheater=R.C[1:], honest=R.good[1:R.f + 1]).get(aided, [])
    B, R.silent, R.m[c].lie = R.take(ds, to=[y] + first), set(R.C) - set(first), {}
    if not R.mend(ds[0], y):
        return False
    R.relay(), R.news()
    R.silent = {y}
    if not (R.through(B) and R.end(B, "commit")):
        return False
    R.silent, obj = set(R.C), ("link", B)
    if tries:
        R.decode(obj)
    if not R.put("identify", c, [(R.K[y - 1], R.m[y].accuse(i=c))] + [(R.K[k - 1], R.m[k].sign("identify", E, c)) for k in R.C]):
        return False
    [R.m[y].helped(h=x["h"], helps=[(j, m) for j in R.live() if j != y and (m := R.m[j].help(**x))]) for x in R.m[y].repeats()]
    R.decode(obj)
    got = [obj in R.m[j].mem["got"] for j in R.good]
    return not any(got) if goal == "stall" else all(got) and not R.m[y].repeats() and not R.falls()


def behind(net, N, goal="stall"):
    """Beside silent cheaters one honest place reads the record of a batch after the points of its first coin have come. The move comes again after a drop."""
    R = run(net, N)
    y, R.silent = R.good[-1], set(R.C)
    for _ in range(2):
        B = R.take([R.deal(i) for i in R.good], to=R.good[:-1])
        R.decode(obj := ("coin", B, "audit"), R.good[:-1]), R.news(), R.decode(obj, [y])
        [R.m[y].point(frm=k, obj=obj, msg=m) for k, q in R.m[y].lacks(obj) if k in R.live() and (m := R.m[k].again(**q))]
        if (ok := ended(R, B)) or R.name():
            return goal == "end" and ok and not R.falls()
        R.drop()
    return goal == "stall"


def overtaken(net, N, goal="stall"):
    """Beside silent cheaters all dealings reach the last place before the ciphertexts of their channels."""
    R = run(net, N, skip=[(i, N) for i in range(1, N)])
    R.silent = set(R.C)
    held = {i: R.m[i].accept(peer=N, **R.offer(i, N)) for i in R.good[:-1]}
    ds = [R.deal(i) for i in R.good[:-1] for _ in range(FEW)]
    [R.m[N].finish(peer=i, **c) for i, c in held.items()]
    R.ask()
    ok = ended(R, R.take(ds[::FEW] + [R.deal(N)])) or ended(R, R.batch())
    return not ok and not R.name() if goal == "stall" else ok and not R.falls()


def crossed(net, N, goal="stall"):
    """Beside silent cheaters each dealer deals its few. Half of the receivers get the first one before the ciphertext of the channel and the others after it, and the other half the reverse."""
    G = [j for j in range(1, N + 1) if j not in (2, 5)[:N // 3]]
    R, ds = run(net, N, skip=[(i, j) for i in G for j in G]), {}
    R.silent = set(R.C)
    for i in G:
        to = [j for j in G if j != i]
        held = {j: R.m[i].accept(peer=j, **R.offer(i, j)) for j in to}
        ds[i] = [R.deal(i, [], []) for _ in range(FEW)]
        for k, j in enumerate(to):
            early_, later = (ds[i][:1], ds[i][1:])[::1 if k < len(to) // 2 else -1]
            [R.m[j].receipt(**R.m[i].hand(d, j)) for d in early_]
            R.m[j].finish(peer=i, **held[j])
            [R.first[d].append((R.K[j - 1], R.m[j].receipt(**R.m[i].hand(d, j)))) for d in later]
        [R.spread(d) for d in ds[i]]
    R.ask()
    ok = any(ended(R, R.take([ds[i][k] for i in G])) for k in range(FEW))
    return not ok and not R.name() if goal == "stall" else ok and not R.falls()


def lagging(net, N, goal="stall"):
    """The cheaters and f + 1 honest places commit a batch, while the other f get only its records. The cheaters fall silent, the late places ask for what they lack, and the move comes again after a drop."""
    R = run(net, N)
    late = R.good[-R.f:]
    for _ in range(2):
        R.silent = set()
        B, R.silent = R.batch(R.good), set(late)
        if not (R.through(B) and R.end(B, "commit")):
            return False
        R.silent = set(R.C)
        for obj in ("coin", B, "audit"), ("audit", B), ("move", B, 0), ("move", B, 1):
            R.decode(obj, late)
            [R.m[y].point(frm=k, obj=obj, msg=m) for y in late for k, q in R.m[y].lacks(obj) if k in R.live() and (m := R.m[k].again(**q))]
            [R.m[y].audit(B=B) for y in late if obj[0] == "audit"]
        [R.decode(o) for o in (("link", B), ("z", B, 0), ("z", B, 1))]
        got = [("z", B, k) in R.m[j].mem["got"] for k in (0, 1) for j in R.good]
        if any(got) or R.name():
            return goal == "end" and all(got) and not R.falls()
        R.drop()
    return goal == "stall"


def recalled(net, N, goal="stall"):
    """A cheater sends its list and vector to one collector only. The result of this collector reaches an honest place before it has read the record, so it asks again. The cheaters fall silent, and the move comes again after a drop."""
    R = run(net, N)
    c, (k, y) = R.C[0], R.good[:2]
    for _ in range(2):
        R.silent = set()
        B = R.take([R.deal(i) for i in R.good], to=[j for j in R.all if j != y])
        sent = {j: R.m[j].owe(B=B, level=1) for j in [c] + R.good if j != y}
        carry = lambda j, l: R.m[l].collect(B=B, level=1, frm=j, roots=sent[j]["roots"], sig=sent[j]["sig"], msg=sent[j]["msgs"][l])
        [carry(j, k) for j in sent if j != k]
        R.results[B, 1, k] = R.m[k].result(B=B, level=1, senders=list(sent))
        R.m[y].hear(B=B, level=1, r=R.results[B, 1, k])
        R.silent = set(R.C)
        R.news(), R.audit(B)
        sent[y] = R.m[y].owe(B=B, level=1)
        [carry(j, l) for j in R.good for l in R.good if l not in (j, k)]
        R.results |= {(B, 1, l): R.m[l].result(B=B, level=1, senders=R.good) for l in R.good if l != k}
        answer = R.m[k].retell(frm=y, B=B, level=1, start=b"s", sig=R.m[y].sign("again", E, ("result", B, 1), None, b"s"))
        ok = bool(R.fix(B, 1, lambda j, l, r: answer if (j, l) == (y, k) else r) and [R.decode(("coin", B, "signs"))] and R.through(B, start=2) and R.use(B))
        ok or R.end(B, "abort") and R.replay(B)
        if ok or R.name():
            return goal == "end" and ok and not R.name() and not R.falls()
        R.drop()
    return goal == "stall"


def foreign(net, N):
    """A cheater's header names another epoch."""
    R = run(net, N)
    R.m[R.C[0]].lie = dict(epoch=b"other")
    B = R.take([R.deal(i) for i in mixed(R)])
    return bool(B) and (not ended(R, B) or R.falls() or R.framed())


def warped(R, c, s, change):
    """Cheater c deals, and commits to changed parts of the key of place s."""
    p = R.m[c]
    x = p.mem["dealt"][p.deal()]
    x["parts"][s] = change(x["parts"][s])
    h = x["h"]
    h["roots"][s - 1] = root(leaves(x["parts"][s]))
    h["comb"] = coefficients({l: score(R.net, weighed(p, h, p.P["mask"]), x["true"][l], p.P) for l in range(1, R.f + 2)})
    p.mem["dealt"][d := name_of(R.net, h)] = x
    p.mem["held"][d] = dict(h=h, pts=x["true"][c], key=None, padded=None, parts={l: v[c - 1] for l, v in x["parts"].items()}, paths={l: leaves(v) for l, v in x["parts"].items()})
    return R.deal(c, d=d)


def crooked(net, N):
    """One cheater commits to parts of the key of another that lie on no polynomial. The other lies as a sender and withholds its key."""
    R = run(net, N)
    s, c = R.C
    B = R.take([warped(R, c, s, lambda _: list(R.m[c].draw(N)))] + [R.deal(i) for i in R.good[:2 * R.f]])
    return bool(B) and spoiled(R, B) and bool(R.end(B, "abort")) and not R.replay(B, who=R.good)


def parted(net, found=False):
    """Ten places. Two dealers commit to one false part each, at the place of the other, for the key of a third cheater, which lies as a sender and withholds its key. Each false part is shown to two honest places only.
    With found these places have first seen two lists of vectors of that dealer, so the replay gives them no new finding."""
    R = run(net, 10, {2, 5, 8})
    s, a, b = R.C
    ds = [warped(R, c, s, lambda v, o=o: [x + int(h == o) for h, x in enumerate(v, 1)]) for c, o in ((a, b), (b, a))]
    B = R.take(ds + [R.deal(i) for i in R.good[:2 * R.f - 1]])
    if not (B and spoiled(R, B) and R.end(B, "abort")):
        return False
    for c, to in ((a, R.good[:2]), (b, R.good[2:4])) if found else ():
        x, other = R.sent[B, 1, c], [bytes(32)] * R.N
        [R.m[j].twice(frm=c, B=B, one=(1, x["roots"], x["sig"]), two=(1, other, R.m[c].sign("vectors", E, *R.m[c].tagged(B, 1), other))) for j in to]
    false = [[(o, {d: R.m[o].publish(B=B)[d]})] for o, d in zip((b, a), ds)]
    return not R.replay(B, who=R.good, more=lambda j: false[0] if j in R.good[:2] else false[1] if j in R.good[2:4] else [])


def truthful(net, N, how):
    """One cheater gives honest dealers no receipt. After the commit, and after a drop or new dealings up to the count, it complains with true parts and fragments."""
    R = run(net, N)
    c = R.C[0]
    p, ds = R.m[c], [R.deal(i, [l for l in R.all if l != c]) for i in R.good[:2 * R.f + 1]]
    B, R.silent = R.take(ds), {c}
    if not ended(R, B):
        return False
    R.drop() if how == "drop" else [R.deal(i) for i in R.good for _ in range(FEW)]
    R.silent = set()
    for d in ds:
        parts = [(j, (p.take(j, ("part", d, c, b""), m["msg"], True)[0], m["path"])) for j in R.good for m in [R.m[j].give(frm=c, d=d, owner=c, start=b"", sig=p.sign("part", E, d, c, b""))]]
        x = dict(h=R.h[d], l=c, signed=R.signed[d], parts=parts, frags=[(j, v[c]) for j, v in R.frags[d].items()], at=dict(R.list[d])[c])
        [R.m[j].help(frm=c, sig=p.sign("complaint", E, x), **x) for j in R.good]
    return R.falls() and R.framed()


def race(net, N, goal="stall", turns=5):
    """Silent cheaters and no restart. Each dealer keeps a few dealings, reads each record before one receiver does, and deals again at once. Another receiver is late each time."""
    R = run(net, N)
    R.silent = set(R.C)
    pool = {i: [R.deal(i) for _ in range(FEW)] for i in R.good}
    vouch = lambda d: [(R.K[j - 1], R.m[j].finished(h=R.h[d], list=R.list[d], first=R.first[d], second=R.second[d])) for j in R.good]
    for turn in range(turns):
        y, ds = R.good[turn % len(R.good)], [next((d for d in pool[i] if all(x[1] for x in vouch(d))), None) for i in R.good]
        rest = [j for j in R.good if j != y]
        if None in ds or not R.put("take", [dict(d=d, list=R.list[d], dealer=R.h[d]["dealer"], drop=R.h[d]["drop"]) for d in ds], [x for d in ds for x in vouch(d)], rest):
            return goal == "stall" and not R.name()
        new = {i: R.deal(i) for i in rest}
        R.news(), R.ask()
        new[y] = R.deal(y)
        pool = {i: [d for d in pool[i] if d not in ds] + [new[i]] for i in R.good}
    return goal == "end" and ended(R, R.take([pool[i][0] for i in R.good])) and not R.falls()


def hushed(net, N): return not quiet(net, N)


def bent(net, N):
    """Beside silent cheaters the network changes a Merkle path in each dealing to one place, and then hands the true message on."""
    R = run(net, N)
    R.silent, ds = set(R.C), []
    for i in R.good:
        y, d = next(j for j in R.good if j != i), R.m[i].deal()
        m = R.m[i].hand(d, y)
        R.m[y].receipt(**dict(m, paths={o: [bytes(32)] + x[1:] for o, x in m["paths"].items()}))
        ds.append(R.deal(i, d=d))
    return ended(R, R.take(ds)) and not R.falls()


def short(net, N):
    """An honest dealer has T receipts: its own, f honest ones and those of the cheaters. One cheater lies as a sender, and the cheaters publish nothing."""
    R = run(net, N)
    late = R.good[-R.f:]
    ds = [R.deal(i, [l for l in R.all if l not in late or l == i]) for i in R.good[:R.f + 1]] + [R.deal(i) for i in late]
    B = R.take(ds)
    [R.mend(d, l) for d in ds for l in late if d not in R.m[l].mem["held"]]
    return bool(B) and spoiled(R, B) and bool(R.end(B, "abort")) and not R.replay(B, who=R.good)


def hasty(net, N):
    """An audit fails, the leader holds back the finding, and a pool whose move never opens is committed."""
    R = run(net, N)
    R.m[R.C[0]].lie = dict(pieces={0, 1, 2})
    B = R.take([R.deal(i) for i in mixed(R)])
    R.m[R.C[0]].lie = {}
    return R.through(B) and bool(R.end(B, "commit")) and ("move", B, 0) not in R.m[R.good[0]].mem["got"]


def forked(net, N):
    """A sender shows a false list to one collector and a true one to the others."""
    R = run(net, N)
    c, k = R.C[0], R.good[0]
    B = R.batch(R.good)
    R.audit(B), bend(R, 1)
    x = R.m[c].owe(B=B, level=1)
    R.m[k].collect(B=B, level=1, frm=c, roots=x["roots"], sig=x["sig"], msg=x["msgs"][k])
    R.m[c].lie = {}
    R.level(B, 1)
    return bool(R.end(B, "abort")) and not R.replay(B, who=R.good)


def swapped(net, N):
    """As in forked. The network shows the result of this collector beside the true list, and all that the collector sends after it is late."""
    R = run(net, N)
    c, k = R.C[0], R.good[0]
    B = R.batch(R.good)
    R.audit(B), bend(R, 1)
    x = R.m[c].owe(B=B, level=1)
    R.m[k].collect(B=B, level=1, frm=c, roots=x["roots"], sig=x["sig"], msg=x["msgs"][k])
    R.m[c].lie = {}
    R.level(B, 1, record=False)
    r, true, R.silent = R.results[B, 1, k], R.sent[B, 1, c], {k}
    R.results[B, 1, k] = dict(r, named=[(c, true["roots"], true["sig"]) if v[0] == c else v for v in r["named"]])
    R.fix(B, 1)
    return bool(R.end(B, "abort")) and k in R.replay(B)


def both(play, *a): return [lambda net, N=N: play(net, N, *a) for N in (4, 7)]
def seven(play, *a): return [lambda net: play(net, 7, *a)]
def four(play, *a): return [lambda net: play(net, 4, *a)]


TABLE = (("key signed", "the signature on an encryption key: the key shows", both(keys, "swap")), ("key names, one ciphertext", "names in this signature and one ciphertext: the same", both(keys, "names")),
         ("ciphertext signed", "the signature on a ciphertext: a false value is decoded", both(decoded, "channel")), ("tag", "tags: the same", both(decoded, "tag")),
         ("decoding", "2f + 1 senders: the same", both(decoded, "count")), ("first message, one per sender", "the first message of a name and one for each sender: the same", both(decoded, "repeat")),
         ("message names", "the object in a name: one coin counts as another", both(renamed)), ("private", "pads on private bodies: the key shows", both(plain_run)),
         ("released", "only released bodies are sent again: the same", both(asked, "early")), ("to receiver", "private ones to their receiver: the same", both(asked, "vectors")),
         ("to owner", "parts go to their owner: the same", both(asked, "parts")),
         ("combination value", "own points give the combination: the same", both(shifted, "value")), ("weights", "weights are formed: the same", both(shifted, "weights")),
         ("combination degree", "f + 1 coefficients: the same", both(shifted, "degree")), ("combination signed", "the digest covers the combination: the same", both(shifted, "signed")),
         ("recorded header", "points under the recorded header: the same", both(shifted, "header")),
         ("points hash", "padded points meet the header: an honest place is identified", both(blamed, "off")), ("parts meet", "parts meet the header: a stall with no name", both(starved, "parts")),
         ("header signed", "the signature on a header: the same", both(starved, "unsigned")), ("first list, second list found", "the first list, and the finding on a second one: the same", both(starved, "later")),
         ("one list", "one list for a dealing: an honest place is identified", both(listed, "second")), ("list signed", "the signature on a list at a second receipt: the same", both(listed, "made")),
         ("both signed by the dealer", "the signatures on two lists of a dealer: the same", both(listed, "unsigned")), ("empty list", "no list beside receipts of all: the same", both(planted, "replay")),
         ("fragments", "fragments at the own leaf: a stall with no name", both(starved, "junk")), ("second receipts", "T second receipts: the same", both(starved, "none")),
         ("receipts beside, outside receipts", "a receipt from each place outside the list, at a second receipt and at the finding: the same", both(starved, "outside")), ("found finished", "f + 1 signers for a dealing: the same", both(starved, "none")),
         ("header with a part", "the header goes beside a part: the same", both(starved, "true")), ("list with a part", "the signed list goes beside a part: the same", both(starved, "true")),
         ("empty list, list of the dealer", "no list beside receipts of all, and its signature in a complaint: the key shows, and an honest dealer is identified", both(planted)),
         ("recorded list, list of the dealer", "the recorded list at a rebuild, and its signature: the key shows", both(lured, "key", "list")),
         ("root position", "the root for the own position: an honest dealer is identified", both(complained, "made") + seven(complained, "other")), ("own leaf", "each at its holder's leaf: the same", both(complained, "leaf")),
         ("valid leaves", "a complaint only after f + 1 valid parts and fragments: the key shows", both(lured)),
         ("start signed", "the signature on the start of a peer: a stall with no name", both(starts, "made")), ("start epoch", "it is for this epoch: the same", both(starts, "old")), ("ciphertext names", "names beside a ciphertext: the same", both(copied)),
         ("one start", "one start for a process: the same, after one restart", both(starts, "asked")), ("few starts", "a few starts for each peer: memory grows", both(starts, "own")),
         ("holders", "f + 1 holders: an honest dealer is identified", both(complained, "few")), ("failed again", "the test runs again: the same", both(complained, "true")),
         ("not the dealer", "no help from the dealer: a false value is decoded", both(helped, "dealer")), ("help tested", "help is tested: the same", seven(helped, "peer")), ("helpers", "f + 1 helpers: the same", both(helped, "few")),
         ("dealer named", "signers read the dealer in the header: the key shows", both(drawn, "named")), ("distinct dealers", "distinct dealers: the same", both(drawn, "same")),
         ("enough dealers", "m - f values in a row: the same", both(drawn, "few")), ("taken once", "a dealing is taken once: the same", both(drawn, "twice")),
         ("not identified", "no dealing of an identified party: a batch fails with no new name", both(anew, "dealer")), ("ignored", "identified parties are ignored: the same", both(anew, "result")),
         ("lists of ignored", "a result names no list of an identified party: the same", seven(anew, "named")),
         ("identify count", "f + 1 signers identify: an honest place is identified", both(alone, "identify")), ("identify ends", "this record ends open batches: a batch neither goes on nor ends", both(starved, "open")),
         ("reply count", "2f + 1 signers fix a reply: an abort with no name", both(alone, "reply")), ("abort count", "f + 1 signers abort: the same", both(alone, "abort")),
         ("commit count", "2f + 1 signers commit: a false product is committed", both(alone, "commit")), ("distinct", "distinct signers: the same", both(alone, "repeat")), ("contexts", "a context for each kind: the same", both(alone, "context")),
         ("level order, reply count", "one reply for a level, with its count: the key shows", both(split, "twice")), ("recorded reply", "the recorded reply: the same", both(split, "own")),
         ("ends once", "a batch ends once: the same", both(split, "late")), ("read abort", "keys leave on a read abort: the same", both(opened, "none")), ("own dealings", "dealings of this batch only: the same", both(opened, "other")),
         ("after commit", "links follow a read commit: the same", both(opened, "link")), ("second result", "a second result is taken: a stall with no name", both(split, "silent")),
         ("pass own results", "with the abort a party passes on the results of its own reply: the same", both(split, "silent")), ("lists beside results", "each beside the lists that it names: the same", both(split, "unseen")),
         ("goes on, pass off results", "after its abort a party goes on, and it passes on an off result: the same", both(split, "first")),
         ("second kept, pass off results, pass on", "a second result is kept, and is passed on as off and as the value of a finding: an abort with no name", both(split, "after")),
         ("two results in a replay, pass on", "the finding on two results in a replay, and finders pass on their values: the same", both(split, "third")),
         ("leaf of vector", "a vector gives its leaf: an honest place is identified", both(blamed, "loose")), ("both signed by the sender", "the signatures on two lists of vectors: the same", both(blamed, "forged")),
         ("helped sends none", "a helped place sends no vectors: the same", both(mute)),
         ("names of lists", "the level in this signature: the same", both(blamed, "levels")), ("bodies differ", "two bodies differ: the same", both(blamed, "same") + both(listed, "same")), ("signs once", "one result for a level: the same", both(blamed, "again")),
         ("result signed", "the signature on a result: the same", both(blamed, "result")), ("named lists", "a result stands beside its lists: an abort with no name", both(blamed, "junk")),
         ("vectors signed", "the signature on a list at a collector: a stall with no name", both(collected, "unsigned")), ("senders", "2f + 1 senders at a collector: the key shows, or a stall with no name", both(collected, "one") + both(collected, "few")),
         ("replay meets", "published values meet the header: an honest place is identified", both(blamed, "false")), ("sender proved", "a sender after its dealings: the same", both(blamed, "zero")),
         ("lists proved", "a collector after its lists: the same", both(blamed, "used")), ("replay on recorded replies", "vectors on the recorded replies: the same", both(blamed, "lower")),
         ("parts in a replay", "parts of keys in a replay: an abort with no name", both(blamed, "withheld")),
         ("results in a replay, pass on, pass own results", "held results in a replay, finders pass on their values, and the results of the own reply go with an abort: the same", seven(scattered)),
         ("lists in a replay, pass on, pass own results", "held lists in a replay, and the same two: the same", seven(scattered)),
         ("results in a replay, pass on, open after the abort", "held results in a replay, finders pass on their values, and an abort closes no step: the same", seven(scattered)), ("finding on a sender", "the finding on a sender in a replay: the same", both(blamed, "withheld")),
         ("key from parts", "a key from parts that misses the header names the dealer: the same", seven(crooked)),
         ("pass on", "finders pass on their values: the same, among ten places", [parted, lambda net: parted(net, True)]), ("own part", "the dealer holds a part at its own leaf: the same", both(short)),
         ("own receipt", "the dealer signs its own receipt: a stall beside silent cheaters", both(hushed)), ("own fragment", "it holds a fragment at its own leaf: the same", both(hushed)),
         ("no state in a rebuild", "a complaint reads no drop and no count of the helper: the key shows, and an honest dealer is identified", both(truthful, "drop") + four(truthful, "count")),
         ("cap waits", "a header at the count waits: a stall by delay alone", seven(race)), ("asks again, asks on a timer", "a party asks again after its next read record, and on a timer: no dealing is finished after a drop", both(early)),
         ("last drop", "a record takes dealings on the last drop: a stall with no name, after one restart and a drop", both(stale, "old") + both(stale, "old", True)),
         ("drop named", "signers read the drop in the header: the same", both(stale, "claim") + both(stale, "claim", True)),
         ("receipt drop", "a receipt tests the drop in the header: the same", both(stale, "ahead") + both(stale, "ahead", True)),
         ("drop ends dealings", "a drop ends untaken dealings: honest dealers get no receipts", both(piled, "drops")), ("header waits", "a header on a drop that is not yet read waits: no dealing is finished after a drop", both(early)), ("few dealings", "a few untaken dealings for each dealer: memory grows", both(piled, "cheater")),
         ("notes the dealer", "a party that waits notes dealer and kind only: the same", both(piled, "headers")), ("receipt kind", "the kind in a header: the same", both(piled, "kinds")),
         ("refused with no note", "no note on a header that fails on signature, epoch or kind: the same", both(piled, "notes")),
         ("answers each time", "a request is answered as often as it comes: a stall after two drops", both(tardy)), ("asks for the list", "a late signer of a receipt asks for the list: a stall after one drop", seven(unlisted)),
         ("receipts with a list", "the receipts of places outside the list go beside it: a stall, also after a drop", both(hoarded)),
         ("receipts beside", "a list is taken only beside these receipts: the same", both(hoarded, True)),
         ("name after the tests", "a signed object spends its name after all tests: the same", both(spent, "list") + both(spent, "result")),
         ("complaint again", "a complaint goes again, also after the commit: the same", both(sudden) + both(sudden, "stall", True)),
         ("again after the record", "also after a record identifies its dealer: a committed batch stalls", both(outrun)), ("until f + 1 help", "until f + 1 helpers have passed: the same", seven(outrun, "stall", "cheater") + both(outrun, "stall", "honest")),
         ("asks on a timer", "an open step asks on a timer: the same, or for dealings a stall until a drop", both(behind) + both(overtaken)),
         ("asks below a few", "it asks for dealings while it holds fewer than a few: a stall until a drop", both(crossed)),
         ("open after the commit", "a commit closes no step: a stall, also after a drop", both(lagging)),
         ("lists with an answer", "a result that is sent again goes beside its lists: a stall, also after a drop", both(recalled)),
         ("open after the count", "a step stays open after its count: a stall with no name", both(split, "silent") + both(split, "unseen")),
         ("lists by digest", "a result covers the digest of each list: an honest place is identified", both(swapped)), ("pairs only", "the signature on a list covers its pairs only: the same", both(listed, "copies")),
         ("one other list", "one other list is held and passed on: memory grows", both(piled, "lists")),
         ("no third result", "no third result of one name: the same", both(piled, "results")), ("one pair", "one pair of lists for a sender and level: the same", both(piled, "pairs")),
         ("first complaint", "the first complaint of a signer on a dealing: the same", seven(piled, "complaints")),
         ("third result tested", "a third result off the own reply draws the abort: a batch neither goes on nor ends", both(crammed) + both(crammed, "stall", True)),
         ("abort again", "the results of an abort go again: the same", both(crammed, "stall", True)),
         ("files keep untaken", "files keep dealings that no record has taken: a stall after a rejoin", both(rejoined, "stall")),
         ("list of this process", "no list on a dealing of an earlier process: an honest place is identified", both(relisted)),
         ("verdict after audits", "a verdict follows the audits: a pool that cannot run is committed", both(hasty)),
         ("after audits, verdict after audits", "the move and the verdict follow the audits: false pieces serve", both(pieces, "served")),
         ("extract zeros", "zeros are extracted: the key shows", both(plain_run)), ("f zeros", "f zeros for a column: the same", both(plain_run)), ("salt", "a salt in each leaf: the same", both(plain_run)),
         ("salt for one pair", "a salt serves one collector: the same", both(plain_run, None) + four(plain_run, {1})), ("pads", "pads under the hashes of a header: the same", both(plain_run)), ("check mask", "masks in the check: the same", both(plain_run)),
         ("makers", "pieces of f + 1 dealers: the same", four(plain_run, {1}) + seven(plain_run, {1, 2})), ("spare pieces", "opened pieces never serve: the same", both(plain_run)),
         ("header mask", "the mask of a combination: a sum of dealt values shows", both(header)), ("check", "the check: a false product is committed", both(product, "none")), ("check coin", "its coin follows the last level: the same", both(product, "coin")),
         ("signs coin", "the coin for public signs follows the secret signs: it shows first", both(signs)), ("audit", "the audit: false pieces serve", both(pieces, "all")), ("audit coin", "its coin is decoded: the same", four(pieces, "ground")))
IDLE = (("key names", "names in the signature on a key alone", both(keys, "names")), ("one ciphertext", "one ciphertext alone", both(keys, "names")),
        ("first message", "the first message alone", both(decoded, "repeat")), ("one per sender", "one for each sender alone", both(decoded, "repeat")), ("request signed", "the signature on a request", both(asked, "unsigned")),
        ("header of the dealer", "the signature on a header at a rebuild", both(bared)), ("key hash", "the hash of the own key", both(blamed, "key")), ("receipts", "T receipts before a list", both(listed, "early")),
        ("first list", "the first list alone", both(starved, "two") + both(starved, "later")), ("second list found", "the finding on a second list alone", both(starved, "later")), ("positions once", "each position once", both(starved, "twice") + both(starved, "turned")), ("recorded list", "the recorded list alone", both(lured, "key", "list")),
        ("complaint signed", "the signature on a complaint", both(complained, "place")), ("level order", "the order of levels alone", both(split, "twice")), ("first vectors", "the first list of vectors", both(twofold)),
        ("squares", "the test of squares", both(product, "square")), ("after audits", "the move after the audits alone", both(pieces, "served")),
        ("list of the dealer", "the signature on a list at a rebuild alone", both(planted) + both(lured, "key", "list")),
        ("receipt epoch, header read", "the epoch in the header of a cheater", both(foreign)), ("two lists in a replay", "the finding on two lists in a replay", both(forked)),
        ("results in a replay", "held results in a replay alone", seven(scattered)), ("lists in a replay", "held lists in a replay alone", seven(scattered) + both(forked)),
        ("pass off results", "passing on an off result alone", both(split, "first") + both(split, "after")), ("goes on", "going on after an abort alone", both(split, "first")),
        ("second kept", "keeping a second result alone", both(split, "after")), ("two results in a replay", "the finding on two results in a replay alone", both(split, "after")),
        ("asks again", "asking again after a read record alone", both(early) + seven(race)),
        ("open after the abort", "open steps after an abort alone", both(belated)),
        ("outside receipts", "the receipts outside the list at the finding alone", both(starved, "outside")),
        ("these only", "the bar on further values in a complaint", both(aired, "value") + both(aired, "fragment")))
IDLE += tuple((", ".join(x), "all but one rule of a bracket: " + ", ".join(x), plays) for x, plays in {x: plays for rules, _, plays in TABLE if "in a replay, pass" in rules for x in combinations(rules.split(", "), rules.count(","))}.items())
HONEST = both(honest) + both(quiet) + both(healed, False) + both(healed, True) + both(rejoined, "end") + both(rejoined, "end", True) + both(early, "end") + both(early, "end", "replayed") + both(race, "end") + both(lured, "end") + both(bent) + both(stripped) + both(served) + both(spent, "list", "end") + both(spent, "result", "end") + both(sudden, "end") + both(sudden, "end", True) + both(behind, "end") + both(overtaken, "end") + both(recalled, "end") + both(crossed, "end") + both(lagging, "end") + [p for how in ("value", "piece", "zero", "fragment", "vector", "withheld", "result") for p in both(named, how)] + both(outrun, "end") + seven(outrun, "end", "cheater")
HONEST += both(outrun, "end", "honest") + both(outrun, "end", None, True) + both(piecemeal) + both(crammed, "end") + both(crammed, "end", True)

RUNS = [(p, i, ()) for i, p in enumerate(HONEST)] + [(p, i, drop) for rules, _, plays in TABLE + IDLE for drop in ((), tuple(rules.split(", "))) for i, p in enumerate(plays)]


def once(k):
    """Run k, on a net of its own."""
    play, seed, drop = RUNS[k]
    net = Net3(seed, drop)
    return bool(play(net)), net.met, net.refused


if __name__ == "__main__":      # two processes make all runs, and controls() reads their results
    with Pool(2) as pool:
        done = {(id(p), i, drop): x for (p, i, drop), x in zip(RUNS, pool.map(once, range(len(RUNS)), 1))}

    def told(p):
        def play(n):
            out, n.met, n.refused = done[id(p), n.seed, n.drop]
            return out
        return play
    rows = lambda xs: [(rules, text, [told(p) for p in plays]) for rules, text, plays in xs]
    main([("Table F, with rows of Table E and rules of section 6", rows(TABLE), rows(IDLE), [told(p) for p in HONEST])], lambda seed, drop: SimpleNamespace(seed=seed, drop=tuple(drop)))
