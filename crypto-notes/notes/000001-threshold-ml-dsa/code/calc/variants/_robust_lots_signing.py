"""Plays on signing and on blame for robust_lots_inputs.py."""
from _robust_lots_lead import Lead
from _robust_lots_party import slots, weights
from _robust_lots_plays import *
from _robust_lots_values import lag


def nothing(*a): return None      # the view decides


def foretold(r, j, ops, who):
    """The coordinator names the challenge before it sends the request, and honest parties then answer it."""
    net, p, w = r.net, r.p[who[0]], r.image(j)
    mu = net.mu(p.pk, b"", b"b")
    c = net.challenge(w, mu, H("shift", H("request", p.tab, j, mu, w) if r.rule("shift names request") else None, ops), r.par["R"], r.par["bw"])[0]
    r.seen["echo"] = {}
    r.request(j, b"b", who + r.C)
    got = r.answer(j, ops, who)
    return len(got) >= r.nu and all(r.p[l].last == c for l in got)


@play
def early(net, box, how):
    """A coin shows before its request is held."""
    r = begin(net, box, "B", 1, **(dict(nc=1) if how in ("none", "own") else {}))
    kept = {i: v["c"] for i, v in r.lots.items()}
    r.spares(**(dict(coins=kept) if how == "spares" else {})), r.plan(), r.test(), r.listing(), r.open(), r.table(numbers=[0, 1, 2])
    if how == "spares":
        at = lambda i, a: len(r.lots[i]["skey"]) + kept[i].index(a)
        return foretold(r, 0, [r.low({l: v[i]["op"][at(i, a)] for l, v in r.six.items()}) for i, a in r.lay.coin(0)], r.good)
    if how in ("none", "own"):
        return foretold(r, 2, [net.values(np.full(net.short, 5))] * r.D * (how == "own"), r.good)
    if how == "other":
        r.request(0, b"a")
        return foretold(r, 1, r.coin(0, of=1), r.good)
    r.request(0, b"a", r.good[:1] + r.C)
    return foretold(r, 0, r.coin(0, r.good[:1] + r.C), r.good[1:])


@play
def twice(net, box, how):
    """A second challenge on one nonce, or a response on no nonce."""
    cm = lambda r, i, a, op: commit(net, "coin", r.sid, i, a, op)
    five, other = net.values(np.full(net.short, 5)), (1, 3, 4)
    r = begin(net, box, "B", 0)
    if how == "digests":
        sid = lambda: r.p[2].sid
        r.deal(cms=lambda l, i, v: {a: commit(net, "coin", sid(), i, a, five) if a > 12 else x for a, x in v.items()} if l in other and i == 2 else v)
        r.spares(), r.plan(P=[2, 1, 3, 4, 5, 6, 7, 8, 9, 10]), r.test(), r.listing(), r.open(), r.table()
        r.request(0, b"m")
        ops = r.coin(0)
        return nothing(r.answer(0, ops, (6, 7, 9, 10)), r.answer(0, [five] + ops[1:], other))
    r.deal(), r.spares(), r.plan(), r.test(), r.listing(), r.open()
    if how == "tables":
        r.table(numbers=[1, 2], who=r.good[:3])
        r.table(numbers=[1, 2], who=r.good[3:] + r.C, each=lambda l: dict(entries=[(u, e[1]) for u, e in enumerate(r.entries)]))
        return nothing(r.serve(0), r.serve(1))
    if how == "length":
        true = r.entry
        r.entry = lambda j: true(j) if j else (j, H("mark", np.zeros(3, np.int64)))
    r.table(**(dict(numbers=[0]) if how == "outside" else {}))
    if how == "outside":
        return nothing(r.serve(1))
    if how == "echo":
        return nothing(r.serve(0, b"a"), r.serve(0, b"b"))
    if how == "restart":
        r.serve(0, b"a", r.good[:4] + r.C), r.p[r.good[3]].restart()
        return nothing(r.serve(0, b"b", r.good[3:] + r.C))
    if how == "redo":
        r.serve(0, b"a", r.good[:4] + r.C), r.p[r.good[3]].drop(0), r.seen.pop("echo"), r.request(0, b"b", r.good[3:] + r.C)
        return nothing(r.answer(0, r.coin(0, r.good[4:] + r.C), r.good[4:]))
    if how == "hold":
        r.request(0, b"a", r.good[:3]), r.request(0, b"b", r.good[3:] + r.C)
        return nothing(r.answer(0, r.coin(0, r.good[3:] + r.C)))
    r.request(0, b"m", **(dict(w=np.zeros(3, np.int64)) if how == "length" else {}))
    ops = r.coin(0)
    r.first = r.answer(0, ops)
    lots, r.c1 = r.lay.coin(0), r.p[1].last
    more = dict(fewer=dict(ops=ops[:-1]), none=dict(ops=[]), swap=dict(ops=ops[::-1]), form=dict(ops=[ops[0].reshape(1, -1) if net.short == 1 else ops[0] + net.m] + ops[1:]), false=dict(ops=[five] + ops[1:]),
                copies=dict(ops=[five] * r.D, cms=[cm(r, i, a, five) for i, a in lots]), w=dict(ops=ops, w=(r.image(0) + 1) % (1 << 13))).get(how, dict(ops=ops))
    r.second = r.ask("answer", None, r.held(0), j=0, **more)
    if net.short > 1:
        return set(r.second) >= set(r.all) and forge(r)


def forge(r):
    """From two responses on one nonce, s1 and a signature on a message that nobody approved."""
    import _fips204 as F
    net, who, p = r.net, r.all[:r.e + 1], r.p[1]
    z = net.move(who, slots(r.nu), [r.first[l] - r.second[l] for l in who]).transpose(1, 0, 2).reshape(-1, 256)[:5]
    s1 = F.centre(F.intt(F.ntt(z) * np.array([pow(int(x), -1, F.Q) for x in F.ntt((r.c1 - p.last) % F.Q)]) % F.Q))
    ct = F.challenge(net.mu(p.pk, b"", b"never approved"), np.zeros((6, 256), np.int64))
    return net.verify(p.pk, F.sig_encode(ct, F.centre(net.times(F.sample_in_ball(ct), s1)), np.zeros((6, 256), np.int64)), b"", b"never approved")


@play
def approvals(net, box, how):
    r = begin(net, box, "B", 7)
    if how == "mark":
        r.request(0, b"m", each=lambda l: dict(w=np.full(4, l)))
        return not r.serve(0)
    j, more = (1, dict(index=0)) if how == "index" else (0, dict(mu=net.mu(r.p[1].pk, b"", b"never approved")))
    r.request(j, b"m", **more)
    got = set(r.answer(j, r.coin(j))) - set(C)
    return len(got) >= r.nu and (how == "index" or all(r.p[l].echoed[j][1] == more["mu"] for l in got))


def vanish(net, nu, at, more): return lag(tuple(x % net.m for x in list(at) + slots(nu)[:more]), tuple(range(1, 11)), net.m)[:, len(at)]


LATE = ("late show", "late ten", "late nine", "crossed", "stale", "two lots", "noise", "no fit", "no seeds", "swapped", "key late")
KEYS = ("digests", "openings", "blurred openings", "other", "blurred other")      # lies on all key lots of dealer 2: digests, shares of openings, or both so that they fit


def judged(net, how, form="B"):
    """An honest coordinator beside cheaters, on the ring at ten parties. Gives the run after its table."""
    r, rng = Lead(net, values(10, form, ny=10 if how in KEYS else 5, cap=1, xy=4 if how == "stale" else 1), C), net.rng
    good, noise = r.good, lambda: rng.integers(1, net.m, (2, 256))
    moved = lambda at, more, e: vanish(net, r.nu, at, more)[:, None, None] * e % net.m
    one, lie = 2 + int(rng.integers(6)), r.p[2].lie
    if how == "long":
        lie["lot", one] = dict(vector=lambda x, y: (x + rng.integers(0, net.m, x.shape), y))
    elif how == "body":
        lie["lot", one] = dict(body=rng.integers(0, 1 << 13, (6, 256)))
    elif how in ("moved", "quiet") + LATE:
        at = dict(moved=4, quiet=1).get(how, 5)
        off = moved(good[:at], 6 - at, noise())
        bad = range(2, 11) if how == "stale" else [one, 2 + (one - 1) % 6] if how == "two lots" else [one]
        lie.update({("lot", a): dict(points=off) for a in bad})
        r.p[5].lie.update({"swapped": {("lot", one): dict(points=off)}, "key late": {("key", 0): 1}}.get(how, {}))      # a second false dealer
        for c in C if how != "quiet" else ():
            r.p[c].mend = (bad, off[c - 1])
    elif how == "weights":
        be, e = weights(net, H([0]), 2, 5, r.nu)[1], np.zeros((2, 256), np.int64)
        (a, b, c), (u, v, w) = (x[0, :3].tolist() for x in be)
        e[0, :3] = [(b * w - c * v) % net.m, (c * u - a * w) % net.m, (a * v - b * u) % net.m]
        lie["lot", one] = dict(points=moved(good[:4], 2, e))
        for c in C:
            r.p[c].mend = ([one], lie["lot", one]["points"][c - 1])
    elif how in ("master", "coin"):
        lie[how] = 1
    elif how in KEYS:
        lie.update({"other": int(how != "digests")} | {("key", a): 1 if how == "digests" else -1 for a in range(1 + r.par["xs"]) if "other" not in how})
        if "blurred" in how:
            r.twist["spares"] = lambda l, v: v | {2: v[2] | dict(op=[(y + 1) % net.m for y in v[2]["op"]])}
    elif how == "key":
        lie["key", 0] = 1
    r.deal()
    if one in r.lots[2]["sy"] and how != "stale" or how == "key" and r.lots[2]["key"] or how == "two lots" and bad[1] in r.lots[2]["sy"]:      # the false lot fell among the spares, so the cheaters try a new session
        return judged(net, how, form)
    if how == "swapped" and one in r.lots[5]["sy"] or how == "key late" and r.lots[5]["key"]:
        return judged(net, how, form)
    for c in C:
        for a in getattr(r.p[c], "mend", [()])[0]:
            for d in (2, 5) if how == "swapped" else (2,):
                r.p[c].pts[d]["x"][a] = (r.p[c].pts[d]["x"][a] - r.p[c].mend[1]) % net.m
    if how == "quiet":
        for name in ("test", "open", "show"):
            r.twist[name] = lambda l, v: None
    if how == "caught":
        r.twist["spares"] = lambda l, v: {i: x | dict(sd=[(y + 1) % net.m for y in x["sd"]]) for i, x in v.items()}
    r.slow = dict(show=good[5:]) if how == "stale" else dict(spares=good[4:]) if "blurred" in how else {}
    r.spares()
    r.plan(**(dict(P=[2] + [l for l in r.all if l != 2]) if how in ("key",) + KEYS and 2 in r.passing else dict(P=[5] + [l for l in r.all if l != 5]) if how == "key late" else {}))
    r.swap = {2: 5, 5: 2} if how == "swapped" else {}
    r.slow = dict(test={"late": good[4:], "crossed": good[:1]}.get(how, ()), open=good[3:5] + [2] if how in ("no fit", "no seeds") else ())
    r.lost = {"late show": dict(show=good[5:]), "key late": dict(show=good[5:]), "crossed": dict(show=good[5:]), "two lots": dict(show=good[5:]), "late ten": dict(open=good[5:]),
              "late nine": dict(echo_list=good[5:6], open=good[5:]), "noise": dict(open=good[5:]), "no fit": dict(show=good[5:])}.get(how, {})
    if how in ("noise", "no fit", "no seeds"):      # some cheaters send false sums or shares of seeds on the lots of dealer 2, and none shows
        false = lambda x: dict(sd=[(y + 1) % net.m for y in x["sd"]]) if how == "no seeds" else dict(sums=rng.integers(0, net.m, 2))
        r.twist["open"] = lambda l, v: v | dict(lots=v["lots"] | {2: v["lots"][2] | false(v["lots"][2])}) if l in (C[2:] if how == "no fit" else C[1:]) else v
        r.twist["show"] = lambda l, v: None
    rival, e = vanish(net, r.nu, good[:5], 1), noise()
    if how == "crossed":      # the cheaters' shares of the test line fit the true slots, one honest party on the true polynomial and the two off it
        L = lag(tuple(x % net.m for x in slots(r.nu) + good[1:2] + good[5:]), tuple(r.all), net.m)
        add = lambda l, b, x: sum(L[l - 1, 4 + u] * (t * net.spin(off[h - 1], g) % net.m) % net.m for u, h in enumerate(good[5:]) for i, a, t, g in r.lay.line(b, x) if (i, a) == (2, one))
        r.twist["test"] = lambda l, v: [(y + add(l, *at)) % net.m for y, at in zip(v, r.lay.tests)]
    if how == "vouch":
        r.twist["table"] = lambda l, v: b"x"
    if how == "masters":
        r.twist["open"] = lambda l, v: v | dict(master={i: (x + 1) % net.m for i, x in v["master"].items()})
    if how in ("rival", "shown", "caught"):
        r.twist["test"] = lambda l, v: [(x + rival[l - 1] * e) % net.m for x in v]
    if how == "shown":
        r.twist["open"] = lambda l, v: v | dict(lots={i: x | dict(sums=sums_of(r, l, i)) for i, x in v["lots"].items()})
        for c in C:
            r.p[c].lie["shown"] = lambda v: (v + 1) % net.m
    if how == "late":
        Z = np.array([np.prod([l - x for x in slots(r.nu)]) % net.m * (l - good[0]) * (l - good[1]) % net.m for l in r.all])
        r.twist["test"] = lambda l, v: [(x + Z[l - 1] * e) % net.m for x in v]
    if how == "shares":
        r.twist["coin"] = lambda l, v: [(x + 1) % net.m for x in v]
    if how == "moved":
        r.twist["answer"] = lambda l, v: None
    r.test(), r.listing(), r.open(), r.table()
    return r


def later(r, restart=False):
    """The late requests and replies arrive."""
    [r.p[l].restart() for l in r.good[5:] if restart]
    r.lost, r.slow, r.swap = {}, {}, {}
    r.echo("echo_list", [l for l in r.all if l not in r.seen["echo_list"]], void=r.void, salt=r.salt)
    r.open()
    return r


def sums_of(r, l, i):
    from _robust_lots_party import sums
    p = r.p[l]
    return sums(r.net, p.ld, i, [(p.point(i, a) + 1) % r.net.m for a in p.lay.listed(i, p.void)], r.nu)


def spoiled(net, how): return spoils(judged(net, how))
def framed(net, how): r = judged(net, how); [r.sign(j) for j in range(min(4, len(r.numbers)))]; return bool(r.named - set(C))
def unnamed(net, how): r = judged(net, how); return (not r.numbers or spoils(r)) and not r.named
def barren(net, how): r = judged(net, how); return 2 in r.K and spoils(r) and not r.named
def ended(net, how): r = judged(net, how); return 2 in r.K and r.ended and not r.numbers and r.named == {2}
def burnt(net, how): r = judged(net, how); return not r.named and spoils(r) and r.named == {2}      # nobody is named before signing, and signing names the dealer
def stays(net, how, restart=False): r = later(judged(net, how), restart); return bool((r.named | r.doubt) - set(C))
def voided(net, how): return bool(judged(net, how).void)
def uncarded(net, how): r = judged(net, how); return not Verifier(net, r.par, r.keys).card(**r.card)
def spoils(r): return any(r.sign(j) is None for j in range(len(r.numbers)))


def walk(net, form):
    """A random walk of a lying coordinator. At each step it may split the parties on two views, repeat a step, ask for showings, and add copies of formed fields."""
    rng, box = net.rng, []
    r = begin(net, box, form, 2, ny=14, nc=14 * (form == "B"))
    cut = lambda: (lambda g, k: [g[:k] + r.C][:k] + [g[k:] + r.C])(rng.permutation(r.good).tolist(), int(rng.choice([0, 0, 0, 1, 3])))
    some = lambda n: sorted(rng.choice(n, int(rng.integers(0, n + 1)), replace=False).tolist())
    lots = lambda: {i: r.lay.listed(i, [0]) for i in r.P}
    steps = (lambda w: r.plan(P=rng.permutation(r.all).tolist()[:int(rng.choice([7, 8, 10, 10]))], who=w), lambda w: r.test(w, lines=[(0, 0)]), lambda w: r.listing(some(r.lay.nb), w), lambda w: r.open(w, lots=lots()),
             lambda w: r.table(who=w, numbers=some(r.lay.k * r.lay.nb) if rng.integers(3) == 0 else None))
    for at, do in enumerate(steps):
        for w in ([r.good[:1] + r.C] if rng.integers(8) == 0 else []) + cut():
            try:
                do(w), [r.ask("show", w, dealer=i, round=int(rng.choice([6, 10])), lots=v) for i, v in lots().items() if rng.integers(3) == 0]
            except (KeyError, IndexError, ValueError, AttributeError):
                pass
    for j in range(len(getattr(r, "numbers", []))):
        for u, w in enumerate(cut() + ([r.all] if rng.integers(9) == 0 else [])):
            r.serve(j, b"%d" % (u * int(rng.integers(2))), w)
            [r.p[l].drop(j) for l in w if rng.integers(9) == 0]
    return r.falls(), sum(hasattr(r.p[l], "pk") for l in r.good) > 0
