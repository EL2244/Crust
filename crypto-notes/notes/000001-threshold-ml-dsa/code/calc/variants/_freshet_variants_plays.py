"""Plays on Tables A to E and G for freshet_variants_inputs.py. Each gives True if the move worked."""
import functools

import numpy as np

from _freshet_variants_lead import Lead, Run, terms, values
from _freshet_variants_party import Voter, message, view_of
from _freshet_variants_values import lag

C = (2, 5)


def play(f):
    """A coordinator that lacks a reply is stuck. The view is then judged as it stands."""
    @functools.wraps(f)
    def run(net, *a):
        box = []
        try:
            out = f(net, box, *a)
        except (KeyError, TypeError, ValueError, AttributeError, IndexError):
            if not net.refused:
                raise
            out = None
        return out if out is not None else bool(box) and box[0].falls() > 0
    return run


def cheats(net): return tuple(range(2, net.N, 3))      # 2 and 5 of seven, or 2, 5 and 8 of ten
def last(net): return [l for l in range(1, net.N + 1) if l not in cheats(net)][-len(cheats(net)):]      # f honest parties


def begin(net, box, variant, t=None, C=None, lead=Run, pars={}, **more):
    r = lead(net, values(net.N, variant, **more), C or cheats(net), t, pars)
    box.append(r)
    return r


def nothing(*a): return None      # the view decides
def zero_at(net, at, where): return np.array([functools.reduce(lambda u, x: u * (y - x) % net.m, at, 1) for y in where])
def opened(r, d): return len({x["i"] for x in r.net.log if x["d"] == d} - set(r.C)) >= r.T - r.f
def counts(r, key): return len({x["c"] for x in r.net.log if x["key"] == key and x["i"] in r.good and opened(r, x["d"])})
def shows(r, form): r.read(); return r.net.fixed([form]) == 1


def supply(net, views): return dict(ny=-(-views * (len(cheats(net)) + 1) // net.N))
def spent(r): return nothing([r.vote(message(v)) for v in range(1, r.terms["views"] + 1)])


@play
def builds(net, box, how, views=4):
    """Honest parties on two forms, or on two radii."""
    variant, other = ("mixed", dict(form="ctx")) if how == "form" else (how, dict(R=48000))
    more = supply(net, views) | dict(L=views)
    return spent(begin(net, box, variant, terms(views), pars={l: values(net.N, variant, **more, **other) for l in last(net)}, **more).prepare())


@play
def changed(net, box, variant, views=4):
    """f honest parties restart under another radius."""
    r = begin(net, box, variant, terms(views), L=views, **supply(net, views)).prepare()
    for l in last(net):
        r.p[l].par = r.par | dict(R=48000)
        r.p[l].restart()
    return spent(r)


@play
def long_span(net, box, variant):
    r = begin(net, box, variant, terms(3), ny=3, L=2).prepare()
    [r.vote(message(v)) for v in (1, 2, 3)]
    return counts(r, 0) > r.par["L"]


@play
def cards(net, box):
    """A signature of the shift, read by a verifier of the base as a salt and another message."""
    r = begin(net, box, "shift", lead=Lead).prepare()
    rival = message(2, b"rival")
    M = message(1, bytes(29) + rival)
    got, o = r.sign(M), r.outsider(values(7, "base"))
    return bool(got and o and o.accept(M=rival, salt=M[:48], sig=got["sig"]))


@play
def torn(net, box, variant, stores=(7,)):
    """A fault leaves zeros for t0 or for w in the stores of some honest parties, which then restart."""
    r = begin(net, box, variant, terms(4), ny=3).prepare()
    for l in stores:
        r.torn[l] = dict(t0=[x * 0 for x in r.t0]) if variant == "four" else dict(entries=[e[:-1] + (e[-1] * 0,) for e in r.entries])
        r.p[l].disk["hold"].update(r.torn[l])
        r.p[l].restart()
    return spent(r)


@play
def framed(net, box, how):
    """One value to a polynomial: an honest receiver or coordinator names an honest party."""
    r = begin(net, box, "one", lead=Run if how == "lots" else Lead)
    rival = zero_at(net, r.good[:2], r.all)
    if how == "lots":
        noise = net.rng.integers(1, net.m, (5, 256))
        r.p[2].lie["points"] = lambda l, p: p | dict(x={a: (v + noise * (l == 7 and a > 1)) % net.m for a, v in p["x"].items()})
        r.deal(), r.spares(), r.plan(P=sorted(r.dealers, key=lambda i: i != 2)), r.open(), r.table()
        r.sign(message(1))
    elif how == "slot":
        r.deal(), r.spares()
    elif how == "spares":
        r.lost["spares"] = r.good[3:]
        r.twist["spares"] = lambda l, v: v | dict(lots={i: x | dict(sd=[(y + rival[l - 1]) % net.m for y in x["sd"]]) for i, x in v["lots"].items()})
        r.deal(), r.spares()
    else:
        e = net.rng.integers(1, net.m, (5, 256))
        r.prepare()
        r.twist["finalize"], r.lost["finalize"] = (lambda l, v: v | dict(ct=(v["ct"] + rival[l - 1] * e) % net.m)), r.good[3:]
        r.sign(message(1))
    return bool(r.named - set(C))


def opening(net, how):
    """Dealer 2 shares false openings of its key lots, or the cheaters send false shares of the openings of spare key lots. The coordinator is honest."""
    r = Lead(net, values(7, "one"), C, terms(2))
    off = lambda p: {a: (v + 1) % net.m for a, v in p["op"].items()}
    if how == "dealer":
        r.p[2].lie.update(scored=True, points=lambda l, p: p | dict(op=off(p)))
    else:
        r.twist["spares"] = lambda l, v: v | dict(lots={i: x | dict(op=[(y + l) % net.m for y in x["op"]]) for i, x in v["lots"].items()})
    r.deal()
    if how == "dealer":
        r.p[2].pts[2]["op"] = off(r.p[2].pts[2])
    r.spares(), r.plan(P=sorted(r.passing, key=lambda i: i != 2)), r.open(), r.table()
    return r


def unopened(net): r = opening(net, "dealer"); return 2 in r.passing and not r.outsider()


@play
def told(net, box, variant, how, R=42000):
    """Two groups of honest voters are told two values of a field that fixes the challenge."""
    r = begin(net, box, variant, terms(4), ny=3, R=R)
    if how == "table":
        r.deal(), r.spares(), r.plan(), r.open(), r.table(who=r.good[:r.D] + r.C)
        r.table(who=r.good[r.D:], each=lambda l: dict(entries=[e[:-1] + ((e[-1] + 1) % (1 << r.par["bw"]),) for e in r.entries]))
    elif how == "centred":      # w is free: the coordinator sends the centres of cells, so that all four scores are 0
        r.deal(), r.spares(), r.plan(), r.open(), r.images()
        r.table(entries=[(j, (0, 0), net.centred(r.par["bw"])) for j in range(4)])
    else:
        r.prepare()
    for v in (1, 2, 3, 4):
        e, M = r.entries[v - 1], message(v)
        other = dict(w=dict(w=(e[-1] + 1) % (1 << r.par["bw"])), delta=dict(delta=net.delta(b"other")), ab=dict(ab=(64, 9)), t0=dict(t0=r.t0[0] * 0), k=dict(k=v % 4)).get(how, {})
        cert = r.notarize(M)
        r.ask("finalize", None, lambda l: other if l in r.good[r.D:] else {}, M=M, **cert)


@play
def short(net, box, variant):
    r = begin(net, box, variant, terms(2))
    r.deal(), r.spares(), r.plan(), r.open(), r.images()
    r.table(entries=[r.entry(j)[:-1] + (np.zeros(3, np.int64),) for j in (0, 1)])
    return nothing(r.vote(message(1)), r.vote(message(2)))


@play
def listed(net, box):
    """The challenge lies in a list of nine that the adversary wrote before any vote."""
    r, M = begin(net, box, "shift", lead=Lead).prepare(), message(1)
    one = np.zeros((5, 256), np.int64)
    one[0, 0] = 1
    ahead = [r.challenge(M, b"", None, r.pk[0], r.entries[0], None, delta=x * one)[4] for x in range(-4, 5)]
    return bool(r.sign(M)) and any((net.log[0]["c"] == c).all() for c in ahead)


def second(r, M, phi, who=None):
    """A notarization on this polynomial under forged keys."""
    return dict(phi=phi, sigs={l: r.p[l].sign("notarize", M, r.tab, r.G("check", r.dig(M), l, r.ev(phi, l))) for l in (who or r.all)[:r.T]})


def through(r, phi, at, e): return (phi + zero_at(r.net, at, range(r.D))[:, None] * e) % r.net.m


def line(net, lists):
    """One member of each list, with multipliers on a line in their first two places."""
    for a, x in lists[0]:
        slope = lambda y: (y[1] - x[1]) * pow(int(y[0] - x[0]), -1, net.m) % net.m
        seen = {slope(y): b for b, y in lists[1] if y[0] != x[0]}
        for c, y in lists[2]:
            if y[0] != x[0] and slope(y) in seen:
                return a, seen[slope(y)], c


@play
def six(net, box, how):
    """All identity keys are forged after the preparation."""
    r, M = begin(net, box, "six", terms(7 if how == "pads" else 1), C=(6, 7) if how in ("first", "second") else None, ny=3 if how == "pads" else 1, L=8), message(1)
    mult = lambda lock, d: r.weights(lock, d)[1:3]
    groups, tries = ([5], [1, 4], [2, 3]), round(2.5 * net.m ** (1 / 3) + 0.5)      # three lists of this many digests hold about 16 triples on a line
    if how == "rows":
        off = np.zeros((1, 12, 1), np.int64)
        off[0, 3] = 1
        r.p[2].lie["points"] = lambda l, p: p | dict(lock=p["lock"] + off * (l == 1))
    r.prepare()
    if how == "first":
        Ms = line(net, [[(m, mult(0, r.dig(m))) for m in (message(1, b"%d.%d" % (u, x)) for x in range(tries))] for u in range(3)])
        [r.ask("notarize", g, M=m) for g, m in zip(groups, Ms)]
        return shows(r, r.p[1].part(r.p[1].col[0], 0, 0, r.dig(Ms[0]))[0]) if net.el == 1 else net.early_salt(r, Ms[0])
    if how == "named":
        phi = net.values(net.rng.integers(0, net.m, (r.D, 1)))
        c = r.challenge(M, r.dig(M), phi, r.pk[0], r.entries[0], None)[4]
        r.ask("finalize", None, M=M, **second(r, M, phi))
        return opened(r, r.second(r.dig(M), phi)) and all(x["c"] == c for x in net.log)
    if how == "pads":
        [r.vote(message(v)) for v in range(1, 7)]
        M = message(7)
        r.ask("finalize", [1], M=M, **r.notarize(M))
        return shows(r, net.log[-1]["z"].flat[0])
    phi = r.notarize(M)["phi"]
    if how == "second":
        pick = line(net, [[(p, mult(1, r.second(r.dig(M), p))) for p in (through(r, phi, g, e) for e in range(1, tries + 1))] for g in groups])
        [r.ask("finalize", g, M=M, **second(r, M, p)) for g, p in zip(groups, pick)]
        return shows(r, net.log[0]["z"].flat[0]) if net.el == 1 else net.early_share(r, M, pick[0], 5)
    if how == "rows":
        step = int(lag(tuple(r.dealers[:r.T]), (0,), net.m)[0, 1]) * r.weights(0, r.dig(M))[3]
        other = through(r, phi, [3, 4], step * pow(int(zero_at(net, [3, 4], [1])[0]), -1, net.m) % net.m)
        r.ask("finalize", [1, 3, 4] + r.C, M=M, **second(r, M, other))
        return opened(r, r.second(r.dig(M), other))
    if how == "split":
        r.ask("finalize", r.good[:r.D], M=M, **second(r, M, phi))
        return nothing(r.ask("finalize", r.good[r.D:], M=M, **second(r, M, through(r, phi, r.good[r.D:], 1))))
    for g in (r.good[:r.f], r.good[r.f:2 * r.f]):
        for e in range(1, 7):
            r.ask("finalize", g, M=M, **second(r, M, through(r, phi, g, e)))
            [r.p[l].restart() for l in g if how == "restart"]


def marks(r, u, who=None, **at): return [(l, x[2]) for l, x in r.ask("nullify", who, view=u, **(dict(chain=r.terms["chain"], epoch=r.terms["epoch"]) | at)).items() if x[1]]


def twins(r):
    """A second process for each key, on the one record of votes and the one store of returns."""
    out = {}
    for l, p in r.p.items():
        out[l] = q = Voter(r.net, l, r.par, p.corrupt)
        q.sk, q.vk, q.rec, q.moved = p.sk, p.vk, p.rec, p.moved
    return out


@play
def clean(net, box, how):
    """A nonce comes back, and meets a second challenge. A record is (view of the block, u, marks)."""
    two = how in ("key", "block")
    t = terms(6, span=3, block=2) if two else terms(5, block=4) if how == "sources" else terms(4, block=2)
    r = begin(net, box, "clean", t, L=t["block"])
    early = marks(r, 1, **{how: 0}) if how in ("chain", "epoch") else None
    r.prepare(**(dict(numbers=[0, 1, 2, 3, None, None]) if how == "block" else {}))
    if two:
        if how == "key":
            r.vote(message(6), records=[(5, 1, marks(r, 1))])
        [r.vote(message(v)) for v in ((4, 5) if how == "key" else (1, 2, 3))]
        return max(counts(r, 0), counts(r, 1)) > r.par["L"]
    if how == "empty":
        return nothing(r.vote(message(4), records=[(3, 3, marks(r, 3))]))
    if how in ("again", "lost"):
        m = marks(r, 1)
        r.vote(message(3), records=[(1, 1, m)]), [r.p[l].restart() for l in r.good if how == "lost"]
        return nothing(r.vote(message(4), records=[(3, 1, m)]))
    if how in ("apart", "taken"):
        m = marks(r, 1)
        [r.vote(message(v), records=[(1, 1, m)], to=v if how == "taken" else 7 - v) for v in (2, 3, 4)]
        return nothing(r.vote(message(2)), r.vote(message(4), records=[(2, 2, marks(r, 2))], to=4))
    if how == "crossed":
        cert = r.notarize(message(3), records=[(1, 1, marks(r, 1))])
        return nothing(r.vote(message(2)), r.ask("finalize", None, lambda l: dict(u=2) if l in r.good[r.D:] else {}, M=message(3), **cert))
    if how == "sources":      # three sources on one message show all rows of the first lock
        [r.notarize(message(5), records=[(4, u, marks(r, u))]) for u in (1, 2, 3)]
        return shows(r, r.p[1].part(r.p[1].col[0], 4, 0, r.dig(message(5), 4))[0])
    if how == "none":
        cert = r.notarize(message(2))
        return nothing(r.vote(message(1)), r.ask("finalize", None, lambda l: dict(u=1) if l in r.good[r.f:] else {}, M=message(2), **cert))
    if how in ("lower", "bare", "left"):      # all mark view 2; then its floor is set lower, or each process ends between the two writes, on a floor over views or over epochs
        m = marks(r, 2)
        [r.p[l].close(1) if how == "left" else (r.p[l].prune(2, how == "bare"), how == "lower" and r.p[l].prune(1)) for l in r.good]
        if how == "left":      # the holdings are erased, so a new session serves the epoch
            r = box[0] = Run(net, r.par, r.C, t, places=r.p).prepare()
        return nothing(r.vote(message(2)), r.vote(message(3), records=[(2, 2, m)]))
    if how == "older":      # all mark view 1, leave this epoch and then an older one, and join a new session for this one
        m = marks(r, 1)
        [r.p[l].close() for l in r.good]
        [(r.p[l].begin(r.keys, t | dict(epoch=0)), r.p[l].close()) for l in r.good]
        r = box[0] = Run(net, r.par, r.C, t, places=r.p).prepare()
        return nothing(r.vote(message(1)), r.vote(message(3), records=[(1, 1, m)]))
    if how == "anew":      # f + 1 honest parties mark view 1, and one of them leaves the epoch, joins a new session for it and is asked for V1
        m = marks(r, 1, r.good[:r.D] + r.C)
        r.p[r.good[0]].close()
        r = box[0] = Run(net, r.par, r.C, t, places=r.p).prepare()
        cert = r.notarize(message(1), r.good[:1] + r.good[r.D:] + r.C)
        return nothing(cert and r.ask("finalize", M=message(1), **cert), r.vote(message(3), records=[(1, 1, m)]))
    if how == "closed":      # f + 1 honest parties vote in view 1, and one of them then leaves the epoch
        r.vote(message(1), r.good[:r.D] + r.C), r.p[r.good[0]].close()
        return nothing(r.vote(message(3), records=[(1, 1, marks(r, 1))]))
    early = marks(r, 1) if how in ("after", "forgot") else marks(r, 2) if how == "view" else early
    [r.p[l].restart() for l in r.good if how == "forgot"]
    r.vote(message(1)), [r.p[l].prune(1) for l in r.good if how == "floor"]
    own = marks(r, 1, r.C)
    if how == "named":      # processes for the next epoch are asked to mark a view of this one
        early = marks(Run(net, r.par, r.C, t | dict(epoch=2), places=twins(r)), 1, epoch=1)
    plain = lambda: [(l, x[2]) for l, x in r.ask("nullify", chain=1, epoch=1, view=1).items()] if net.simplex else list(r.ask("at_will", kind="plain nullify", body=r.null(t, 1)).items())
    m = early or dict(kind=plain, few=lambda: own, twice=lambda: (own * r.T)[:r.T],
                      false=lambda: own + [(l, bytes(32)) for l in r.good[:r.D]]).get(how, lambda: marks(r, 1))()
    return nothing(r.vote(message(3), records=[(1, 1, m)]))


@play
def ended(net, box):
    """A party marks view 1, leaves the epoch and joins a new session for it. Voters keep the rules of Simplex: no V3 beside a nullify vote in the record."""
    t, M, net.simplex = terms(4, block=2), message(1), True
    r = begin(net, box, "clean", t, L=2, lead=Lead).prepare()
    a, b, c, *_ = r.good
    items = r.ask("nullify", [a], chain=1, epoch=1, view=1)
    r.p[a].close()
    r = box[0] = Lead(net, r.par, r.C, t, places=r.p).prepare()
    cert = r.notarize(M, r.good[1:4] + r.C)
    items |= r.ask("nullify", [b, c] + r.C, chain=1, epoch=1, view=1)
    got = r.assemble(M, cert, r.ask("finalize", M=M, **cert))
    o = r.outsider()
    return bool(got and o.accept(M=M, **got) and o.nullification(view=1, items=list(items.values())))


@play
def twice(net, box):
    """One party casts V1, leaves the epoch, restarts after both writes and is asked for V1 on a second block. f others vote on each block. Voters keep the rules of Simplex."""
    net.simplex = True
    r = begin(net, box, "clean", terms(4, block=2), L=2).prepare()
    a, one, two, M, N = r.good[0], r.good[1:r.D], r.good[r.D:], message(1, b"x"), message(1, b"y")
    cert = r.notarize(M, [a] + one + r.C)
    r.p[a].close(2)
    other = r.notarize(N, [a] + two + r.C)
    return nothing(r.ask("finalize", one, M=M, **cert), other and r.ask("finalize", two, M=N, **other))


@play
def carried(net, box, how):
    """A true return from view 1 to view 3, and a session of the next epoch on the same store."""
    t = terms(4, block=2)
    r = begin(net, box, "clean", t, L=2).prepare()
    r.vote(message(3), records=[(1, 1, marks(r, 1))])
    u = box[0] = Run(net, r.par, r.C, t | dict(epoch=2), places=twins(r)).prepare()
    if how == "barred":
        return u.notarize(message(4, epoch=2), records=[(3, 1, marks(u, 1))]) is None
    return nothing(u.vote(message(1, epoch=2)), u.vote(message(3, epoch=2)))


def walk(net, variant):
    """Sixty random moves of an adversary that is the network and the application. For six polynomials it holds all identity keys."""
    rng = net.rng
    r = Run(net, values(7, variant), C, terms(4, block=2) if variant == "clean" else terms(2)).prepare()
    some, got, phis, line = lambda: [l for l in r.good if rng.integers(6)] + r.C, {}, {}, []
    for _ in range(60):
        move, v = int(rng.integers(5)), int(rng.integers(1, r.terms["views"] + 1))
        M = message(v, b"a" if rng.integers(8) else b"b")
        if move == 0:
            r.p[r.good[rng.integers(5)]].restart()
        elif variant == "six" and move > 1 and M in phis:
            who = rng.permutation(r.good)[:2].tolist()
            r.ask("finalize", who if move > 2 else some(), M=M, **second(r, M, through(r, phis[M], who, int(rng.integers(1, 99))) if move > 2 else phis[M]))
        elif variant == "six" or move == 1 and (v > 2 or rng.integers(5) == 0) or move == 4 and v > 2:
            cert = r.notarize(M, some(), lambda l: dict(records=line[int(rng.integers(9) == 0):]))
            phis.update({M: cert["phi"]} if cert else {})
            cert and variant == "clean" and r.ask("finalize", some(), M=M, **cert)
        elif move == 2:
            v = 1 + v % 2 if rng.integers(8) else v
            got.setdefault(v, {}).update(marks(r, v, some()))
        else:
            v = 1 + v % 2
            line = [(int(rng.integers(1, 4)), v, list(got.get(v, {}).items()))] + line[:int(rng.integers(2))]
    return r.falls() > 0, len({x["d"] for x in net.log if opened(r, x["d"]) and (variant == "six" or view_of(x["M"]) > 2)})


@play
def unlocked(net, box):
    """A finalize vote with a share on a mixed notarization, beside a polynomial that nobody tests."""
    r, M = begin(net, box, "mixed").prepare(), message(1)
    votes = r.ask("notarize", M=M)
    phi = r.unlock(votes, "check", r.dig(M))[0]
    r.ask("finalize", r.good[:r.D], M=M, phi=phi, sigs={l: v["sig"] for l, v in votes.items()})
    return nothing(r.ask("finalize", r.good[r.D:], M=M, phi=phi + 1, sigs={}, items=[(l, 1, v["sig"], v["chk"], M) for l, v in votes.items()]))
