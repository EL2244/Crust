"""Plays on the dealing for robust_lots_inputs.py: a lying coordinator beside f cheaters, on linear forms. Each gives True if the move worked."""
import functools

import numpy as np

from _inputs_kit import H, Lin
from _robust_lots import ROWS, matrix
from _robust_lots_lead import Run
from _robust_lots_party import Base, Place, Verifier, commit, sort
from _robust_lots_values import draws

C = (2, 5, 8)


def values(N, form, cap=2, **more):
    f, wy, R = {10: (3, (7400, 1720), 41900), 25: (8, (5800, 1480), 43700)}[N]
    rows = [(n, *v[:3], cap) for (n, g), v in sorted(ROWS.items(), reverse=True) if g == f]
    return dict(N=N, form=form, domain=b"toy", rows=rows, ws=(90.5, 40.5), wy=wy, ny=10, xy=1, xs=1, nc=8 * (form == "B"), xc=1 * (form == "B"), bw=13, R=R, bounds=(7, 1.12)) | more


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


def begin(net, box, form, upto, **more):
    r = Run(net, values(10, form, **more), C, terms=(0, 20))
    box.append(r)
    for name in ("deal", "spares", "plan", "test", "listing", "open", "table")[:upto]:
        getattr(r, name)()
    return r


def finish(r, at, who=None, **table):
    for name in ("test", "listing", "open")[at:]:
        getattr(r, name)(who=who)
    r.table(who=who, **table)
    for j in range(len(r.numbers)):
        if r.numbers[j] is not None:
            r.serve(j, b"m", who)


def passes(r, pk, who, **more):
    """A card on pk from these vouches and those of the cheaters."""
    out = []
    for l in who:
        p = r.p[l]
        card = dict(pk=pk, terms=p.terms, tab=p.tab if r.par["form"] == "A" else None)
        more_ = [(c, r.p[c].sign("vouch", p.lid, pk, p.terms, card["tab"])) for c in r.C]
        out.append(Verifier(r.net, r.par, r.keys).card(**card, vouches=[(l, r.vouches[l])] + more_, **more))
    return any(out)


@play
def larger(net, box, form):
    r = Run(net, values(10, form, nc=12 * (form == "B")), range(1, 6), N=16)
    box.append(r)
    r.deal(), r.spares(), r.plan(P=[1, 2, 3, 4, 5, 6, 7]), finish(r, 0)


@play
def builds(net, box, form, what):
    par = values(10, form)
    other = par | (dict(R=48312) if what == "radius" else dict(rows=[(10, 5, 5, par["rows"][0][3][::-1], 2)]))
    r = Run(net, par, C, pars=dict.fromkeys((1, 3, 4), other))
    box.append(r)
    r.deal(), r.spares(), r.plan(), finish(r, 0)


@play
def plans(net, box, form, how):
    r = begin(net, box, form, 2, **dict(few=dict(ny=14, nc=14 * (form == "B"))).get(how, {}))
    M, c, K = matrix(10, *r.par["rows"][0][1:4]), list(C), list(C) + [9]
    flat = M.copy()
    flat[:, 20:] = np.eye(5, dtype=np.int64)
    r.plan(**dict(small=dict(P=K + [1, 3, 4, 6, 7, 10], row=(3, 5, 5, M[:3], 1)), flat=dict(row=(10, 5, 5, flat, 2)), few=dict(P=K), repeat=dict(P=c * 3 + [9], K=K),
                  ghosts=dict(P=K + list(range(11, 17)), K=K), twice=dict(K=c[:1] + c), ghost=dict(K=c + [11]), outside=dict(P=c + [1, 3, 4, 6], K=K), long=dict(total=np.full(4, net.m)))[how])
    finish(r, 0)


@play
def whole(net, box, form, more):
    finish(begin(net, box, form, 3, **more), 0)


@play
def uncut(net, box):
    """An honest coordinator with fewer coins than nonces."""
    return not set(begin(net, box, "B", 7, nc=1).vouches) - set(C)


@play
def salted(net, box, form):
    r = begin(net, box, form, 0)
    r.fresh = lambda: b"s"
    r.deal(), r.spares(), r.plan(), finish(r, 0)


@play
def few(net, box, form):
    r = begin(net, box, form, 0, ny=14)
    r.deal(dealers=list(C) + [9]), r.spares(), r.plan(), finish(r, 0)


@play
def unseen(net, box, form):
    """Three honest dealers are counted whose dealings reached nobody. The coins of index 0 lie with the other four dealers of the plan."""
    r = begin(net, box, form, 0)
    rest = r.good[3:] + r.C
    r.deal(hide=r.good[:3]), r.spares(), r.plan(P=list(C) + [9] + r.good[:3], K=list(C) + [9], who=rest), finish(r, 0, rest)


@play
def deals(net, box, form, how):
    """Some honest parties echo another deal, in which the kept key lot of an honest dealer is a spare."""
    r = begin(net, box, form, 0)
    few = r.good[:1] if how == "spares" else r.good[:3]
    other = lambda s: next(x for x in iter(s.fresh, None) if sort(s.par, s.under(x), 9)["key"] != sort(s.par, s.deal_, 9)["key"])
    r.deal(salts=dict.fromkeys(few, other))
    r.ask("spares", few, tags={}) if how == "spares" else r.ask("show", few, dealer=9, round=6)
    rest = [l for l in r.all if l not in few]
    r.six, r.passing = r.ask("spares", rest, r.to("echo_deal", lambda p: p.deal_)), r.dealers
    r.plan(K=list(C) + [9], who=rest), finish(r, 0, rest)


@play
def redeal(net, box, form):
    """All parties open the spares of one deal and then echo another, which keeps a key lot that the first has shown."""
    r = begin(net, box, form, 2)
    salt = next(x for x in iter(r.fresh, None) if sort(r.par, r.under(x), 9)["key"] != r.lots[9]["key"])
    r.seen.clear()
    r.deal_ = r.under(salt)
    r.echo("echo_deal", r.front, salt=salt, dealers=r.dealers)
    r.lots = {i: sort(r.par, r.deal_, i) for i in r.dealers}
    r.spares(), r.plan(K=list(C) + [9]), finish(r, 0)


@play
def stray(net, box, form, name):
    """One cheater, who is not the requester, sends each honest party a request."""
    r = begin(net, box, form, dict(open=5, table=6, drop=7)[name])
    [r.p[l].host(2, name, dict(open=dict(tags={}), table=dict(ops=[], entries=[]), drop=dict(j=0))[name]) for l in r.good]
    if name == "drop":
        return not set(r.serve(0) or ()) - set(C)
    if name == "open":
        r.open()
        if not set(r.ten) - set(C):
            return True
    r.table()
    return not set(r.vouches) - set(C)


@play
def listed(net, box, form, how):
    """Batch 0 opens in some way, and then signs."""
    r = begin(net, box, form, 3)
    r.test(**(dict(lines=[(0, 0)]) if how == "lines" else dict(each=lambda l: dict(spins=H(l))) if how == "spins" else {}))
    zero, rest = {i: r.lay.listed(i, [0]) for i in r.P}, lambda k: r.good[k:] + r.C
    if how in ("lines", "spins"):
        finish(r, 1)
    elif how == "key lots":
        r.listing([0]), finish(r, 2)
    elif how == "beyond":
        r.listing([1, 1, 7]), finish(r, 2)
    elif how == "short salt":
        r.fresh = lambda: b"s"
        finish(r, 1)
    elif how == "short mark":
        r.entry = lambda j: (j, b"m")
        finish(r, 1)
    elif how == "table":
        r.listing([0]), finish(r, 2, numbers=[0])
    elif how == "again":
        r.listing([0]), r.open(), r.seen.clear(), r.listing([]), finish(r, 2)
    elif how == "plan":
        [(r.seen.clear(), r.plan(), r.test()) for _ in range(3)], finish(r, 1)
    elif how == "seeds":
        r.listing(), r.open(lots=zero), finish(r, 3)
    elif how == "points":
        r.listing(), r.open(), [r.ask("show", dealer=i, round=10, lots=v) for i, v in zero.items()], finish(r, 3)
    elif how == "one":
        r.listing([0], r.good[:1]), r.open(r.good[:1]), r.seen.clear(), r.listing([], rest(1)), finish(r, 2, rest(1))
    elif how == "three":
        r.listing([0], r.good[:3]), [r.ask("show", r.good[:3], dealer=i, round=10) for i in zero], r.seen.clear(), r.listing([], rest(3)), finish(r, 2, rest(3))
    elif how == "restart":
        r.listing([0], r.good[:4] + r.C), r.open(r.good[:4] + r.C), r.p[r.good[3]].restart(), r.seen.clear(), r.listing([], rest(3)), finish(r, 2, rest(3))


@play
def split(net, box, form):
    """Each of three honest parties answers the first test on a plan of its own, and all get one list."""
    r = begin(net, box, form, 2, ny=14)
    h, K = r.good[3:], list(C) + r.good[6:]
    for l, x in zip(r.good[:3], h):
        r.plan(P=list(C) + [y for y in h if y != x] + [l, x], K=K, who=[l]), r.test([l]), r.seen.pop("echo_plan")
    r.plan(P=list(C) + h, K=K, who=h + r.C), r.test(h + r.C), r.listing([1]), r.open()
    r.ten = {l: v for l, v in r.ten.items() if l in h + r.C}
    finish(r, 3, h + r.C)


@play
def side(net, box, form):
    """Three honest parties answer the first test on one side plan, and the four others sign on the main plan."""
    r = begin(net, box, form, 2, ny=14)
    K, h = list(C) + [10], r.good[3:]
    r.plan(P=h[:3] + list(C) + [1, 10], K=K, who=r.good[:3]), r.test(r.good[:3]), r.seen.pop("echo_plan")
    r.plan(P=h + list(C) + [1], K=K, who=h + r.C), r.test(h + r.C), r.listing([1], h + r.C), r.open(h + r.C)
    finish(r, 3, h + r.C)


@play
def tables(net, box, form, how):
    r = begin(net, box, form, 2, **(dict(ny=14) if how == "part" else {}))
    r.plan(**(dict(P=r.good[:5] + [8, 2, 5]) if how == "part" else {}))
    free = [x for x in range(r.lay.k) if all(i in C or a is None for i, a, _, _ in r.lay.line(2, x))]
    finish(r, 0, numbers=dict(far=[5 * r.lay.k], part=[2 * r.lay.k + free[0]] if free else [], twice=[0, 0], across=[0, None, 0])[how])


@play
def rogue(net, box, form, how):
    """The sum is set so that the key is one of the adversary."""
    r = begin(net, box, form, 2)
    own, K = draws(net.shape, net.m, "own"), list(C) + [9]
    op = lambda i: r.low({l: r.p[l].pts[i]["op"][r.lots[i]["key"]] for l in r.C} | {0: r.p[i].mine[r.lots[i]["key"]]})
    pads = lambda ops: sum(net.pad(net.m, r.sid, i, r.lots[i]["key"], x) for i, x in zip(K, ops))
    if how == "late":
        h, rest = r.good[:1], r.good[1:] + r.C
        r.plan(K=K, who=rest), r.test(rest), r.listing([], rest), r.open(rest), r.table(who=rest)
        ops, ten = r.ops, r.ten
        r.seen.clear(), r.plan(P=r.P, K=K, total=(own + pads(ops)) % net.m, who=h), r.test(h), r.listing([], h), r.open(h)
        r.ten = ten
        r.table(who=h, ops=ops, numbers=[])
    else:
        ops = [r.p[c].mine[r.lots[c]["key"]] for c in C] + dict(missing=[], false=[net.values(np.array([5]))], form=[net.values(np.array([[5]]))])[how]
        r.plan(K=K, total=(own + pads(ops)) % net.m), r.test(), r.listing(), r.open()
        r.table(ops=ops if how != "form" else [r.low({l: x["op"][u] for l, x in r.ten.items()}).reshape(1, 1) for u in range(4)])
    return passes(r, net.pk(r.rho, own), [l for l in r.vouches if l in r.good])


@play
def late(net, box, form):
    """One honest memory is read after the table. It gives the whole key if seeds were kept."""
    r = begin(net, box, form, 7)
    return r.falls(r.good[:1]) == r.nu


@play
def cards(net, box, how):
    r = begin(net, box, "B", 7)
    p = r.p[1]
    true = dict(pk=p.pk, terms=p.terms, tab=None, vouches=[(l, r.vouches[l]) for l in (1, 3, 4, 6)])
    sigs = lambda pk: [(c, r.p[c].sign("vouch", p.lid, pk, p.terms, None)) for c in C]
    if how == "form":
        return bool(Verifier(net, values(10, "A"), r.keys).card(**true))
    if how == "base":
        return bool(Base(net, r.par, r.keys).card(**true))
    if how == "domain":
        return bool(Verifier(net, r.par | dict(domain=b"other"), r.keys).card(**true))
    if how in ("repeat", "unsigned", "few"):
        pk = r.rho + b"own"
        return bool(Verifier(net, r.par, r.keys).card(pk=pk, terms=p.terms, tab=None, vouches=sigs(pk) + dict(repeat=sigs(pk)[:1], unsigned=[(1, b"x")], few=[])[how]))
    N = 16 if how == "size" else 10
    bad = range(2, 7) if how == "size" else range(2, 11)
    z = Run(net, r.par, bad, N=N, places={i: p if i == 1 else Place(net, i, r.par, i in bad) for i in range(1, N + 1)})
    z.deal(), z.spares(), z.plan(K=[2, 3, 4, 5] if N == 10 else None), z.test(), z.listing(), z.open(), z.table()
    if how == "size":
        return bool(Verifier(net, r.par, z.keys).card(pk=z.p[2].pk, terms=p.terms, tab=None, vouches=list(z.vouches.items())[:6]))
    return bool(Verifier(net, r.par, r.keys).card(pk=p.pk, terms=p.terms, tab=None, vouches=[(1, z.vouches[1])] + sigs(p.pk), lid=p.lid))
