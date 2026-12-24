"""The public side of a batch or run: its name, places, rows, chain and outputs follow from the request and the replies. Holders, the coordinator and a repair all build it."""
from types import SimpleNamespace as Box

from _robust_paper_world import *


def kid0(prof, su): return H("keygen", prof, su)
def matrix(rho): return [unit("A", rho, i) for i in range(2)]
def keyw(kid, i, s=1): return W(("key", kid, i, s))
def fam_of(item): return next(a[1] for a in atoms([((), item["y"][1] if "y" in item else item["w"])]))
def deg(f, fam): return f - len(fam[1]) if fam[0] == "low" else f
def masks(fam): return ("all",) if fam[0] == "batch" else fam      # the family of words, masks of accounts and streams of runs


class View:
    def __init__(v, prof, req, forms, pub=None):
        v.prof, v.req, v.forms, v.pub, v.f, v.kind, v.P = prof, req, forms, pub, prof["f"], req["kind"], req["prep"]
        v.name = v.g = H("name", req)
        v.fam = ("batch", v.name) if req["fam"] == ("batch",) else req["fam"]
        v.d, v.run = deg(v.f, v.fam), req["kind"] == "signing"
        v.wfam = v.fam if v.fam[0] == "batch" and not forms("no word under a batch key") else masks(v.fam)
        v.words = v.run or prof["lever"] == 3
        v.r, v.e, v.now, v.places, v.rows, v.checks, v.void, v.out, v.replies = 0, {}, [], {}, [], [], False, {}, []
        v.stages = getattr(v, v.kind)()

    def place(v, kind, name, prods=(), lin=W(), panel=None, s=1, **more):
        pl = v.places[name] = Box(kind=kind, name=name, prods=list(prods), lin=lin, panel=panel or v.P, s=s, r=v.r + 1, g=v.g, i=len(v.now), mu=W(), row=True, **more)
        v.now.append(pl)
        return pl

    def label(v, r, g): return ("word", v.name, r, g)
    def draw(v, use, i=0, s=1): return src(masks(v.fam), ("run", use, v.req["attempt"]["addr"]), i, s) if v.run else src(v.fam, (use, v.name), i, s)
    def wide(v): return v.P if v.run else v.P[:2 * v.d + 1]
    def narrow(v): return v.P if v.run else v.P[:v.d + 1]
    def open(v, name, prods=(), lin=W()): return v.place("sum", name, prods, lin, v.wide() if prods else v.narrow())

    def kept(v, name, prods, lin=W()):
        pl = v.place("sum", name, prods, lin, v.wide()); pl.mu = v.draw(("mask", name))
        return pl

    def wordof(v, pl, j): return word(v.wfam, v.label(pl.r, pl.g), pl.i, pl.panel, getattr(pl, "sigma", (1,)), j)
    def tallyword(v, c, j):
        if c.name == "join" and not v.forms("label of Join"): return word(v.wfam, v.label(1, c.g), len(v.P), v.P, (1,), j)      # the position of the first place after the notes
        return word(v.wfam, ("tally", v.name, c.name, c.g), 0, v.P, (1,), j)

    def form(v, pl, j):
        """What j sends at a place, beside its pad or word, as products and a linear part."""
        if pl.kind == "pack": return [], add(W(), *[times(w, lag(j, slot(s), tuple(map(slot, pl.sigma)))) for s, w in zip(pl.sigma, pl.wires)])
        if pl.kind == "bare": return [], pl.lin
        o = L(j, pl.s, pl.panel)
        return [(times(a, o), b) for a, b in pl.prods], times(sub(pl.lin, pl.mu), o)

    def hide(v, pl, j): return W() if pl.kind == "bare" else v.wordof(pl, j) if pl.kind == "pack" else times(v.wordof(pl, j), L(j, 1, pl.panel))

    def take(v, reply):
        v.r += 1; v.g = H("chain", v.r, v.g, [reply[pl.name] for pl in v.now]); v.replies.append(reply)
        for pl in v.now:
            e = v.e[pl.name] = reply[pl.name]
            if pl.kind == "pack": v.rows += [(s, [], sub(w, x), pl) for s, w, x in zip(pl.sigma, pl.wires, e)]
            elif pl.kind != "note" and pl.row: v.rows.append((pl.s, pl.prods, sub(sub(pl.lin, pl.mu), e), pl))
        v.now = []

    def wire(v, pl): return add(pl.mu, v.e[pl.name])

    def check(v, name):
        """All rows that no check covers. The tested forms are (slot, blind, products, linear part)."""
        rows, v.rows = v.rows, []
        c = Box(name=name, places={id(x[3]): x[3] for x in rows}.values(), tested=[], g=None)
        w, top = coins(len(rows), "rows", v.g, name), (v.f if v.run else v.d) + 2 * v.d
        blind = lambda i, s=1: v.draw(("blind", name), i, s)
        one = [(o, x) for o, x in zip(w, rows) if x[0] == 1]
        X, Y, Z = joined([x[1:3] for _, x in one], [o for o, _ in one], v.draw(("last", name)))
        c.tested = [(s, blind(0, s), [], add(W(), *[times(x[2], o) for o, x in zip(w, rows) if x[0] == s])) for s in {x[0] for x in rows} - {1}]
        if len(X) == 1 or len(v.P) > top: c.tested.append((1, blind(0), list(zip(X[:-1], Y[:-1])), times(Z, -1)))
        else:
            G = [v.kept(("level", name, m), [(mix(X, m), mix(Y, m))]) for m in range(1, 2 * len(X) - 1)]
            for pl in G: pl.row = False
            yield "round", None
            X, Y, Z = folded(X, Y, Z, [v.wire(pl) for pl in G], 99 + num(v.g) % (P - 99))
            o = v.open(("open", name), lin=X); o.row = False
            yield "round", None
            x = v.e[o.name]; c.tested += [(1, blind(0), [], sub(times(Y, x), Z)), (1, blind(1), [], sub(X, x))]
            c.places = [*c.places, *G, o]
        c.g = v.g; v.checks.append(c)
        yield "check", c

    def start(v):
        yield "check", Box(name="join", tested=[], g=v.name, places=[])
        for j in v.P if v.req["lock"] else (): v.place("note", ("lock", j), panel=(j,))

    def end(v):
        yield from v.check("last")
        if v.req["lock"]: yield "lock", None

    def keygen(v):
        """A sign a / sqrt(a^2) stands for a coefficient. Four candidates fill three places, and an opened value drops one in eight."""
        yield from v.start()
        a = [v.draw("a", i) for i in range(4)]
        sq, top = [v.open(("square", i), [(x, x)]) for i, x in enumerate(a)], [v.open(("top", i), lin=v.draw("d", i)) for i in range(4)]
        yield "round", None
        r = [root(v.e[pl.name]) for pl in sq]
        s = [times(x, inv(y or 1)) for x, y, t in zip(a, r, top) if v.e[t.name] % 8][:3]
        v.void = len(s) < 3 or None in r; s += [W()] * (3 - len(s))
        rho = v.open("rho", lin=v.draw("rho"))
        yield "round", None
        A = matrix(v.e["rho"]); v.open("t", lin=add(times(s[0], A[0]), times(s[1], A[1]), s[2]))
        yield "round", None
        v.out = dict(key=s, rho=v.e["rho"], t=v.e["t"])
        yield from v.end()

    def nonces(v):
        """Attempts with a nonce of two values, tops in all slots, a hidden mark and one product; gates; and one free part for a later batch."""
        yield from v.start()
        n, old = v.req["count"], [x["w"] for x in v.req["carried"]]
        y = [[old[k] if k < len(old) else v.draw("y", 2 * k), v.draw("y", 2 * k + 1)] for k in range(n)]
        E = v.fam[1] if v.fam[0] == "low" else ()
        lead = (v.fam, tuple(sorted(v.P[:v.d] + E))) if not E or v.forms("leaders with E") else (("all",), v.P[:v.f])
        b = [add(v.draw("b", k), W(("set", lead[0], ("lead", v.name), k, lead[1]))) for k in range(n)]      # with a value of the set of the leaders
        sq, aux = [v.open(("square", k), [(x, x)]) for k, x in enumerate(b)], [v.kept(("aux", k), [(y[k][0], v.draw("q", k))]) for k in range(n)]
        yield "round", None
        r = [root(v.e[pl.name]) for pl in sq]; v.void = None in r
        item = lambda kind, k, **w: dict(addr=(v.name, kind, k), prep=v.P, **w)
        v.out = dict(attempts=[item("attempt", k, y=y[k], aux=v.wire(aux[k]), mark=times(sub(W(const=1), times(b[k], inv(r[k] or 1))), inv(2)), top=[v.draw(("top", s), k, s) for s in range(1, v.f + 2)]) for k in range(n)],
                     gates=[item("gate", k, w=v.draw("gate", k)) for k in range(n)], parts=[item("part", 0, w=v.draw("part"))])
        yield from v.end()

    def bare(v, name, lin):
        if v.fam[0] == "low" and v.fam[1] and v.forms("words after the check"): return v.place("sum", name, lin=lin)
        return v.place("bare", name, lin=lin)

    def signing(v):
        """Top, one product with the key beside the mark, check 1, Low, check 2 and Release."""
        a, kid, T = v.req["attempt"], v.req["kid"], len(v.P)
        k = max(1, min(T - 2 * (v.f if v.forms("slots for the f of the key") else v.d), v.f + 1))
        tops = [v.place("pack", ("top", i), sigma=tuple(range(i + 1, min(i + k, v.f + 1) + 1)), wires=a["top"][i:i + k]) for i in range(0, v.f + 1, k)]
        yield "round", None
        top = [x for pl in tops for x in v.e[pl.name]]; c = v.c = unit("c", v.req["msg"], top); A = matrix(v.pub["rho"])
        v.kept("fetch", [(a["aux"], times(keyw(kid, 0), c))]); v.open("mark", lin=a["mark"])
        yield "round", None
        if v.e["mark"]:
            yield "close", None
            return (yield from v.check("audit"))
        yield from v.check(1)
        v.low = add(times(a["y"][0], A[0]), times(a["y"][1], A[1]), times(a["top"][0], -1), times(keyw(kid, 2), -c))
        v.bare("low", add(v.low, v.req["gate"].get("w") or v.req["gate"]["y"][0]))      # an attempt that stands as a gate gives a wire of its nonce
        yield "round", None
        if (v.e["low"] + v.pub["t"][1]) % 2:      # a round that stands for Band, which follows from the low part of t
            v.bare("band", v.draw("band"))
            yield "round", None
        yield from v.check(2)
        v.z = [add(y, times(keyw(kid, i), c)) for i, y in enumerate(a["y"])]
        for i, z in enumerate(v.z): v.bare(("z", i), z)
        yield "release", None
