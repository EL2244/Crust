"""What all parties form from profile and request: sources with their deals, places by rounds, rows and outputs.

A number of a dealer is an owned residue that is not 7 modulo 8, in place of bits among larger preimages, and a tie is a row. So the link is not run.
The ring q2 stands for residues modulo q', and is the same field as q.
"""
from _dealt_inputs_keys import forms, maker, subtract, the_set
from _dealt_inputs_values import P, Wedge

RINGS = ("q", "q2")


def root(x): return pow(x, (P + 1) // 4, P)


class Plan:
    def __init__(s, net, pr, req):
        s.net, s.pr, s.f, s.g = net, pr, pr["f"], req["g"]
        s.preps, s.targets = tuple(sorted(set(req["preps"]))), tuple(sorted(set(req["preps"] + req["outs"])))
        s.M, s.prog, s.carried = len(s.preps), req["prog"], [tuple(c) for c in req["carried"]]
        s.drawn, s.owned, s.places, s.rows, s.out, s.units, s.uses_set = {r: [] for r in RINGS}, {}, {}, [], {}, {}, False
        s.tested = s.targets if forms(net, "outsider in the form") else s.preps
        s.wait = 5 if forms(net, "waits") else 2
        getattr(s, s.prog["kind"])()
        s.r0 = max(list(s.places) + [4])
        n = len({y for row in s.rows for _, _, y in row[0]}) + 2
        s.counts = [2, 2] if n <= 4 and s.prog.get("two levels") else [n] if n <= 4 else [2, 4] if n <= 8 else [4, 4]
        if not forms(net, "two blocks"):
            s.counts = s.counts + [1]
        s.counts = s.counts if pr["levels"] else []
        for name in ["x0", "y0"] + ["lm.%d.%d" % (l, m) for l, b in enumerate(s.counts) for m in range(1, 2 * b - 1)]:
            s.draw(name)
        s.rings = [r for r in RINGS if s.drawn[r] or any(k[1] == r for k in s.owned)]
        for r in s.rings:
            s.draw("by." + r, r)
        s.outs = s.M - s.f + (0 if forms(net, "number of outputs") else s.f)
        s.width = len(s.wedge(s.preps[0], 0, True).polys)
        s.nd = {r: -(-len(s.drawn[r]) // (s.width * s.outs)) for r in RINGS}
        s.last = s.r0 + len(s.counts)

    def draw(s, name, ring="q"):
        s.drawn[ring].append(name)
        return name

    def own(s, p, name, ring="q"):
        s.owned.setdefault((p, ring), []).append(name)
        return name

    def wedge(s, p, t, drawn):
        """Past the bound on g the dealing has no sharing of degree f. It then runs at the degree M - g, where nothing is listed."""
        rec, U = tuple(j for j in s.targets if j != p), subtract(s.pr, s.targets, p, t if drawn else s.targets.index(p) + 1)
        return Wedge(rec, U if len(U) >= s.g - 2 else rec[:s.g - 2], s.g - 1)

    def deals(s, p, ring): return [(t, t < s.nd[ring]) for t in range(s.nd[ring] - (-len(s.owned.get((p, ring), ())) // s.width))]

    def sources(s):
        """Name, ring, owner, and the parts (dealer, deal, coordinate, factor) that it sums."""
        for ring in s.rings:
            for k, name in enumerate(s.drawn[ring]):
                t, c, o = k // (s.width * s.outs), k // s.outs % s.width, k % s.outs
                yield name, ring, None, [(p, t, c, pow(p + 1, o, P)) for p in s.preps]
        for (p, ring), names in sorted(s.owned.items()):
            for k, name in enumerate(names):
                yield name, ring, p, [(p, s.nd[ring] + k // s.width, k % s.width, 1)]

    def reads(s, j, src): return any(j != p and (w := s.wedge(p, t, src[2] is None)).reads(j, w.polys[c]) for p, t, c, _ in src[3])
    def panel(s, i, n): return tuple(sorted(s.preps[(i + k) % s.M] for k in range(min(n, s.M))))
    def wide(s): return 2 * s.f + 1 if forms(s.net, "wide panel") else 2 * s.f

    def place(s, r, kind, name, who, form=None, mask=None, to=None):
        """A form is a function of the public values that gives products (factor, wire, wire) and terms (factor, wire)."""
        s.places.setdefault(r, []).append(dict(kind=kind, name=name, who=who, form=form, mask=mask, to=to))
        if kind in ("kept", "open") and forms(s.net, "rows of %s places" % kind):
            s.rows.append(([(1, 0, y) for _, _, y in form(None)[0]], form, mask, name))

    def key(s):
        for p in s.preps:
            s.own(p, "K%d" % p)
            for ring in RINGS:
                s.place(2, "input", "piece.%s.%d" % (ring, p), p, mask=s.own(p, "pm.%s.%d" % (ring, p), ring))
        s.draw("a"), s.draw("d"), s.draw("rho")
        half = pow(2, -1, P)
        bit = lambda v: half * pow(root(v["sq"]), -1, P) if v and v["sq"] else 1
        s.lin = dict(s1=lambda v: ([(1, "piece.q.%d" % p) for p in s.preps], 0), s2=lambda v: ([(1, "d"), (bit(v), "a")], half), s3=lambda v: ([(1, "piece.q2.%d" % p) for p in s.preps], 0))
        s.place(s.wait, "open", "sq", s.panel(0, s.wide()), lambda v: ([(1, "a", "a")], []))
        s.place(s.wait + 1, "open", "rho", s.panel(1, s.f + 1), lambda v: ([], [(1, "rho")]))
        s.place(s.wait + 2, "open", "t", s.panel(2, s.f + 1), lambda v: ([], [(v["rho"] if v else 1, "s1"), (1, "s2")]))
        for p in s.preps:
            s.place(s.wait + 1, "kept", "sig%d" % p, s.panel(p, s.wide()), lambda v, p=p: ([(1, "K%d" % p, "s2")], []), s.draw("sm%d" % p))
        s.test = lambda v: "sq" not in v or root(v["sq"]) ** 2 % P == v["sq"] != 0

    def item(s):
        """New items with numbers of f + 1 dealers, or of f dealers and a set, and one attempt on each new or carried item."""
        n, mode, f = s.prog["n"], s.prog["mode"], s.f
        s.uses_set, s.lin, s.test = mode == "set", {}, lambda v: True
        s.dealers = the_set(s.pr) if s.uses_set else s.preps[:f + 1 if forms(s.net, "senders") else f]
        s.maker = maker(s.pr, s.preps)
        for p in s.dealers:
            s.units[p] = [s.own(p, "unit.%d.%d" % (p, k)) for k in range(n + s.pr["spares"] if n else 0)]
            if n:
                s.place(1, "note", "skip.%d" % p, p)
        for p in s.preps[:f + 1]:
            s.place(1, "input", "in.%d" % p, p, mask=s.own(p, "im.%d" % p))
            s.own(p, "u.%d" % p)
        one = lambda rule, name, i: name + ".%d" % (i if forms(s.net, rule) else 0)
        for i in range(n):
            nums, x = ["b.%d.%d" % (p, i) for p in s.dealers], "x.%d" % i
            s.place(2, "sum", "J.%d" % i, s.preps, ("entry", i, -1))
            s.place(2, "kept", "top.%d" % i, s.panel(i, s.wide()), lambda v, a=nums: ([(1, a[0], a[-1])], []), s.draw("tm.%d" % i))
            if mode == "note":
                for p in s.dealers:
                    mu = one("one mask for a note", "mu.%d" % p, i)
                    if mu not in s.owned[p, "q"]:
                        s.own(p, mu)
                    s.place(2, "note", "note.%d.%d" % (p, i), p, ("less", "b.%d.%d" % (p, i), mu))
                    s.tie("tie of a note", lambda v, p=p, i=i, mu=mu: ([], [(1, "b.%d.%d" % (p, i)), (-1, mu)]), "note.%d.%d" % (p, i))
                s.lin[x] = lambda v, i=i: ([(1, one("one mask for a note", "mu.%d" % p, i)) for p in s.dealers], sum(v["note.%d.%d" % (p, i)] for p in s.dealers))
            else:
                r, who = one("one mask for a sum", "r", i), tuple(sorted(set(s.dealers + ((s.maker,) if s.uses_set else ()))))
                if r not in s.drawn["q"]:
                    s.draw(r)
                s.place(s.wait, "sum", "d.%d" % i, who, ("number", i, 1), r)
                s.tie("tie of a sum", lambda v, a=nums, r=r, i=i: ([], [(1, b) for b in a] + [(1, "set.%d" % i)] * s.uses_set + [(-1, r)]), "d.%d" % i)
                s.lin[x] = lambda v, r=r, i=i: ([(1, r)], v["d.%d" % i])
            if s.uses_set:
                s.place(4 if forms(s.net, "sets from round four") else 2, "kept", "st.%d" % i, s.panel(i + 1, s.wide()), lambda v, i=i, a=nums: ([(1, "set.%d" % i, a[0])], []), s.draw("stm.%d" % i))
            s.out[i, "x"], s.out[i, "own"] = x, nums[-1]
        s.place(max(s.wait, 3), "open", "g", s.panel(0, f + 1), lambda v: ([], [(1, "in.%d" % p) for p in s.preps[:f + 1]] + [(1, "top.0")] * bool(n)))
        if s.prog.get("square", 1):
            s.place(s.wait, "open", "sq", s.panel(1, s.wide()), lambda v: ([(1, "a", "a")], []))
            s.draw("a")
        for k, c in enumerate(s.carried):
            s.place(2, "kept", "mix.%d" % k, s.panel(k, s.wide()), lambda v, k=k: ([(1, "w.%d" % k, "car.%d" % k)], []), s.draw("mm.%d" % k))
            s.draw("w.%d" % k)
        s.attempts = ["x.%d" % i for i in range(n)] + ["car.%d" % k for k in range(len(s.carried))]
        for a, x in enumerate(s.attempts if s.prog.get("tags") else ()):
            for v in s.preps:
                z = one("one mask for a tag", "z.%d" % v, a)
                if z not in s.drawn["q"]:
                    s.draw(z)
                s.place(2 if x[0] == "c" else s.wait + 1, "loose", "tag.%d.%d" % (v, a), s.panel(v, s.wide()), lambda w, v=v, x=x: ([(1, "K%d" % v, x)], []), z, v)

    def tie(s, rule, form, reply):
        if forms(s.net, rule):
            s.rows.append(([], form, None, reply))

    def number(s, p, i, skips):
        """The unit that serves as number i of dealer p."""
        n = s.prog["n"]
        spare = [k for k in range(n, n + s.pr["spares"]) if k not in skips]
        low = [k for k in skips if k < n]
        k = i if i not in skips else spare[low.index(i)] if low.index(i) < len(spare) else None
        return None if k is None else s.units[p][k]
