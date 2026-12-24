"""The small program of the toy and its cheaters."""
import random

from _names_batch_judge import *


def program(s):
    f, prep = s.f, s.prep
    dealers, senders = prep[:f + 2], prep[-f - 1:]
    s.start_link(sorted({*dealers, *senders[:f]}))
    lines = [(t, n) for t in s.slots for n in range(1 + (s.kappa == 1))]
    xi = {(d, x): s.draw(("xi", d, x), F, "small", 1, (d,))[0] for d in dealers for x in lines}
    V = {k: s.number(k[0], ("V", *k), lambda w=w: (lambda v: v + p * (v < 3))(s.known(w))) for k, w in xi.items()}
    s.ties += [(xi[k], [V[k]], None) for k in xi]
    G = {(l, i): Box(v=(b := s.draw(("gate", l, i), K, "small", 3, (l,))), x=[s.known(w) for w in b] if s.j == l else None, w=(1, 2, 4), owner=l) for l in senders[:f] for i in range(2)}
    mu = s.draw("mu", F, "small", 2)
    add = s.sum(("sum",), 2, senders, lambda i: sum(w * b for w, b in zip(G[s.j, i].w, G[s.j, i].x)) if (s.j, i) in G else 0, mu)
    a, b = s.draw("a", F, "small", s.kappa), s.draw("b", F, "small", s.kappa)
    square = s.gate("open", F, "small", ("square",), [{t: ([(a[t - 1].to(t), a[t - 1].to(t))], W(F, t))} for t in s.slots])
    old = [W(F, 1, 0, {c: 1}) for c in s.req["carried"]]
    diff = s.gate("open", F, "small", ("difference",), [{1: ([], w - xi[dealers[0], lines[-1]] - xi[dealers[1], lines[-1]] - xi[dealers[2], lines[-1]])} for w in old], pack=False) if old else None
    yield
    s.ties += [(mu[i] + add.e[i], [G[l, i] for l in senders[:f]], (add, i)) for i in range(2)]
    s.void = any(pow(e, (p - 1) // 2, p) > 1 for e in square.e)      # a public test voids the outputs, and the batch runs on to its check
    if s.void and s.j > 0 and "run on" in s.drop: raise Stop("public test")
    fixed = [s.make([W(K, t, 0, {("set", s.rid, ("set", t, n), prep[:f], diff.e[0] if old else 0, i): 1}) for i in range(10)]) for t, n in lines]
    first = V[dealers[0], lines[0]]
    own = s.input(dealers[0], ("own",), K, "small", 1, lambda mask: [first.x[0] & first.x[1]])
    r = s.draw("r", K, "small", 6 * s.kappa)
    ands = s.gate("kept", K, "small", ("and",), [{t: ([(r[6 * t - 6 + 2 * i].to(t), r[6 * t - 5 + 2 * i].to(t))], W(K, t))} for t in s.slots for i in range(3)])
    prod = s.gate("kept", F, "small", ("product",), [{t: ([(a[t - 1].to(t), b[t - 1].to(t)), (b[t - 1].to(t), b[t - 1].to(t))], a[t - 1].to(t))} for t in s.slots])

    def adder(k, X, Y):
        c, out = [W(K, t) for t, _ in lines], [[] for _ in lines]
        for i in range(len(X[0])):
            y = [v[i] if i < len(v) else W(K, t) for v, (t, _) in zip(Y, lines)]
            g = s.gate("kept", K, "small", ("add", k, i), [{t: ([(x[i] + e, z + e)], e)} for x, z, e, (t, _) in zip(X, y, c, lines)])
            for o, x, z, e in zip(out, X, y, c): o.append(x[i] + z + e)
            yield
            c = g.v
        s.out["sum", k] = [o + [e] for o, e in zip(out, c)]

    def circuit():
        yield from adder(1, *[[[w.to(t) for w in V[d, (t, n)].v] for t, n in lines] for d in dealers[:2]])
        s.claim(dealers[0], K, [(first.v[0], first.v[1])], own.v[0])
        yield from adder(2, s.out["sum", 1], fixed)
        s.out["top"] = s.gate("open", K, "small", ("top",), [{t: ([], o[10])} for o, (t, _) in zip(s.out["sum", 2], lines)])
        yield
    yield from par(circuit(), s.link())
    x = [xi[d, lines[0]] for d in dealers] + [W(F)]
    s.out |= dict(carry=[x[0] + x[2] + x[3], x[1] + x[2] + x[3].times(2)], xi=x, V=V, fixed=fixed, lines=lines, gate=[(mu[i] + add.e[i], [G[l, i] for l in senders[:f]]) for i in range(2)],
                  tied=[(xi[k], V[k]) for k in xi], prod=(a, b, prod.v), ands=(r, ands.v), dealers=dealers, square=square, diff=diff, own=(first.v[0], first.v[1], own.v[0]))


def true_outputs(keys, pub):
    o, val = pub.out, keys.value
    num = lambda ws, w=None: sum(val(x) * c for x, c in zip(ws, w or [2**i for i in range(len(ws))]))
    a, b, c = ([val(x) for x in v] for v in o["prod"]); r, t = ([val(x) for x in v] for v in o["ands"])
    return (all(num(T) == num(o["V"][o["dealers"][0], x].v) + num(o["V"][o["dealers"][1], x].v) + num(z) and val(T[10]) == e for T, x, z, e in zip(o["sum", 2], o["lines"], o["fixed"], o["top"].e))
            and all((num(V.v) - val(x)) % p == 0 for x, V in o["tied"]) and all(val(m) == sum(num(g.v) for g in gs) for m, gs in o["gate"])
            and all(z == (x * y + y * y + x) % p for x, y, z in zip(a, b, c)) and t == [x & y for x, y in zip(r[0::2], r[1::2])]
            and o["square"].e == [x * x % p for x in a] and (not o["diff"] or o["diff"].e == [val(x[1][1]) for x in o["diff"].forms]) and val(o["own"][0]) & val(o["own"][1]) == val(o["own"][2]))


AT = {"gate": lambda n: n[:2] == ("add", 2) and n[2] == 4 or n == ("pack", 16, K), "open": lambda n: n == ("top",) or n == ("pack", 23, K), "product": lambda n: n == ("product",) or n == ("pack", 2, F),
      "square": lambda n: n == ("square",) or n == ("pack", 1, F), "difference": lambda n: n == ("difference",), "first coin": lambda n: n == ("coin", 1), "second coin": lambda n: n == ("coin", 2),
      "first level": lambda n: n == ("level", K, 0), "later level": lambda n: n == ("level", K, 2), "level of residues": lambda n: n == ("level", F, 0), "Open": lambda n: n[0] == "open",
      "own claim": lambda n: n == ("own",), "bits of a tie": lambda n: n[0] == "V", "bits with a fitted note": lambda n: n[0] == "V", "number N": lambda n: n[0] == "N", "quotient": lambda n: n[0] == "k",
      "note": lambda n: n[0] == "e", "tree": lambda n: n[0] == "tree", "exact sum": lambda n: n == ("sum",), "Join": lambda n: n == "join", "check": lambda n: n == "check",
      "reveal": lambda n: n[0] == "reveal", "lock": lambda n: n == "lock", "silence": lambda n: n in ("join", "check", "lock", ("sum",), ("pack", 9, K), ("add", 1, 7)), "form": lambda n: True}
SPOTS = {"sum": lambda n: n == ("sum",), "gate": lambda n: n in (("pack", 3, K), ("add", 1, 2)), "note": AT["note"], "note of the lock": lambda n: n[0] == "lock", "tree": AT["tree"], "Join": AT["Join"], "check": AT["check"],
         "reveal": AT["reveal"], "lock": AT["lock"]}      # where a malformed message goes


class Cheaters:
    """All corrupt parties as one. 'lies' maps a party to its kind of lie. In a dispute they see the honest answers first."""
    spots, lie = tuple(SPOTS), None
    def __init__(s, keys, C, lies, mode, seed): s.keys, s.C, s.lies, s.mode, s.rng, s.fired, s.delta, s.spot = keys, C, lies, mode, random.Random(seed), set(), {}, {}
    def pick(s): return "keep" if s.mode.startswith("no ") else s.mode if s.mode != "mix" else s.rng.choice(("keep", "divert", "divert", "keep", "true", "noise") + ("silent", "reshape") * (s.rng.random() < 0.1))
    def some(s, fam, kind): return (1 if kind == "small" else EMB[s.rng.randrange(1, 16)] if kind == "point" else s.rng.randrange(1, 2**60)) if fam is K else s.rng.randrange(1, p) << 10 * s.rng.randrange(6) * (kind == "whole")
    def rush(s, use, sent): pass

    def hook(s, j, name, x):
        kind, P = s.lies.get(j), s.party[j]
        if kind == "bits with a fitted note" and name == ("e", j) and j in s.fired:
            c = next(c for n, c in P.dealers[j].sets if n.name == s.delta[j][0])
            return [(e - (c >> 10 * t & 1023) * s.delta[j][1]) % p for t, e in enumerate(x)]
        if not kind or j in s.fired or not AT[kind](name) or kind in ("silence", "reveal") and s.rng.random() < 0.5: return x
        if kind == "form" and not SPOTS[s.spot.setdefault(j, s.rng.choice(s.spots))](name): return x
        s.fired.add(j)
        if kind == "silence": return None
        if kind == "form": return s.malformed(name, x)
        if kind == "lock": return H(x)
        if kind == "reveal": return ([x[0][0] ^ 1] + x[0][1:], x[1])
        i = s.rng.randrange(len(x)); x = list(x)
        fam, vk = ((K, F)[i], "whole") if name in ("join", "check") else (name[2], "point") if name[0] == "pack" else (F, "small") if name[0] == "e" else (P.places[name].fam, P.places[name].vkind)
        s.delta[j] = (name, (1 - 2 * x[i]) << i if name[0] == "V" else 0)
        s.lie = (j, name, i, s.some(fam, vk))
        x[i] = fam.add(x[i], s.lie[3])
        return x

    def malformed(s, name, x):
        """An entry less or more, or an entry outside its ring. The own code of a dealer reads its note, and a mask cuts an input to its length."""
        if isinstance(x, bytes): return s.rng.choice((x[1:], x + b"0", list(x)))
        if name[0] == "reveal": return s.rng.choice(((x[0], x[1][1:]), x[:1], (), 0))
        lies = [[v] + x[1:] for v in (-1, 2**60, 2**63) + (p + 1,) * (name not in ("join", "check") and name[0] != "tree")]
        return s.rng.choice(lies + [x[1:]] * 2 * (name[0] != "e") + [x + [0]] * 2 * (name[0] != "tree"))

    def reshape(s, j, q, a, ctx, more):
        """One entry more, which closes the gap where it can, or one entry less."""
        fam, V = ctx.fam, ctx.judge.pub; g = ctx.gap(j, a) if ctx.gap and q[0] != "gamma" else 0
        if not more: a.pop(next(iter(a)) if isinstance(a, dict) else 0)
        elif q[0] == "pads": a[j] = fam.sub(0, g)
        elif q[0] == "covers": a[j,] = fam.mul(g, fam.inv(zword(fam, (j,), V.prep, V.kappa, j)))
        elif q[0] == "parts": a[0, 0] = 0
        else: a.append(a[0] if q[0] == "gamma" else g or 0)

    def answer(s, q, ans, ctx):
        fam, mine, held = ctx.fam, [j for j in ans if j in s.C and ans[j] is not None], set()
        if q[0] == "word" and len(mine) > 1 and s.mode in ("divert", "mix") and s.rng.random() < 0.5:
            r = s.some(fam, "whole")
            for j, x in zip(mine, (r, fam.sub(0, r))): ans[j] = [fam.add(ans[j][0], fam.mul(x, fam.inv(fam.L(j, 1, ctx.judge.pub.prep))))]
            return ans
        for j in mine:
            how, a = {"no truth at " + q[0]: "noise", "no form at " + q[0]: "reshape", "no gap at " + q[0]: "more"}.get(s.mode) or s.pick(), ans[j]
            if how == "silent": ans[j] = None
            elif how in ("reshape", "more"): s.reshape(j, q, a, ctx, how == "more" or s.rng.random() < 0.5)
            elif q[0] == "gamma":
                if how == "noise": a[0][1][1] = fam.add(a[0][1][1], 1)
                elif how != "true": s.gamma(j, a, ctx, how)
            elif q[0] == "parts" and (s.mode == "neighbour" or how in ("keep", "divert") and not s.mode.startswith("no ") and s.rng.random() < 0.5): s.neighbour(j, q, a, ctx)
            elif how == "noise":
                k = s.rng.choice(list(a) if isinstance(a, dict) else range(len(a)))
                a[k] = fam.add(a[k], s.some(fam, "point" if q[0] in ("parts", "covers") else "small" if q[0] in ("pads", "places") else "whole"))
            elif how != "true" and ctx.gap and (g := ctx.gap(j, a)):
                k, c = s.rng.choice([x for x in ctx.knobs(j, a) if x[1] and (j, x[0]) not in held] or ctx.knobs(j, a))
                a[k] = fam.add(a[k], fam.mul(g, fam.inv(c)))
                for l in mine[mine.index(j) + 1:]:      # a second cheater backs the false pad or cover, and moves the gap on
                    key = j if q[0] == "pads" and k == l else k if q[0] == "covers" and l in k else None
                    if key is not None and ans[l] is not None: ans[l][key] = a[k]; held.add((l, key))
            if how == "divert" and (q[0] == "terms" or q[0] == "split" and fam is F and ctx.judge.pub.flat) and all(x is not None and len(x) == len(a) for x in ans.values()):
                to = s.rng.randrange(len(a))
                for i in range(len(a)):
                    t = fam.total(x[i] for x in ans.values()); a[i], a[to] = (fam.sub(a[i], t), fam.add(a[to], t)) if i != to else (a[i], a[to])
        return ans

    def neighbour(s, j, q, a, ctx):
        """The error of the message goes into the part for another place of the bundle, so that true covers fit."""
        fam, P = ctx.fam, s.party[j]; pk = P.packs[q[1]]
        cover = fam.total(fam.mul(x[q[2]], zword(fam, B, P.prep, P.kappa, j)) for B, x in P.covers(pk).items())
        g = fam.sub(fam.sub(ctx.judge.sent["round", pk.r][j][pk.name][q[2]], cover), fam.total(fam.mul(ctx.co(j, at), x) for at, x in a.items()))
        for at in [x for x in a if x != ctx.me][:1]: a[at] = fam.add(a[at], fam.mul(g, fam.inv(ctx.co(j, at))))

    def gamma(s, j, a, ctx, how):
        """Claims that fit the false message, with the local identities mended at node 0, which no message binds."""
        fam, J, P = ctx.fam, ctx.judge, s.party[j]
        lv, w = J.pub.ck[fam].levels, lambda pl, m: fam.weight(pl.z, pl.wide[m], pl.wide)
        for n, pl in enumerate(lv):
            for k in range(pl.n if j in pl.senders else 0):
                pad = fam.total(x[k] if j < l else fam.sub(0, x[k]) for l, x in P.pads(P.places[pl.name]).items())
                d = fam.mul(fam.sub(J.sent["round", pl.r][j][pl.name][k], fam.add(ctx.term(j, a, n, k), pad)), fam.inv(ctx.wt(j, 1, pl)))
                a[n][k + 1][1] = fam.add(a[n][k + 1][1], d)
                if d and n + 1 < len(lv) and j not in lv[n + 1].senders:      # only if panels differ: the next level takes the gap
                    if k + 1 < pl.b: a[n][0][1] = fam.sub(a[n][0][1], d)
                    D, nx = fam.sub(ctx.hat(a, n, 1), ctx.head(a, n + 1, 1)), lv[n + 1]
                    a[n + 1][0][1] = fam.add(a[n + 1][0][1], D); a[n + 1][-1][1] = fam.sub(a[n + 1][-1][1], fam.prod(D, w(nx, 0), fam.inv(w(nx, -1))))
        for n in range(len(lv) - 1, -1, -1):
            for t in ctx.slots: a[n][0][t] = fam.add(a[n][0][t], fam.mul(fam.sub(ctx.after(j, a, n, t), ctx.hat(a, n, t)), fam.inv(w(lv[n], 0))))

    def account(s, j, st):
        how = s.pick()
        if how == "silent" or s.mode == "no account": return None
        if s.mode == "no own statement" or how == "noise" and s.rng.random() < 0.3: return s.keys.sign(j, "account", summary(s.keys, j, st + st)) if s.mode == "no own statement" or s.rng.random() < 0.5 else (j, "forged")
        return s.keys.sign(j, "account", summary(s.keys, j, st))

    def value(s, l, x, fam):
        """A cheater's answer as a holder: true, missing, false or malformed."""
        how = 0.95 if s.mode == "no form of values" else s.rng.random() * (s.mode != "true")
        return x if how < 0.4 or x is None else None if how < 0.6 else tuple(fam.add(v, s.some(fam, "whole")) for v in x) if how < 0.9 else s.rng.choice((x[1:], x + (0,), (2**63,) + x[1:]))

    def sign(s, j, B, q, value, J):
        how = s.pick()
        if how == "silent" or s.mode == "no signature": return None
        if s.mode == "no own statement" or how == "noise" and s.rng.random() < 0.5: value = s.party[j].answer(q)[B if q[0] == "covers" else sum(B) - j]      # the true value, not its claim
        elif how == "noise" or s.mode == "no true signature": return (j, "forged")
        return s.keys.sign(j, B, J.pub.label(q), q, value)
