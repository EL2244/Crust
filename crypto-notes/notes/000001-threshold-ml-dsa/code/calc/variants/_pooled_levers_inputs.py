"""Parties of the toy on the levers of the pooled pick (proofs/glaze-pooled-levers.md). pooled_levers_inputs_toy.py plays them.

A dealer stands for the engine after its redraw and for steps 2 to 5: it draws the totals of all kits and inputs at the true prime, the adversary names all shares
but those of party 0, and the coordinator holds a share too. The masked copies open as messages, before an ideal final check.
A score is an input, Gamma has one coefficient, and a response is a secret number. Field, forms, joins and checks are those of _pooled_engine_checks.py.
"""
import random
from math import exp, log, prod

from _inputs_kit import Party, Refused, flow, step
from _pooled_engine_checks import (CV, CX, E, G, JOINS, LEAVES, LN2W, ODD, P, ROWS, T_EXP, U, UNIT, Ended, Kits, Row, carry, covered, draws, form, form8, least,
                                   lin, square, times, weigh, weights)

GAP = 538 * UNIT


class Line:
    """A line of the list: the numbers of row 2 or 3 of the specification with a0 raised by half, so that a third of the searches fail, a length and a form."""

    def __init__(r, base, R, circle, first, radices, travel, tree, last):
        tau, T, mean, r.K, R0, a0, a1, a2, r.alpha, A4 = ROWS[base]
        r.base, r.R, r.form, r.a0 = base, R, (circle, first, radices, travel, tree, last), a0 * 3 // 2
        r.wide, r.first, r.radices, r.travel, r.tree, r.last = circle == "wide", first, radices, travel, tree, last
        r.n = 8 if r.wide else 4      # the line has (P - 1) / n residues
        r.V0, r.S0, r.A4 = tau * T * mean, (T + 2) * UNIT, -(-4 * A4 * R0 // (r.n * R))
        r.A0, r.A1, r.A2 = ((a * (P - 1) // (r.n * R)) >> s for a, s in ((r.a0, 20), (a1, 32), (a2, 47)))
        r.C0 = (14 * P + 32) // 64 - ((9 * T * P * 2**94 // LN2W + 1) >> 1)
        r.levels = list(radices[first == "merged":]) if radices else [2] * (r.K.bit_length() - 1)

    def power(r, y):
        half = Row.__new__(Row)
        half.R = r.R * r.n // 4
        return half.power(y)

    def record(r): return (r.base, r.R) + r.form
    def envelope(r, x, v): return r.A0 + r.A1 * x + r.A2 * (8 * x * x - v) + r.A4 * ((8 * x * x - 3 * v + r.alpha * x) ** 2 - r.alpha**2 * x * x - 6 * v * v)
    def shortest(r): return r.S0 + r.K * min(r.envelope(x, r.V0) for x in range(-8192, 8192, 16))
    def masks(r, F, S, Es): return F * (r.radices[0] if r.first == "merged" else 1) + Es + S * (sum(b - 1 for b in r.levels) + 2 + (not r.wide))


def lagrange(n, x):
    """The values at x of the n polynomials that are 1 at one of the points 1 to n and 0 at the others."""
    return [prod(x - j for j in range(1, n + 1) if j != i) * pow(prod(i - j for j in range(1, n + 1) if j != i), -1, P) % P for i in range(1, n + 1)]


def ext(vec, x): return sum(a * b for a, b in zip(lagrange(7, x), vec)) % P


class Pool(Kits):
    """Totals and shares for one form. keeps gives the rules on what the kits hold."""

    def __init__(k, seed, r, size, counts, shift, keeps, ends):
        k.r = rnd = random.Random(seed)
        u, bits = (lambda: rnd.randrange(P)), (lambda n: [rnd.getrandbits(1) for _ in range(n)])
        k.delta = d = (u(), u())
        a, num = (lambda x: (x % P, x * d[0] % P, x * d[1] % P)), (lambda b: sum(x << i for i, x in enumerate(b)))
        low = lambda e: rnd.randrange(e) + (size - 1) * (e - 1) * ends      # the cheaters give the least or the largest value
        mult = lambda power, reads: (lambda t: [a(t)] + [a(t * b) for b in reads])(u() ** 2 * 3 ** (power % 2))
        shared = [[u(), u()], [u(), u()]]

        def cov(n):
            phi, keys = [u() for _ in range(4)], [[u() for _ in range(4)] for _ in range(n)]
            return dict(phi=phi, keys=[x + [sum(p * q for p, q in zip(x, phi)) % P] for x in keys])

        def trav(phi=None):
            phi, x = phi or [u(), u()], [u(), u()] if keeps("keys of its own for each travel") else shared[1]
            return dict(phi=phi, keys=x, by_phi=(x[0] * phi[0] + x[1] * phi[1]) % P, by_delta=(x[0] * d[0] + x[1] * d[1]) % P)

        def stp():
            b, beta = bits(16), rnd.getrandbits(1)
            t1 = mult(beta, b[:8])
            copies = [[u(), u()], [u(), u()]] if keeps("a mask of its own for each copy of a MAC") else shared      # by coordinate, and then by four bits
            return dict(rho=a(U * num(b) + U // 16 * num(bits(4)) + low(U // 16)), hi=a(num(b)), top=a(b[15]), t2=mult(b[15], b[8:15] + [beta]),
                        t=t1[0], tb=[x[0] for x in t1[1:]], bits=b[:8], copies=copies, by=[[copies[c][j // 4] * b[j] % P for j in range(8)] for c in (0, 1)])

        def level(steps, places, guard, travels):
            phi = None if keeps("a mask of its own for each travel") else [u(), u()]
            return dict(steps=[stp() for _ in range(steps)], cover=cov(places + guard), travels=[trav(phi) for _ in range(places * travels)])

        def front():
            x = [round(rnd.gauss(0, (r.V0 / 8) ** 0.5)) for _ in range(r.K)]
            zeta, point = round(rnd.gauss(0, 1.5 * CX * size**0.5)), UNIT * num(bits(14 if r.wide and keeps("the point has 14 bits") else 15)) + low(UNIT)
            k.clear.append(dict(x=x, zeta=zeta, u=point))
            f = dict(x=[a(y) for y in x], zeta=a(zeta), point=a(point), scores=[[a(y), a(y * y), a(z), a(z * z)] for y, z in ((u(), u()) for _ in range(r.K))])
            if r.first == "coarse":
                b = bits(8)
                return dict(f, rho=a(256 * U * num(b) + 16 * U * num(bits(4)) + low(16 * U)), t=mult(b[7], b[:7]), cover=cov(1), travel=trav())
            m = r.radices[0] if r.first == "merged" else 1
            return dict(f, level=level(m, m, 0, r.travel or r.first == "merged"))

        def search():
            g, j, x, guard = bits(7), rnd.getrandbits(13), bits(49), not r.wide
            z, top = T_EXP[j % 128] * pow(2, -(j >> 7), P), x[48] * keeps("the last multiplier holds the top bit")
            s = dict(guard=a(G * num(g) + low(G)), gt=mult(g[6], g[:6]), exp=[a((j * P + 2**12) >> 13), a(z), a(z * (j >> 12))], before=cov(1), verdict=cov(1),
                     fraction=a(ODD * num(bits(37 + (r.wide and keeps("the fraction fills a unit")))) + low(ODD)), exact=a(E * num(x) + ODD * num(bits(4)) + low(ODD)))
            secret = bits(1)[0] * keeps("the last multiplier holds a secret bit")
            last = lambda n: bool(r.radices) and n == len(r.levels) - 1
            s["levels"] = [level(b - 1, b - 1 + last(n), guard and n == 0 and r.first != "merged", r.travel) for n, b in enumerate(r.levels)]
            if r.tree:
                beta = dict(zip(LEAVES + list(JOINS), bits(14) + [secret]))
                s["tests"] = {n: mult(beta[n], x[8 * int(n[1]):8 * int(n[1]) + 8]) for n in LEAVES}
                s["tests"].update({n: mult(beta[n] + top * (n == "last"), [beta[m] for m in w]) for n, (_, w) in JOINS.items()})
                b = beta["last"]
            else:
                beta, at = bits(6) + [secret], [0, 8, 15, 22, 29, 36, 43, 48]
                s["tests"], b = [mult(beta[n] + top * (n == 6), x[at[n]:at[n + 1]] + beta[n - 1:n] * (n > 0)) for n in range(7)], beta[6]
            s["beta"], phi = a(b), [u() for _ in range(4)]
            if r.last != "follows":
                keys = [[u() for _ in range(3)] for _ in range(size + 3)]
                s["release"] = dict(phi=phi, keys=keys, products=[[y * sum(p * (n + 1) ** i for i, p in enumerate(phi)) % P for y in w] for n, w in enumerate(keys)])
                return s
            points = size + 5 + keeps("six points more than signers")
            keys, star = [[u() for _ in range(3)] for _ in range(points)], [u(), u()]
            if not keeps("the last travel has a mask of its own"):
                star = s["levels"][-1]["travels"][0]["phi"]
            one = u()
            masks = [[u() if keeps("a mask of its own for each extended mask") else one, u() if keeps("a mask of its own for each extended key") else one] for _ in range(points)]
            betas = [u() if keeps("a mask of its own for each copy of the bit") else shared[0][0] for _ in range(-(-3 * points // 8))]
            s["release"] = dict(phi=phi, star=star, keys=keys, masks=masks, betas=betas,
                                products=[[[y * masks[n][0] % P, y * masks[n][1] % P, y * betas[(3 * n + i) // 8] % P] for i, y in enumerate(w)] for n, w in enumerate(keys)])
            return s

        F, S, Es = k.counts = counts
        k.clear, k.gamma = [], rnd.randrange(-40, 40)
        k.total = dict(delta=list(d), gamma=a(k.gamma), gamma2=a(k.gamma**2), fronts=[front() for _ in range(F)], searches=[search() for _ in range(S)],
                       spares=[level(1, 0 if r.radices else 1, 0, r.travel) for _ in range(Es)])
        k.shares = k.split(k.total, size, shift)

    def split(k, x, size, shift):
        """With shift = None the adversary names zero shares."""
        return [x % P] + [0] * size if shift is None and isinstance(x, int) else super().split(x, size, shift)

    def line(k, r, n):
        """The boundaries, the weights on the scale of the line, and the point of nonce n, in the clear."""
        c, S, W = k.clear[n], [r.S0], [0]
        for i, x in enumerate(c["x"]):
            v = r.V0 + 2 * (1 + i % 3) * k.gamma
            S.append(S[-1] + r.envelope(x, v))
            W.append(exp(x / 2**12 - v / 2**28 + c["zeta"] * 64 * log(2) / P) * (P - 1) / (r.n * r.R))
        return S, W, c["u"]


def steps_of(k): return [st for lv in [f["level"] for f in k["fronts"] if "level" in f] + [lv for z in k["searches"] for lv in z["levels"]] + k["spares"] for st in lv["steps"]]


def ties(k, keeps):
    """The shares, or the totals, of all masked copies, in their order."""
    out = [st["t"][1 + c] - st["copies"][c][g] for st in steps_of(k) for c in (0, 1) for g in (0, 1)]
    travel, other = keeps("the vector holds the last travel"), not keeps("the keys meet the bit of their search")
    for rel, beta in ((z["release"], k["searches"][i - other]["beta"]) for i, z in enumerate(k["searches"]) if "star" in z["release"]):
        for j, m in enumerate(rel["masks"], 1):
            out += [ext(rel["phi"] + [x * travel for x in rel["star"]] + [0], j) - m[0], ext([0] * 4 + k["delta"] + [0], j) - m[1]]
        out += [beta[0] - m for m in rel["betas"]]
    return [x % P for x in out]


class Signer(Party):
    """One holder of shares. With pairs = None it sends with no pads: it is the coordinator's share. A holder that the adversary runs forms its values by the code and skips the tests."""

    def __init__(s, net, place, size, pairs, mine=False):
        super().__init__(net, place)
        s.place, s.size, s.pairs, s.mine, s.rows, s.ready, s.nonces, s.turn = place, size, pairs, mine, {}, False, {}, 0

    def need(s, **tests):
        if not s.mine:
            super().need(**tests)

    def pub(s, c): return c % P * (s.place == 0), c * s.k["delta"][0] % P, c * s.k["delta"][1] % P

    def padded(s, values, *label):
        values = list(values)
        for other, key in (s.pairs or {}).items():
            values = [v + p * (1 if other > s.place else -1) for v, p in zip(values, draws(len(values), "pad", key, s.id, label))]
        return [v % P for v in values]

    @step("lines")
    def take(s, lines):
        rows = {n: Line(*x) for n, x in lines.items()}
        for r in rows.values():      # a mean of S_K under two thirds of the abort stands for its tail
            s.need(merged_on_the_wide_circle=r.first != "merged" or r.wide, merged_is_not_last=r.first != "merged" or len(r.radices) > 1, radices_from_two=min(r.radices, default=2) >= 2,
                   radices_cover_the_line=not r.radices or prod(r.radices) >= r.K,
                   the_tail_fits_the_circle=3 * r.K * r.a0 <= 2**21 * r.R * (1.95 if r.wide else 4), least_line=lambda: r.first != "coarse" or r.shortest() >= 246 * UNIT)
        s.rows = rows
        return True

    def enter(s, turn):
        """Steps of the pool run once and in order, and a refusal ends the pool."""
        due, s.turn = s.turn, None
        if due != turn:
            raise Refused("base")

    @step("row", "task", "counts")
    def start(s, row, task, counts):
        s.enter(0)
        if row not in s.rows:
            raise Refused("base")
        s.need(the_task_is_formed=task == s.rows[row].record(), ten_masks_a_front=lambda: Line(*task).masks(*counts) <= 10 * counts[0])
        s.row, s.counts, s.turn = Line(*task), counts, 1
        return True

    @step("id")
    def tie(s, id):
        s.enter(1)
        names, shares = s.net.engine[id]      # the ideal session hands out the shares, under the names of its task
        if names != (s.row.record(), s.counts):
            raise Refused("base")
        s.id, s.k, s.turn = id, shares[s.place], 2
        s.view = flow(64, "start", id, names)
        return s.padded(ties(s.k, s.keeps), "ties", s.view)

    @step("sums")
    def close_session(s, sums):
        s.enter(2)
        s.need(copies_open_before_the_final_check=sums == s.net.true[s.id])
        it = iter(sums)
        for st in steps_of(s.k):
            o = [[next(it), next(it)], [next(it), next(it)]]
            st["t1"] = [st["t"]] + [(st["tb"][j],) + tuple((st["by"][c][j] + o[c][j // 4] * st["bits"][j]) % P for c in (0, 1)) for j in range(8)]
        for rel in (z["release"] for z in s.k["searches"] if "star" in z["release"]):
            o = [[next(it), next(it)] for _ in rel["masks"]]
            b = [next(it) for _ in rel["betas"]]
            rel["products"] = [[[(p[0] + o[n][0] * y) % P, (p[1] + o[n][1] * y) % P, (p[2] + b[(3 * n + i) // 8] * y) % P] for i, (y, p) in enumerate(zip(w, q))]
                               for n, (w, q) in enumerate(zip(rel["keys"], rel["products"]))]
            if not s.keeps("no list of blank kits reads the bit") and not s.mine and not any(p[2] for p in rel["products"][-1]):
                raise Refused("blank")
        s.searches, s.spares, s.ready = ["free"] * len(s.k["searches"]), ["free"] * len(s.k["spares"]), True
        s.view = flow(64, "view", s.view, sums)
        return True

    def close(s, n):
        run = s.nonces[n]
        for uses, i, kits, rule in ((s.searches, run["search"], "searches", "a spent search is wiped"), (s.spares, run["spare"], "spares", None)):
            uses[i] = "free" if uses[i] == ("held", n) else uses[i]
            if uses[i] == "spent" and (rule is None or s.keeps(rule)) and not s.mine:
                s.k[kits][i] = None
        if s.keeps("the front is wiped") and not s.mine:
            s.k["fronts"][n] = None
        s.nonces[n] = dict(live=False, k=run.get("k"), bytes=None if s.keeps("the seed goes with its bytes") else run.get("bytes")) if not s.mine else dict(run, live=False)

    @step("nonce", "search", "spare", "message")
    def reveal(s, nonce, search, spare, message):
        if not s.ready or nonce in s.nonces or not 0 <= nonce < len(s.k["fronts"]) or s.searches[search] != "free" or s.spares[spare] != "free":
            raise Refused("base")
        for uses, i in ((s.searches, search), (s.spares, spare)):
            uses[:i] = ["spent" if x == "free" else x for x in uses[:i]]
            uses[i] = ("held", nonce)
        run = s.nonces[nonce] = dict(live=True, search=search, spare=spare, round=0, z=draws(1, s.fresh())[0], count=0)
        run["view"] = run["content"] = flow(64, "content", s.id, s.view, nonce, message, search, spare)
        run["walk"], s.net.secret[s.id, nonce, s.place] = s.rounds(nonce, run), run["z"]
        return True

    @step("nonce", "round", "sums")
    def next(s, nonce, round, sums):
        run = s.nonces.get(nonce, {})
        if not run.get("live") or round != run["round"] or len(sums) != run["count"] or any(not 0 <= x < P for x in sums):
            raise Refused("base")
        run["view"], run["round"] = flow(64, "view", run["view"], nonce, round, sums), round + 1
        try:
            stage, bare, extra, more = run["walk"].send(sums if round else None)
        except (Ended, Refused) as e:
            s.close(nonce)
            s.net.ends[s.id, nonce, s.place] = e.args[0]
            raise Refused(e.args[0])
        out, response, view = [a + b for a, b in zip(bare, extra)] + more, None, run["view"]
        run["count"], s.net.bare[s.id, nonce, round, s.place] = len(out), (bare, run["errors"][:])
        if stage == "answer":
            run["bytes"] = s.fresh()
            seed = s.net.seeds[s.id, nonce, s.place] = draws(3, "seed", s.id, s.place, nonce, run["bytes"])
            if s.place < s.size:
                out[3 * s.place:3 * s.place + 3] = [a + b for a, b in zip(out[3 * s.place:], seed)]
            response = s.padded([run["z"] + draws(1, "lock", s.id, s.place, nonce, seed)[0]], "mask", view)[0]
            s.close(nonce)
        return dict(stage=stage, values=s.padded(out, nonce, round, view), response=response)

    def fold(s, rel, y, c, flip):
        """The 3T covered values, on the reports y and c. b' is 1 - beta if flip, and else beta."""
        seventh, shared = s.keeps("the vector holds b - 1"), s.keeps("b is read as a shared bit")
        out, travel = [0] * (3 * s.size), s.keeps("the vector holds the last travel")
        for j, (keys, products) in enumerate(zip(rel["keys"], rel["products"]), 1):
            w = lagrange(7, j)
            public = sum(a * b for a, b in zip(w, c[:6 if travel else 4]))
            for i, (key, (by_phi, by_delta, by_beta)) in enumerate(zip(keys, products)):
                sigma = by_phi + public * key - travel * y * by_delta + seventh * w[6] * ((-by_beta if flip else by_beta - key) if shared else (flip - 1) * key)
                for p in range(s.size):
                    out[3 * p + i] += sigma * (pow(j, p, P) if s.keeps("any T columns are independent") else pow(p, j - 1, P))      # the drop puts the nodes 0 to T - 1 on the rows
        return out

    def rounds(s, n, run):
        r, k, one, errors = s.row, s.k, s.pub(1), []
        f, z, spare, run["errors"], said = k["fronts"][n], k["searches"][run["search"]], k["spares"][run["spare"]], errors, {}

        def opened(stage, values, extra=None, more=()):
            o = yield stage, [v[0] for v in values], extra or [0] * len(values), list(more)
            errors.extend(((v[1] - x * k["delta"][0]) % P, (v[2] - x * k["delta"][1]) % P) for v, x in zip(values, o))
            return o

        def check(phi, label="weights", late="late weights", first=0):
            return [a - b for a, b in zip(weigh(weights(label, run["view"] if s.keeps(late) else run["content"], len(errors))[first:], errors[first:]), phi)]

        def cover(kit, i, o, rule="cover"): return covered(kit["keys"][i if s.keeps("keys of its own for each value") else 0], o) * s.keeps(rule)
        def travel(t, x, o): return (t["by_phi"] + o[0] * t["keys"][0] + o[1] * t["keys"][1] - x * t["by_delta"]) * s.keeps("travel")

        def end(ok, why):
            if not ok:
                raise Ended(why)

        def plain(o, top=False):
            if (P - 1 if top else 0) in o:
                raise Refused("base")

        u = [1 + i % 3 for i in range(r.K)]
        x, v = f["x"], [lin((r.V0, one), (2 * a, k["gamma"])) for a in u]
        o = yield from opened("scores", [lin((1, a), (-1, c[0])) for a, c in zip(x, f["scores"])])
        x2 = [lin((1, c[1]), (2 * d, c[0]), (d * d, one)) for d, c in zip(o, f["scores"])]
        o = yield from opened("squares", [lin((8, b), (-3, w), (r.alpha, a), (-1, c[2])) for a, b, w, c in zip(x, x2, v, f["scores"])])
        S = [s.pub(r.S0)]
        for i, (d, c) in enumerate(zip(o, f["scores"])):
            v2 = lin((2 * r.V0, v[i]), (-r.V0**2, one), (4 * u[i] ** 2, k["gamma2"]))
            S.append(lin((1, S[-1]), (r.A0, one), (r.A1, x[i]), (8 * r.A2 - r.A4 * r.alpha**2, x2[i]), (-r.A2, v[i]), (r.A4, c[3]), (2 * d * r.A4, c[2]), (d * d * r.A4, one), (-6 * r.A4, v2)))
        mask = lambda i, st, gap=0: lin((2, f["point"]), (-2, S[i]), (-2 * gap, one), (1, st["rho"]))
        above = lambda h, bit, y: (h >> bit & 1) == square(y)

        def level(name, tests, lv, guard=False):
            """tests holds boundary, step and place. It gives the verdicts by boundary."""
            m, run["tests"], run["guard"] = len(tests), [t[0] for t in tests], guard
            o = yield from opened("masked " + name, [mask(i, st) for i, st, _ in tests] + [lin((1, f["point"]), (-1, S[r.K]), (-3 * (P - 1) // 16, one), (1, z["guard"]))] * guard); plain(o, True)
            hs = [a // U for a in o[:m]]
            ys = [times(form8(h % 256), t[1]["t1"]) for h, t in zip(hs, tests)]
            if lv["travels"]:
                c = yield from opened("first " + name, ys, more=[y[1 + e] - lv["travels"][t[2]]["phi"][e] for y, t in zip(ys, tests) for e in (0, 1)] + check(lv["cover"]["phi"])); plain(c[:m])
                covers = [cover(lv["cover"], t[2], c[3 * m:]) + travel(lv["travels"][t[2]], c[i], c[m + 2 * i:][:2]) for i, t in enumerate(tests)]
            else:
                c = yield from opened("first " + name, ys); plain(c)
                c = c + (yield from opened("check " + name, [], more=check(lv["cover"]["phi"])))
                covers = [cover(lv["cover"], t[2], c[-4:]) for t in tests]
            w = yield from opened("tests " + name, [lin((1, times(form(h >> 8 & 127), t[1]["t2"])), (1, carry(y, t[1]["t2"][0], t[1]["t2"][8]))) for h, y, t in zip(hs, c, tests)]
                                  + [times(form(a // G % 64, 6), z["gt"]) for a in o[m:]], covers + [cover(lv["cover"], -1, c[-4:]) for _ in o[m:]]); plain(w)
            end(not (guard and above(o[m] // G, 6, w[m]) and s.keeps("the narrow circle keeps its guard")), "guarded")
            seen = sorted((t[0], above(h, 15, y)) for h, y, t in zip(hs, w, tests))
            s.need(verdicts_in_order=[a for _, a in seen] == sorted((a for _, a in seen), reverse=True))
            said.update({t[0]: (h, t[1]) for h, y, t in zip(hs, w, tests) if above(h, 15, y)})
            return seen

        low, high = 1, r.K
        if r.first == "coarse":
            val, t = mask(r.K, f, GAP * s.keeps("the gap")), f["travel"]
            o = yield from opened("coarse", [val], more=[val[1] - t["phi"][0], val[2] - t["phi"][1]] + check(f["cover"]["phi"])); plain(o[:1], True)
            h = o[0] // (256 * U)
            w = yield from opened("coarse test", [times(form(h % 128), f["t"])], [cover(f["cover"], 0, o[3:]) + travel(t, o[0], o[1:3])]); plain(w)
            end(not (above(h, 7, w[0]) and s.keeps("high ends the nonce")), "high")
        else:
            m = len(f["level"]["steps"])
            seen = yield from level("front", [(-(-r.K * i // m), f["level"]["steps"][i - 1], i - 1) for i in range(1, m + 1)], f["level"])
            end(not seen[-1][1], "high")
            low, high = max([low] + [i + 1 for i, a in seen if a]), min(i for i, a in seen if not a)
        s.searches[run["search"]] = "spent"
        for j, (radix, lv) in enumerate(zip(r.levels, z["levels"])):
            parts = min(radix, high - low + 1)
            tests = [(low - 1 - (-(high - low + 1) * i // parts) if r.radices else (low + high) // 2, lv["steps"][i - 1], i - 1) for i in range(1, parts)]
            if r.radices and j == len(r.levels) - 1 and not said:
                s.spares[run["spare"]] = "spent"
                tests.append((0, spare["steps"][0], radix - 1))
            if tests:
                seen = yield from level(str(j), tests, lv, j == 0 and not r.wide and r.first != "merged")
                end(seen[0][0] or seen[0][1], "low")
                low, high = max([low] + [i + 1 for i, a in seen if a]), min([high] + [i for i, a in seen if not a])
        if not r.radices and not said:
            s.spares[run["spare"]] = "spent"
            end((yield from level("spare", [(0, spare["steps"][0], 0)], spare))[0][1], "low")
        if low - 1 not in said:
            raise Refused("no offset")
        (h, st), run["k"], (m, Z, Zb), q = said[low - 1], low, z["exp"], r.n // 2 if s.keeps("the factor of the circle") else 2
        Dh = lin((h, one), (-1, st["hi"]), (2**16 * (1 - (h >> 15)), st["top"]))
        c = yield from opened("before", [], more=check(z["before"]["phi"]))
        since = 0 if s.keeps("the last check reads the whole list") else len(errors)
        o = yield from opened("exp", [lin((CX, x[low - 1]), (-CV, v[low - 1]), (1, f["zeta"]), (r.C0, one), (1, m))], [cover(z["before"], 0, c, "the cover of step 11")])
        e1, M = r.power(o[0])
        What = lin((M << e1, Z), ((M << e1) * (2**64 - 1) * (e1 < 32), Zb))
        s.net.cell[s.id, n, s.place] = What[0], Dh[0]
        o = yield from opened("exact", [lin((q, What), (-q * UNIT, Dh), (-1, z["fraction"]), (-(P - 1) // 2**50, one), (1, z["exact"]))]); plain(o, True)
        h, ex, rel = o[0] // E, z["tests"], z["release"]
        if r.tree:
            y = yield from opened("leaves", [times((form8 if a[0] == "g" else least)(h >> 8 * int(a[1]) & 255), ex[a]) for a in LEAVES]); plain(y)
            got = dict(zip(LEAVES, y))
            join = lambda a: lin((JOINS[a][0], ex[a][0]), *((w, carry(got[b], ex[a][0], tb)) for (b, w), tb in zip(JOINS[a][1].items(), ex[a][1:])))
            y = yield from opened("joins", [join(a) for a in ("low", "high", "all")]); plain(y)
            got.update(zip(("low", "high", "all"), y))
            last = join("last")
        else:
            y = yield from opened("digit 0", [times(form8(h % 256), ex[0])]); plain(y)
            digit = lambda d, bits: lin((1, times(form(h >> 1 + 7 * d & 2**bits - 1, bits), ex[d])), (1, carry(y[0], ex[d][0], ex[d][-1])))
            for d in range(1, 6):
                y = yield from opened("digit %d" % d, [digit(d, 7)]); plain(y)
            last = digit(6, 5)
        follows = r.last == "follows"
        y = yield from opened("last", [last], more=check(rel["phi"], "release", "late weights of the last check", since) + [last[1 + e] - rel["star"][e] for e in (0, 1)] if follows else ())
        s.need(the_last_test_is_not_zero=y[0] != 0)
        flip = above(h, 48, y[0])
        b = lin((1, one), (-1, z["beta"])) if flip else z["beta"]
        s.net.bit[s.id, n, s.place] = b[0]
        if follows:
            yield "answer", [], [], s.fold(rel, y[0], y[1:], flip)
        both = check(z["verdict"]["phi"]) if r.last == "verdict" else []
        errors.append(lin((1, b), (-1, one))[1:] if s.keeps("the last check holds b - 1") else (0, 0))
        c = yield from opened("checks", [], more=both + check(rel["phi"], "release"))
        errors.pop()
        if both:
            end((yield "verdict", [b[0]], [cover(z["verdict"], 0, c[:4])], []) == [1], "failed")
        sigma = [[p + sum(w * a**j for j, w in enumerate(c[-4:])) * key for key, p in zip(rel["keys"][a - 1], rel["products"][a - 1])] for a in range(1, s.size + 4)]
        yield "answer", [], [], [sum(sigma[a - 1][j] * pow(64 + i - a, -1, P) for a in range(1, s.size + 4)) for i in range(s.size) for j in range(3)]
