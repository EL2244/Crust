"""Parties of the toy on one MAC key for a pool. pooled_engine_checks_toy.py plays them.

A dealer stands for the engine after its redraw: it draws the totals of all kits at the true prime, the adversary names all shares but those of party 0,
and the coordinator holds a share too. Step 5 runs on ideal proofs. A score is an input, Gamma has one coefficient, and a response is a secret number.
Rows, forms, joins and the power of two are those of specs/glaze-pooled-pick.md.
"""
import random
from pathlib import Path

import mpmath as mp

from _inputs_kit import Party, Refused, flow, step

HERE = Path(__file__).resolve().parent
ODD = 524243
P = ODD * 2**53 + 1
U = (P - 1) >> 16
UNIT, G, E = U // 2, (P - 1) >> 7, (P - 1) >> 49
mp.mp.prec = 120
T_EXP = [int(mp.floor(mp.power(2, 40 - mp.mpf(j) / 128))) + int(d) for j, d in enumerate((HERE / "pooled_pick_exp_table.out").read_text().split("128)):")[1].split()[:128])]
FORMS = [[int(v) for v in x.split(",")] for x in (HERE / "pooled_pick_tables.py").read_text().split('2 ** 53 + 1: """')[1].split('"""')[0].split()]
LN2W, CX, CV = 58966440806378323534486035691038621100, 25987052716151763, 396530955752
ROWS = {2: (49, 7, 19732, 16, 33, 1071115, 1066495, 541430, 39943, 137), 3: (60, 5, 5570, 8, 13, 1068196, 1066432, 533996, 52799, 265)}  # rows 12 and 13 have the same numbers
RADICES = {8: (8,), 16: (4, 4)}
LEAVES = "g0 e1 g1 e2 g2 g3 e4 g4 e5 g5 e3".split()
JOINS = {"low": (20919, dict(g0=1, e1=1, g1=2, e2=3, g2=5)), "high": (20919, dict(g3=1, e4=1, g4=2, e5=3, g5=5)), "all": (11, dict(e3=1, e4=1, e5=1)), "last": (5, dict(low=1, all=1, high=2))}


class Row:
    def __init__(r, number):
        tau, T, mean, r.K, r.R, a0, a1, a2, r.alpha, r.A4 = ROWS[number % 10]
        r.fast, r.V0, r.S0 = number > 10, tau * T * mean, (T + 2) * UNIT
        r.A0, r.A1, r.A2 = ((a * (P - 1) // (4 * r.R)) >> s for a, s in ((a0, 20), (a1, 32), (a2, 47)))
        r.C0 = (14 * P + 32) // 64 - ((9 * T * P * 2**94 // LN2W + 1) >> 1)

    def power(r, y):
        ms, y1 = (lambda a, b, s: (a * b + (1 << s - 1)) >> s), 64 * y // P
        x, t = ms((64 * y - y1 * P) * 2**96 // P, LN2W, 126), [2**96]
        for i in range(1, 30):
            t.append(ms(t[-1], x, 96) // i)
        return y1, ((sum(t) - 2**16) * (P - 1) // (4 * r.R * 2**96)) >> 54


def form(tau, bits=7):
    t, u, w = 1, 1, []
    for i in range(5):
        w, t, u = (w + [u], t + u, u) if tau >> i & 1 else (w + [t], t, t + u)
    return [FORMS[tau][0]] + (w + FORMS[tau][1:])[:bits]


def least(t): return [form(t >> 1)[0] + 1 - t % 2, t % 2] + form(t >> 1)[1:]
def form8(tau): return [3] + [0] * 8 if tau == 255 else least(tau + 1)
def square(y): return pow(y, (P - 1) // 2, P) == 1
def lin(*terms): return tuple(sum(c * v[i] for c, v in terms) % P for i in range(3))
def times(f, products): return lin(*zip(f, products))
def carry(y, t, tb): return lin((1, t), (-1, tb)) if square(y) else tb
def xmul(a, b): return (a[0] * b[0] + 3 * a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P
def covered(keys, o): return keys[4] + sum(a * b for a, b in zip(o, keys))


def draws(n, *a):
    """n elements of the field from the stream on a."""
    size = 9 * n + 90
    while True:
        b = flow(size, *a)
        v = [x for x in (int.from_bytes(b[i:i + 9], "little") for i in range(0, size - 8, 9)) if x < P]
        if len(v) >= n:
            return v[:n]
        size *= 2


def xinv(a):
    n = pow(a[0] * a[0] - 3 * a[1] * a[1], -1, P)
    return a[0] * n % P, -a[1] * n % P


def weights(label, view, n):
    w = draws(4 * n, label, view)
    return [w[4 * j:4 * j + 4] for j in range(n)]


def weigh(w, errors):
    """The four coordinates of two weighted sums of elements of the extension."""
    s = [0] * 4
    for a, e in zip(w, errors):
        s = [(x + y) % P for x, y in zip(s, xmul(a[:2], e) + xmul(a[2:], e))]
    return s


class Kits:
    """The totals of a pool and their shares. A tuple is a value with its MAC, an integer a value with none."""

    def __init__(k, seed, row, size, counts, shift):
        k.r = rnd = random.Random(seed)
        k.counts = counts
        u, bits = (lambda: rnd.randrange(P)), (lambda n: [rnd.getrandbits(1) for _ in range(n)])
        k.delta = d = (u(), u())
        a = lambda x: (x % P, x * d[0] % P, x * d[1] % P)
        num = lambda b: sum(x << i for i, x in enumerate(b))
        mult = lambda power, reads: (lambda t: [a(t)] + [a(t * b) for b in reads])(u() ** 2 * 3 ** (power % 2))

        def cov(n):
            phi = [u() for _ in range(4)]
            keys = [[u() for _ in range(4)] for _ in range(n)]
            return dict(phi=phi, keys=[x + [sum(p * q for p, q in zip(x, phi)) % P] for x in keys])

        def trav():
            phi, x = [u(), u()], [u(), u()]
            return dict(phi=phi, keys=x, by_phi=(x[0] * phi[0] + x[1] * phi[1]) % P, by_delta=(x[0] * d[0] + x[1] * d[1]) % P)

        def stp():
            b, beta = bits(16), rnd.getrandbits(1)
            return dict(rho=a(U * num(b) + U // 16 * num(bits(4))), hi=a(num(b)), top=a(b[15]), t1=mult(beta, b[:8]), t2=mult(b[15], b[8:15] + [beta]))

        def front():
            f = dict(scores=[[a(x), a(x * x), a(y), a(y * y)] for x, y in ((u(), u()) for _ in range(row.K))], point=a(UNIT * num(bits(15))), cover=cov(1))
            if row.fast:
                b = bits(8)
                return dict(f, rho=a(256 * U * num(b) + 16 * U * num(bits(4))), t=mult(b[7], b[:7]), travel=trav())
            return dict(f, step=stp())

        def search():
            g, j, x = bits(7), rnd.getrandbits(13), bits(49)
            z = T_EXP[j % 128] * pow(2, -(j >> 7), P)
            s = dict(guard=a(G * num(g)), gt=mult(g[6], g[:6]), exp=[a((j * P + 2**12) >> 13), a(z), a(z * (j >> 12))], fraction=a(ODD * num(bits(37))),
                     exact=a(E * num(x) + ODD * num(bits(4))), before=cov(1))
            if row.fast:
                rad, beta = RADICES[row.K], dict(zip(LEAVES + list(JOINS), bits(15)))
                s["levels"] = [dict(steps=[stp() for _ in range(b - 1)], travels=[trav() for _ in range(b - 1 + (n == len(rad) - 1))], cover=cov(b - 1 + (n == len(rad) - 1) + (n == 0))) for n, b in enumerate(rad)]
                s["tests"] = {n: mult(beta[n], x[8 * int(n[1]):8 * int(n[1]) + 8]) for n in LEAVES}
                s["tests"].update({n: mult(beta[n] + x[48] * (n == "last"), [beta[m] for m in w]) for n, (_, w) in JOINS.items()})
                s["beta"] = a(beta["last"])
            else:
                beta, at = bits(7), [0, 8, 15, 22, 29, 36, 43, 48]
                s.update(steps=[stp() for _ in range(row.K.bit_length() - 1)], covers=[cov(1 + (n == 0)) for n in range(row.K.bit_length() - 1)], verdict=cov(1), beta=a(beta[6]))
                s["tests"] = [mult(beta[n] + x[48] * (n == 6), x[at[n]:at[n + 1]] + beta[n - 1:n] * (n > 0)) for n in range(7)]
            phi = [u() for _ in range(4)]
            keys = [[u() for _ in range(3)] for _ in range(size + 3)]
            s["release"] = dict(phi=phi, keys=keys, products=[[x * sum(p * (n + 1) ** i for i, p in enumerate(phi)) % P for x in y] for n, y in enumerate(keys)])
            return s

        F, S, Es = counts
        depth = sum(b - 1 for b in RADICES[row.K]) if row.fast else row.K.bit_length() - 1
        k.ranges = [None] * (F * (row.K + 1)) + [UNIT] * F + [16 * U if row.fast else U // 16] * F + [U // 16] * (S * depth + Es) + [G, ODD, ODD] * S
        g = u()
        k.total = dict(delta=list(d), fronts=[front() for _ in range(F)], searches=[search() for _ in range(S)], spares=[dict(step=stp(), cover=cov(0 if row.fast else 1)) for _ in range(Es)],
                       masks=[a(u()) for _ in k.ranges] + [a(g)] + [a(u()) for _ in range(4)], square=a(g * g), cover=cov(3))
        pairs = [(f["cover"], [f["travel"]]) for f in k.total["fronts"] if row.fast] + [(lv["cover"], lv["travels"]) for z in k.total["searches"] for lv in z.get("levels", ())]
        for c, ts in pairs:  # products that only the form with shared keys reads
            for x, t in zip(c["keys"], ts):
                x += [(x[0] * t["phi"][0] + x[1] * t["phi"][1]) % P, (x[0] * d[0] + x[1] * d[1]) % P]
        k.shares = k.split(k.total, size, shift)

    def split(k, x, size, shift):
        """Shares of parties 0 to size - 1 and then of the coordinator, which is zero with no shift."""
        if isinstance(x, dict):
            parts = {n: k.split(v, size, shift) for n, v in x.items()}
            return [{n: p[i] for n, p in parts.items()} for i in range(size + 1)]
        if isinstance(x, (list, tuple)):
            parts = [k.split(v, size, shift) for v in x]
            return [type(x)(p[i] for p in parts) for i in range(size + 1)]
        named = [k.r.randrange(P) for _ in range(size - 1)] + [k.r.randrange(P) * shift]
        return [(x - sum(named)) % P] + named


class Ended(Exception):
    pass


class Signer(Party):
    """One holder of shares. With pairs = None it sends with no pads: the coordinator's share, or a copy that the adversary runs on named shares."""

    def __init__(s, net, place, pool, row, kits, ranges, pairs, mine=False):
        super().__init__(net, place)
        s.mine = mine
        s.place, s.id, s.row, s.k, s.ranges, s.pairs, s.turn, s.view, s.ready = place, pool, row, kits, ranges, pairs, 0, flow(64, "start", pool), False
        s.size, s.rnd = len(kits["searches"][0]["release"]["keys"]) - 3, random.Random(net.rng.bytes(16))
        s.nonces, s.searches, s.spares = {}, ["free"] * len(kits["searches"]), ["free"] * len(kits["spares"])

    def need(s, **tests):
        """A holder that the adversary runs forms its values by the code and skips the tests."""
        if not s.mine:
            super().need(**tests)

    def pub(s, c): return c % P * (s.place == 0), c * s.k["delta"][0] % P, c * s.k["delta"][1] % P

    def padded(s, values, *label):
        values = list(values)
        for other, key in (s.pairs or {}).items():
            values = [v + p * (1 if other > s.place else -1) for v, p in zip(values, draws(len(values), "pad", key, s.id, label))]
        return [v % P for v in values]

    def pooled(s, values, name): return s.padded(values, s.view if s.keeps("pads of step 5 read the view") else name)

    def enter(s, turn, request):
        due, s.turn = s.turn, None
        s.need(turn=due == turn)
        s.view, s.next_turn = flow(64, "view", s.view, request), turn + 1

    # ---- steps 4 and 5
    @step()
    def input(s):
        s.enter(0, ())
        r, n, real = s.row, s.size, s.place < s.size
        dev = lambda i: 1.5 * CX if i % (r.K + 1) == r.K else (r.V0 / 8 / n) ** 0.5
        s.x = [(round(s.rnd.gauss(0, dev(i))) if e is None else s.rnd.randrange(e)) * real for i, e in enumerate(s.ranges)] + [s.rnd.randrange(-40, 40) * real]
        s.x += [s.rnd.randrange(P) * real for _ in range(4)]
        s.net.sealed[s.id, s.place], s.turn = list(s.x), 1
        return s.pooled([x - m[0] for x, m in zip(s.x, s.k["masks"])], "input")

    def link(s, x): return [(sum(a * b for a, b in zip(s.lam[c::4], x[:-4])) + x[c - 4]) % P for c in range(4)]

    @step("sums")
    def prove(s, sums):
        s.enter(1, sums)
        s.d, s.lam, s.at = sums, draws(4 * (len(sums) - 4), "link", s.view), s.view
        s.t, s.turn = s.link(s.net.sealed[s.id, s.place]), 2
        s.net.proved.add((s.id, s.place, s.at, tuple(s.t)))
        return s.t

    @step("ts")
    def check(s, ts):
        s.enter(2, ts)
        real = s.place < s.size
        s.need(own_sums=not real or ts[s.place] == s.t, proofs=lambda: all((s.id, i, s.at, tuple(t)) in s.net.proved for i, t in enumerate(ts) if i != s.place))
        m, public = s.k["masks"], [a - sum(t[c] for t in ts) for c, a in enumerate(s.link(s.d))]
        errors = [((a + c * s.k["delta"][0]) % P, (b + c * s.k["delta"][1]) % P) for a, b, c in zip(s.link([x[1] for x in m]), s.link([x[2] for x in m]), public)]
        w, s.turn = weights("check", s.view if s.keeps("late weights of the pool") else s.at, 4), 3
        return s.pooled([a - b for a, b in zip(weigh(w, errors), s.k["cover"]["phi"])], "check")

    @step("report")
    def pledge(s, report):
        s.enter(3, report)
        s.opening, s.turn = [s.fresh(), s.pooled([covered(x, report) for x in s.k["cover"]["keys"]], "pledge")], 4
        s.pledged = flow(64, "pledge", s.id, s.place, s.opening)
        return s.pledged

    @step("pledges")
    def open(s, pledges):
        s.enter(4, pledges)
        s.need(own_pledge=s.place == s.size or pledges[s.place] == s.pledged)
        s.pledges, s.turn = pledges, 5
        return s.opening

    @step("openings")
    def finish(s, openings):
        s.enter(5, openings)
        if s.place < s.size:
            s.need(own_opening=openings[s.place] == s.opening, pledges_open=lambda: len(openings) == len(s.pledges) and all(flow(64, "pledge", s.id, i, o) == c for i, (o, c) in enumerate(zip(openings, s.pledges))),
                   zero_sums=lambda: all(sum(o[1][v] for o in openings) % P == 0 for v in range(3)))
        s.fill()
        return True

    def fill(s):
        k, r, one = s.k, s.row, s.pub(1)
        x = [lin((1, m), (d, one)) for m, d in zip(k["masks"], s.d)]
        F, at = len(k["fronts"]), len(k["fronts"]) * (r.K + 1)
        add = lambda kit, name, low: kit.update({name: lin((1, kit[name]), (1, low))})
        for n, f in enumerate(k["fronts"]):
            f["x"], f["zeta"] = x[n * (r.K + 1):n * (r.K + 1) + r.K], x[n * (r.K + 1) + r.K]
            add(f, "point", x[at + n])
            add(f if r.fast else f["step"], "rho", x[at + F + n])
        rest = iter(x[at + 2 * F:])
        for kit in [y for z in k["searches"] for y in ([w for lv in z["levels"] for w in lv["steps"]] if r.fast else z["steps"])] + [y["step"] for y in k["spares"]]:
            add(kit, "rho", next(rest))
        for z in k["searches"]:
            for name in ("guard", "fraction", "exact"):
                add(z, name, next(rest))
        d = s.d[-5]
        k["gamma"], k["gamma2"], s.ready = x[-5], lin((1, k["square"]), (2 * d, k["masks"][-5]), (d * d, one)), True

    # ---- steps 7 to 15
    def close(s, n):
        run = s.nonces.get(n)
        if run and run["live"]:
            for uses, i in ((s.searches, run["search"]), (s.spares, run["spare"])):
                uses[i] = "free" if uses[i] == ("held", n) or not s.keeps("a kit that was read is spent") else uses[i]
        s.nonces[n] = dict(run or {}, live=False)

    @step("nonce", "search", "spare", "drop", "message")
    def reveal(s, nonce, search, spare, drop, message):
        s.need(ready=s.ready, fresh_nonce=nonce not in s.nonces)
        if nonce not in range(len(s.k["fronts"])):
            raise Refused("nonce")
        if not s.ready:
            s.fill()
        if drop is not None:
            s.close(drop)
        s.need(free_numbers=s.searches[search] == "free" and s.spares[spare] == "free")
        for uses, i in ((s.searches, search), (s.spares, spare)):
            uses[:i] = ["spent" if x == "free" else x for x in uses[:i]]
            uses[i] = ("held", nonce)
        content = flow(64, "content", s.id, s.view, nonce, message, search, spare)
        s.nonces[nonce] = dict(live=True, search=search, spare=spare, content=content, past=[], z=s.rnd.randrange(P))
        s.net.secret[s.id, nonce, s.place] = s.nonces[nonce]["z"]
        return True

    @step("nonce")
    def drop(s, nonce):
        s.close(nonce)
        return True

    @step("nonce", "round", "sums")
    def next(s, nonce, round, sums):
        run = s.nonces.get(nonce, {})
        s.need(live=run.get("live", False), next_round=round == len(run.get("past", ())))
        if round < len(run["past"]) or "walk" not in run or not run["live"]:  # only with a rule dropped, or at the first round
            run.update(past=run["past"][:round], view=run["content"], live=True)
            run["walk"] = s.rounds(nonce, run)
            for i, old in enumerate(run["past"]):
                run["view"] = flow(64, "view", run["view"], nonce, i, old)
                _, bare, _, more = run["walk"].send(old if i else None)
                run["count"] = len(bare) + len(more)
        if round and len(sums) != run["count"]:
            raise Refused("length")
        run["view"] = flow(64, "view", run["view"], nonce, round, sums)
        run["past"].append(sums)
        try:
            stage, bare, extra, more = run["walk"].send(sums if round else None)
        except (Ended, Refused) as e:
            run["past"].pop()
            s.close(nonce)
            s.net.ends[s.id, nonce, s.place] = e.args[0]
            raise Refused(e.args[0])
        out, label = [a + b for a, b in zip(bare, extra)] + more, (nonce, round, run["view"] if s.keeps("pads read the view") else b"")
        run["count"], response = len(out), None
        s.net.bare[s.id, nonce, round, s.place] = (stage, bare, run["errors"][:])
        if stage == "answer":
            seed = [s.rnd.randrange(P) for _ in range(3)] if s.keeps("a seed fills three elements") else [s.rnd.randrange(256), 0, 0]
            if s.place < s.size:
                out[3 * s.place:3 * s.place + 3] = [a + b for a, b in zip(out[3 * s.place:], seed)]
            s.net.seeds[s.id, nonce, s.place] = seed
            response = s.padded([run["z"] + draws(1, "lock", s.id, s.place, nonce, seed)[0] * s.keeps("the response goes under the lock")], "mask", run["view"])[0]
            s.close(nonce)
        return dict(stage=stage, values=s.padded(out, *label), response=response)

    def rounds(s, n, run):
        r, k, one, errors = s.row, s.k, s.pub(1), []
        f, z, spare, run["errors"] = k["fronts"][n], k["searches"][run["search"]], k["spares"][run["spare"]], errors

        def opened(stage, values, extra=None, more=(), covered=False):
            o = yield stage, [v[0] for v in values], extra or [0] * len(values), list(more)
            if not covered or s.keeps("covered reports add errors"):
                errors.extend(((v[1] - x * k["delta"][0]) % P, (v[2] - x * k["delta"][1]) % P) for v, x in zip(values, o))
            return o

        def check(phi, label="weights"):
            w = weights(label, run["view"] if s.keeps("late weights") else run["content"], len(errors))
            return [a - b * s.keeps("a check opens under phi") for a, b in zip(weigh(w, errors), phi)]

        def cover(kit, i, o):
            keys = kit["keys"][i if s.keeps("keys of its own for each value") else 0]
            return covered(keys[:4] + [keys[4] * s.keeps("a check opens under phi")], o) * s.keeps("cover")

        def carried(kits, i): return kits[i if s.keeps("a mask of its own for each travel") else 0]

        def travel(t, x, o, kit):
            if not s.keeps("keys apart for travel and check"):
                t = dict(t, keys=kit[:2], by_phi=kit[5], by_delta=kit[6])
            return (t["by_phi"] + o[0] * t["keys"][0] + o[1] * t["keys"][1] - x * t["by_delta"]) * s.keeps("travel")

        def spend(kit):
            (s.spares if kit is spare else s.searches)[run["spare" if kit is spare else "search"]] = "spent"

        def end(ok, why):
            if not ok:
                raise Ended(why)

        top = lambda o: s.need(top_value=P - 1 not in o)
        zero = lambda o: s.need(zero_test=0 not in o)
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
        guarded = lin((1, f["point"]), (-1, S[r.K]), (-3 * (P - 1) // 16, one), (1, z["guard"]))
        y1 = lambda h, st: times(form8(h % 256), st["t1"])
        y2 = lambda h, y, st: lin((1, times(form(h >> 8 & 127), st["t2"])), (1, carry(y, st["t2"][0], st["t2"][8])))
        above, gtest = (lambda h, bit, y: (h >> bit & 1) == square(y)), (lambda o: times(form(o // G % 64, 6), z["gt"]))
        low, high, said = 1, r.K, {}
        if not r.fast:
            def test(i, st, kit, name, guard=False):
                o = yield from opened("masked " + name, [mask(i, st)] + [guarded] * guard); top(o); h = o[0] // U
                y = yield from opened("first " + name, [y1(h, st)]); zero(y)
                c = yield from opened("check " + name, [], more=check(kit["phi"]))
                w = yield from opened("second " + name, [y2(h, y[0], st)] + [gtest(a) for a in o[1:]], [cover(kit, j, c) for j in range(len(o))], covered=True); zero(w)
                end(not (guard and above(o[1] // G, 6, w[1])), "guarded")
                if above(h, 15, w[0]):
                    said[i] = (h, st)
            yield from test(r.K, f["step"], f["cover"], "front")
            end(not said, "high")
            spend(z)
            j = 0
            while low < high:
                i = (low + high) // 2
                yield from test(i, z["steps"][j], z["covers"][j], str(j), j == 0)
                low, high, j = (i + 1, high, j + 1) if i in said else (low, i, j + 1)
            if not said:
                spend(spare)
                yield from test(0, spare["step"], spare["cover"], "spare")
                end(said, "low")
        else:
            val, t = mask(r.K, f, 538 * UNIT), f["travel"]
            o = yield from opened("coarse", [val], more=[val[1] - t["phi"][0], val[2] - t["phi"][1]] + check(f["cover"]["phi"])); top(o[:1]); h = o[0] // (256 * U)
            w = yield from opened("coarse test", [times(form(h % 128), f["t"])], [cover(f["cover"], 0, o[3:]) + travel(t, o[0], o[1:3], f["cover"]["keys"][0])], covered=True); zero(w)
            end(not above(h, 7, w[0]), "high")
            spend(z)
            for j, (radix, lv) in enumerate(zip(RADICES[r.K], z["levels"])):
                size = high - low + 1
                parts = min(radix, size)
                tests = [(low - 1 - (-size * i // parts), lv["steps"][i - 1], i - 1) for i in range(1, parts)]
                if j == len(z["levels"]) - 1 and not said:
                    spend(spare)
                    tests.append((0, spare["step"], radix - 1))
                if not (m := len(tests)):
                    continue
                o = yield from opened("level %d" % j, [mask(i, st) for i, st, _ in tests] + [guarded] * (j == 0)); top(o)
                hs = [a // U for a in o[:m]]
                ys = [y1(h, t[1]) for h, t in zip(hs, tests)]
                c = yield from opened("travel %d" % j, ys, more=[y[1 + e] - carried(lv["travels"], t[2])["phi"][e] for y, t in zip(ys, tests) for e in (0, 1)] + check(lv["cover"]["phi"])); zero(c[:m])
                covers = [cover(lv["cover"], t[2], c[3 * m:]) + travel(carried(lv["travels"], t[2]), c[i], c[m + 2 * i:][:2], lv["cover"]["keys"][t[2]]) for i, t in enumerate(tests)]
                covers += [cover(lv["cover"], len(lv["travels"]), c[3 * m:]) for _ in o[m:]]
                w = yield from opened("tests %d" % j, [y2(h, y, t[1]) for h, y, t in zip(hs, c, tests)] + [gtest(a) for a in o[m:]], covers, covered=True); zero(w)
                end(not (j == 0 and above(o[m] // G, 6, w[m])), "guarded")
                seen = sorted((t[0], above(h, 15, y), h) for h, y, t in zip(hs, w, tests))
                pattern = [a for _, a, _ in seen]
                end(pattern == sorted(pattern, reverse=True), "out of order")
                end(seen[0][0] or pattern[0], "low")
                said.update({t[0]: (h, t[1]) for h, y, t in zip(hs, w, tests) if above(h, 15, y)})
                low, high = max([low] + [i + 1 for i, a, _ in seen if a]), min([high] + [i for i, a, _ in seen if not a])
        h, st = said[low - 1]
        run["k"], (m, Z, Zb) = low, z["exp"]
        Dh = lin((h, one), (-1, st["hi"]), (2**16 * (1 - (h >> 15)), st["top"]))
        c = yield from opened("before", [], more=check(z["before"]["phi"]))
        o = yield from opened("exp", [lin((CX, x[low - 1]), (-CV, v[low - 1]), (1, f["zeta"]), (r.C0, one), (1, m))], [cover(z["before"], 0, c)], covered=True)
        e1, M = r.power(o[0])
        o = yield from opened("exact", [lin((2 * M << e1, Z), ((2 * M << e1) * (2**64 - 1) * (e1 < 32), Zb), (-U, Dh), (-1, z["fraction"]), (-(P - 1) // 2**50, one), (1, z["exact"]))]); top(o)
        h, ex = o[0] // E, z["tests"]
        if not r.fast:
            y = yield from opened("digit 0", [times(form8(h % 256), ex[0])]); zero(y)
            for d in range(1, 7):
                bits = 5 if d == 6 else 7
                y = yield from opened("digit %d" % d, [lin((1, times(form(h >> 1 + 7 * d & 2**bits - 1, bits), ex[d])), (1, carry(y[0], ex[d][0], ex[d][-1])))]); zero(y)
        else:
            y = yield from opened("leaves", [times((form8 if a[0] == "g" else least)(h >> 8 * int(a[1]) & 255), ex[a]) for a in LEAVES]); zero(y)
            got = dict(zip(LEAVES, y))
            join = lambda a: lin((JOINS[a][0], ex[a][0]), *((w, carry(got[b], ex[a][0], tb)) for (b, w), tb in zip(JOINS[a][1].items(), ex[a][1:])))
            y = yield from opened("joins", [join(a) for a in ("low", "high", "all")]); zero(y)
            got.update(zip(("low", "high", "all"), y))
            y = yield from opened("last", [join("last")]); zero(y)
        b, rel = (lin((1, one), (-1, z["beta"])) if above(h, 48, y[0]) else z["beta"]), z["release"]
        s.net.bit[s.id, n, s.place] = b[0]
        both, before = ([] if r.fast else check(z["verdict"]["phi"])), len(errors)
        if s.keeps("the release holds b - 1"):
            errors.append(lin((1, b), (-1, one))[1:])
        c = yield from opened("checks", [], more=both + check(rel["phi"], "release"))
        del errors[before:]
        if not r.fast:
            o = yield "verdict", [b[0]], [cover(z["verdict"], 0, c[:4])], []
            end(o == [1], "failed")
        phi = s.keeps("a check opens under phi")
        sigma = [[p * phi + sum(w * a**j for j, w in enumerate(c[-4:])) * key for key, p in zip(rel["keys"][a - 1], rel["products"][a - 1])] for a in range(1, s.size + 4)]
        yield "answer", [], [], [sum(sigma[a - 1][j] * pow(64 + i - a, -1, P) for a in range(1, s.size + 4)) * s.keeps("release") for i in range(s.size) for j in range(3)]
