"""A corrupt coordinator with f cheaters against robust Frazil with no clock. It holds all seeds but one, reads each honest message as an equation in the pieces
of this seed, and opens whatever chain, body or lock the equations give. Tags tell it whether a key is right."""
from _robust_no_clock_desk import *


def inverse(R, a):
    if R.m:
        return pow(a, -1, R.m)
    u, v, x, y = a, 2 ** 256 | 0x425, 1, 0
    while u != 1:
        t = u.bit_length() - v.bit_length()
        if t < 0:
            u, v, x, y, t = v, u, y, x, -t
        u, x = u ^ v << t, x ^ y << t
    return kmul(x, 1)


class Spy:
    def __init__(a, land):
        a.land, a.W, a.C, a.net = land, land.W, land.corrupt, land.net
        a.seeds = {U: k for j in a.C for U, k in land.p[j].seeds.items()}
        a.own = {j: Points(a.W, j, land.p[j].seeds, land.p[j].lanes, land.p[j].gam) for j in a.C}
        a.part = {j: Points(a.W, j, a.seeds) for j in a.W.all}
        a.rec, a.piv, a.wait, a.runs, a.z, a.n = {}, {"K": {}, "P": {}}, [], [], {}, 0

    def batch(a, attempts, kits, coins, P=None, slot=None):
        got = a.land.batch(P or a.W.all, attempts, kits, coins, slot)
        a.rec.update(got)
        return [[x for x in got if x[1] == kind] for kind in ("attempt", "kit", "coin")]

    def reduce(a, R, row):
        row, piv = {k: v for k, v in row.items() if v}, a.piv[R.name]
        while True:
            k = next((k for k in row if k in piv), None)
            if k is None:
                return row
            t = row[k]
            for x, v in piv[k].items():
                row[x] = R.sub(row.get(x, 0), R.mul(t, v))
            row = {x: v for x, v in row.items() if v}

    def learn(a, R, row):
        """row: variable -> factor, with the constant under None. The sum is zero."""
        row = a.reduce(R, row)
        k = min((k for k in row if k is not None), key=lambda k: k[0] == "bit", default=None)
        if k is not None:
            t = inverse(R, row[k])
            a.piv[R.name][k] = {x: R.mul(t, v) for x, v in row.items()}
        return k is not None

    def known(a, R, form):
        row = a.reduce(R, form)
        return row.get(None, 0) if row.keys() <= {None} else None

    def point(a, d, j):
        """The point of a wire at j, or its value if j is None, as a form in hidden pieces."""
        if d[0] == "num":
            if j is None:
                return {d: 1}
            return {d: RP.wt(a.C, j, 0), None: sum(lagrange(u, a.C + (0,), PP, j) * a.own[u].point(d) for u in a.C) % PP}
        R, hid = RINGS[d[1]], a.C not in a.seeds and not set(d[3]) & set(a.C)
        if j is None:
            return {None: a.part[1].mine(d), (d[0], d[2]): int(hid)}
        return {None: a.part[j].point(d), (d[0], d[2]): R.wt(a.C, j, d[4]) if hid else 0}

    def wire(a, R, w, j):
        out = {None: w[1]}
        for c, d in w[0]:
            for k, v in a.point(d, j).items():
                out[k] = R.add(out.get(k, 0), R.mul(c, v))
        return out

    def value(a, d): return a.known(RINGS[d[1]] if d[0] != "num" else RP, a.point(d, None))

    def row(a, x, j, m):
        """The equation of an element, if one factor of each product is known."""
        R, X, Y, lin, const, _ = x
        out = a.wire(R, (lin, R.sub(const, m)), j)
        for u, v in zip(X, Y):
            u, v = a.wire(R, u, j), a.wire(R, v, j)
            t = a.known(R, v)
            t, u = (t, u) if t is not None else (a.known(R, u), v)
            if t is None:
                return None
            for k, y in u.items():
                out[k] = R.add(out.get(k, 0), R.mul(t, y))
        return out

    def see(a, run, els, terms):
        for x, m in els.items():
            run["el"][x] = m
            a.wait.append((terms[x], run["j"], m))

    def start(a, who, coin, pos, msg=None, approve=True, say=None, **more):
        """List at the honest parties who. Gives a run for each, or None if one refuses."""
        a.n += 1
        W, msg, out = a.W, msg or b"message %d" % a.n, []
        a.land.approve(msg, who if approve else ())
        S_ = tuple(j for j in W.all if all(j in a.rec[x]["prep"] for p in pos for x in tuple(p) + (coin,))) if "owners" not in more or W.on("owners") else more["owners"]
        for j in who:
            got = a.land.p[j].start(kid=W.kid, msg=msg, coin=coin, pos=pos, **more)
            if got is None:
                return None
            V = W.view(a.rec, S_, more.get("mu") if more.get("mu") and not W.on("mu") else message_representative(W.K.pk, msg), coin, pos)
            out.append(dict(j=j, V=V, el={}, got=[], open={}, msg=say or msg))
            a.see(out[-1], got, W.terms(V, j, only=-1))
        a.runs += out
        return out

    def next(a, runs, count, reply, **more):
        for r in runs:
            got = a.land.p[r["j"]].next(coin=r["V"]["coin"], count=count, reply=reply, **more)
            if type(got) is not dict:
                return False
            r["V"]["at"] = more["at"] if more and not a.W.on("next positions") else r["V"]["at"]
            r["V"]["last"] = r["V"]["last"][:len(reply)]
            a.W.advance(r["V"], reply, count)
            r["got"].append(got)
            a.see(r, got["clear"], a.W.terms(r["V"], r["j"], only=len(r["got"]) - 1))
        return True

    def think(a):
        """Draws all that follows."""
        more = True
        while more:
            more, wait, a.wait = False, a.wait, []
            for x, j, m in wait:
                row = a.row(x, j, m)
                a.wait += [(x, j, m)] * (row is None)
                more |= row is not None and a.learn(x[0], row)
            for r in a.runs:
                more |= a.open(r)

    def summed(a, r, name, at):
        """A value from 2f + 1 points on the view of r."""
        d, V = r["V"]["steps"][len(r["got"]) - 1]["d"] if r["got"] else None, r["V"]
        same = lambda s: [x["d"] for x in s["V"]["steps"] if name[1] in x["now"]] == [x["d"] for x in V["steps"] if name[1] in x["now"]]
        pts = {s["j"]: s["el"][name] for s in a.runs if name in s["el"] and same(s)}
        pts.update({u: p.term(a.W.terms(V, u)[name]) for u, p in a.own.items()} if len(pts) > a.W.f else {})
        return RK.at(dict(list(pts.items())[:a.W.T]), at) if len(pts) >= a.W.T else None

    def seed(a, r, i, d, b, l):
        """k^b of l for position i on the view of r."""
        s, t = (a.point(a.W.key(r["V"], x, d, i, l), None) for x in ("sigma", "delta"))
        return {k: s.get(k, 0) ^ (t.get(k, 0) if b else 0) for k in s.keys() | t.keys()}

    def guess(a, form, test):
        """The value of a form, with a try of both values for each piece of one bit."""
        row = a.reduce(RK, form)
        bits = [k for k in row if k is not None]
        if all(k[0] == "bit" for k in bits) and len(bits) < 5:
            for n in range(2 ** len(bits)):
                v = row.get(None, 0) ^ RK.sum(row[k] for t, k in enumerate(bits) if n >> t & 1)
                if test(v):
                    return v

    def open(a, r):
        W, V, j, more, ch = a.W, r["V"], r["j"], False, None
        for n, (st, got) in enumerate(zip(V["steps"], r["got"])):
            d = st["d"]
            if st["first"]:
                x = a.value(W.key(V, "xi", d, 0, j)) if W.on("xi in chain") else 0
                ch = None if x is None else H("chain", V["d1"], j, x)
            if st["now"] and ch and j in W.keepers(V) and (st["first"] or W.on("new xp")):
                x = [a.value(W.key(V, "xp", d, st["now"][0], j, t)) for t in range(6)]
                ch = None if None in x else H(ch, x)
            for i in st["now"]:
                if ch is None:
                    return more
                x, newest = (d, i), not any(i in y["now"] for y in V["steps"][n + 1:len(r["got"])])      # the view holds cell and elements of the newest body of a position
                if x not in r["open"] and newest:
                    b, cut = got["body"][i], 32 * len(V["S"])
                    data = xor(b, flow(len(b), "body", d, i, ch))
                    r["open"][x], more = data[cut:], True
                    a.see(r, {("seed", i, l): v for l, v in zip(V["S"], unser(data[:cut], [0] * len(V["S"])))}, W.terms(V, j, only=n))
                if ("b", x) not in r and j in V["S"] and newest:
                    k = a.summed(r, ("seed", i, j), V["slot"][i])
                    for b in (0, 1) if k is not None else ():
                        if tag(d, i, j, "k%d" % b, k) == got["tags"][i][b]:
                            r["b", x], more = b, True
                            a.learn(RK, a.wire(RK, ([(1, ("w", "K", ("bm", V["pos"][i][1], V["cell"][i]), (), V["slot"][i]))], V["eb"][i] ^ b), None))
                k0, k1 = (a.guess(a.seed(r, i, d, b, j), lambda v: tag(d, i, j, "k%d" % b, v) == got["tags"][i][b]) for b in (0, 1))
                if k1 is not None and ("k1", x) not in r and x in r["open"]:
                    z, r["k1", x], r["k1", i] = r["open"][x], k1, k1
                    r["z", i] = np.frombuffer(xor(z, flow(len(z), "lock", d, i, j, k1)), np.int64) % Q
                ch = H(ch, 0) if not W.on("reject key in chain") else None if k0 is None else H(ch, k0)
        return more

    def coin(a, runs):
        a.think()
        x = [a.value(("w", "K", ("kappa", runs[0]["V"]["coin"], t), (), 0)) for t in (0, 1)]
        return None if None in x else x

    def number(a, r, i):
        a.think()
        x = a.value(a.W.num(r["V"], i))
        return None if x is None else (x + r["V"]["const"][i]) % PP

    def numbers(a, runs):
        x = [a.number(runs[0], i) for i in runs[0]["V"]["last"]]
        return None if None in x else x

    def play(a, who, coin, pos, kappa=lambda x: x, D=lambda x: x, **more):
        """List, Mask and Release on all positions, with replies that may be changed."""
        runs = a.start(who, coin, pos, **more)
        k = runs and a.coin(runs)
        if not (k and a.next(runs, len(pos), kappa(k))):
            return None
        x = a.numbers(runs)
        if not (x and a.next(runs, 0, D(x))):
            return None
        a.think()
        return runs

    def cheat(a, V, i): return {u: a.W.bundles(p.resp(V["pos"][i][0], V["cw"][i][0]), u) for u, p in a.own.items()}

    def response(a, runs, i):
        """mu + c s1, from the points that have opened on one challenge."""
        a.think()
        zs = {r["j"]: r["z", i] for r in runs if ("z", i) in r}
        if len(zs) <= a.W.f:
            return None
        zs.update(a.cheat(runs[0]["V"], i))
        return Desk.lanes(a, dict(list(zs.items())[:a.W.T]))

    def signature(a, runs, i):
        z, V = a.response(runs, i), runs[0]["V"]
        return None if z is None else a.W.K.finish(runs[0]["msg"], z + a.rec[V["pos"][i][0]]["e"] + V["pick"][i][0], *V["pick"][i][1:4])

    def show(a, runs, i, **more): return all([a.land.p[r["j"]].show(coin=r["V"]["coin"], i=i, key=r.get(("k1", i), 1), **more) for r in runs])
