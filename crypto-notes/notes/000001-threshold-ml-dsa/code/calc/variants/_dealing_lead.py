"""The dealer, the coordinator, the clear signer of the judge and the tools of a lying coordinator, for stateless_dealing_inputs.py."""
from itertools import combinations

from _dealing_party import *
from _seeded_tools import solved, swap

ONE, TWO = base.ONE, ("rules with other constants", 4096)      # the second version moves the centre of the nonce, for which the narrower box leaves room
OURS = {"V ver", "seed dealt", "seed apart", "range", "thresholds", "digest seed", "dealers", "residue bits", "masks late", "value V", "value place", "below q", "bit role", "entry Z", "T bits", "U fits", "U zero", "U mask", "U theta",
        "U own gamma", "U gamma header", "U from one", "reduce all", "slot late", "slot V", "place whole", "psi slot", "one slot", "hints", "b0", "E fits",
        *("zeta " + k for k in ("ver", "kid", "mu", "attempt")), *("check %d" % k for k in range(1, 5))}


class Met(set):
    def add(m, rule): rule in OURS and set.add(m, rule)      # the other rules are those of the base, which its own toy plays, and the place in labels, which stateless_dealing_full.py plays


class World(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.p, n.code, n.met, n.zero, n.high = Dims(full), ONE, Met(), (), ()

    def born(n, form, C=(2, 3), like=None):
        n.form, n.C, n.P, p = form, tuple(C), n.P if like else {j: Dealer(n, j, j in C) for j in ALL}, n.p
        n.good, rnd = [j for j in ALL if j not in C], lambda k: n.rng.integers(0, Q, k)
        d = dict(s1=n.rng.integers(-4, 5, p.nl) % Q, s2=n.rng.integers(-4, 5, p.nk) % Q, rho=n.rng.bytes(32), k=rnd(p.rank * (256 if p.full else 2)))
        d.update({x: like[x] for x in ("s1", "s2", "rho", "k")} if like else {})
        d["t"], pairs = (p.A(d["rho"], d["s1"]) + d["s2"]) % Q, {x: n.rng.bytes(32) for x in combinations(ALL, 2)}
        pub, poly = dict(parties=ALL, form=form, rho=d["rho"], t=d["t"], salt=n.rng.bytes(32)), [[rnd(len(d[x])) for _ in range(F)] for x in ("s1", "k")]
        share = lambda x, co, j: (x + sum(c * j ** (k + 1) for k, c in enumerate(co))) % Q
        for j, x in n.P.items():
            x.expect(b"dealer", ALL, form)
            d["kid"] = x.take(link=b"dealer", pub=pub, share=share(d["s1"], poly[0], j), k=share(d["k"], poly[1], j), pairs={i: pairs[min(i, j), max(i, j)] for i in ALL if i != j}, seed=n.rng.bytes(32))
        n.key = dict(d, pairs=pairs, form=form)
        return n

    def approve(n, msg, ctx=b""): return [x.approve(n.key["kid"], ctx, msg) for x in n.P.values()] and msg
    def rec(n, j): return n.P[j].disk[n.key["kid"]][0]
    def label(n, msg, a=0, ctx=b""): return n.P[1].names(n.rec(1), {}, ctx, msg, a)
    def falls(n, s1): return s1 is not None and np.array_equal(s1 % Q, n.key["s1"])

    def valid(n, msg, sig, ctx=b""):
        return n.p.valid(n.key["rho"], n.key["t"], ctx, msg, sig) and (n.p.full or sum(sig[2]) <= n.p.omega)

    def zeta(n, k, c, a=0): return zeta(n.p, k, c["label"], "zeta place" not in n.drop, n.zero if a == 0 else ())

    def clear(n, msg, a=0, ctx=b""):
        """The signer in the clear, for the judge and for the choice of messages."""
        p, key, c = n.p, n.key, n.label(msg, a, ctx)
        z = n.zeta(key["k"], c, a)
        y = P8 * z // Q - P8 // 2 + c["move"]
        w = p.A(key["rho"], y % Q)
        w1 = high_bits(w)
        ct = challenge(c["mu"], w1)
        resp, r = y + centre(p.turn(p.ball(ct), key["s1"])), (w - p.turn(p.ball(ct), key["s2"])) % Q
        norms = np.abs(resp).max() <= p.arc and np.abs(centre(r - high_bits(r) * 2 * G2)).max() < G2 - BETA and (high_bits(r) == w1).all()
        hints = int(p.hint(key["rho"], key["t"], ct, w1, resp % Q).sum())
        return dict(zeta=z, y=y, s=((Q - 1) // 2 - 16 * w) % Q, norms=bool(norms), hints=hints, ok=bool(norms and hints <= p.omega), z=resp)

    def pick(n, want=lambda n, m: n.clear(m)["ok"], count=1):
        """Messages with a wanted property, which all parties then approve."""
        out = []
        for t in range(2000):
            if want(n, b"message %d" % t):
                out.append(n.approve(b"message %d" % t))
                if len(out) == count:
                    return out


class Run(base.Run):
    def __init__(r, n, msg, a=0, ctx=b"", say=None):
        super().__init__(n, msg, a, ctx, say)
        r.ops = {}      # the kind of each round, as a corrupt party sees it

    def step(r, **kw):
        ok = super().step(**kw)
        if r.n.p.full:
            for x in r.n.P.values():
                x.mem = dict(list(x.mem.items())[-2:])
            r.ans = {k: v for k, v in r.ans.items() if k >= r.at}
        return ok

    def state(r, c, k=None):
        V = r.known[c][1] if k is None else r.cook[k + 1][c][1]
        return next(st for (_, v), st in r.P[c].mem.items() if v == V)

    def last(r):
        c = r.n.C[0]
        return next(st for st in reversed(r.P[c].mem.values()) if st["plan"][0] == ("end",) and st["r"] == r.at)["op"][1]

    def assemble(r, m):
        if len(m) > F:
            x, v, key = r.last(), at(dict(list(m.items())[:F + 1]), 0), r.key
            r.z, r.ct = centre(v), x["ct"]
            return r.n.p.seal(key["rho"], key["t"], x["ct"], x["w1"], r.z)

    def rounds(r, kind, sub="use"):
        """The rounds of a finished run in which a step of this kind was sent."""
        sts = {k: r.state(r.n.C[0], k - 1) for k in r.cook}
        return [k for k, st in sts.items() if st["op"][0] == kind and st["plan"][0] == (sub,)]

    def plains(r): return [k for k in r.rounds("mul") if len(r.state(r.n.C[0], k - 1)["op"][2])]
    def plain(r, k): return r.vals[k][len(r.state(r.n.C[0], k - 1)["op"][1]):]
    def ball(r): return r.n.p.ball(r.ct)


def sign(n, msg, ctx=b"", forget=0, upto=30, rej=None, first=0):
    """The honest coordinator. Gives the signature, the number of the attempt and the runs."""
    rej, runs = rej or {j: {} for j in ALL}, []
    for a in range(first, upto):
        r = Run(n, msg, a, ctx)
        r.rej = rej
        while forget and [x.restart() for x in n.P.values() if n.rng.random() < forget] is not None and r.step():
            pass
        out = r.end()
        runs.append(r)
        if out != "rejected":
            return out, a, runs
        [rej[j].update({a: r.ans[r.at + 1][j]["rejected"]}) for j in ALL]
    return None, upto, runs
