"""The ideal parts of pick_hard_toy.py: the engine of Premise E with the key of Premise M, and the batch proof of Premise B."""
from _inputs_kit import H
from _pick_hard_field import *

LOWS = dict(point=UNIT, step=U // 16, guard=GUARD, fraction=524243, exact=524243)


class Ideal:
    def __init__(e, net, judge, core, counts, elements):
        e.net, e.judge, e.core, e.counts, e.made, e.true, e.delta = net, judge, core, counts, {}, set(), {}
        e.points = -(-elements * core.T // 3) + 3
        e.steps = core.K.bit_length() - 1

    def lows(e):
        f, s, p = e.counts
        return ([("f", n, k) for n in range(f) for k in ("point", "step")] + [("s", n, k) for n in range(s) for k in ["step %d" % i for i in range(e.steps)] + ["guard", "fraction", "exact"]]
                + [("p", n, "step") for n in range(p)])

    def kits(e, sid, i):
        if sid not in e.made:
            e.made[sid] = e.make(sid)
        return e.made[sid][i]

    def make(e, sid):
        T, c, rng, out = e.core.T, e.core, e.net.rng, [{} for _ in range(e.core.T)]
        big = lambda: int.from_bytes(rng.bytes(16), "little") % P
        bits = lambda n: [int(b) for b in rng.integers(0, 2, n)]
        num = lambda b: sum(x << i for i, x in enumerate(b))
        split = lambda x: (lambda s: s + [(x - sum(s)) % P])([big() for _ in range(T - 1)])
        D = e.delta[sid] = big(), big()
        for o, d in zip(out, zip(split(D[0]), split(D[1]))):
            o["D"] = d

        def put(name, kind, x, mac=True, parts=None):
            e.judge.name((sid,) + name, kind, x, parts and [(t, (sid,) + n) for t, n in parts])
            ms = zip(split(x * D[0]), split(x * D[1])) if mac else [None] * T
            for o, s, m in zip(out, split(x), ms):
                o[name] = Sh(s, {("v", (sid,) + name): 1} if e.judge.forms else None, m)
            return x

        def mult(at, name, power, by):
            t = put(at + (name,), "hide", pow(big(), 2, P) * 3 ** power % P)
            [put(at + (name, i), "secret", t * b) for i, b in enumerate(by)]

        def cover(at, values):
            phi = [put(at + ("phi", j), "hide", big(), False) for j in range(4)]
            for v in range(values):
                key = [put(at + ("key", v, j), "hide", big(), False) for j in range(4)]
                put(at + ("prod", v), "secret", sum(a * b for a, b in zip(key, phi)), False, [(phi[j], at + ("key", v, j)) for j in range(4)])

        def step(at, values=1):
            b, beta = bits(16), bits(1)[0]
            put(at + ("rho",), "hide", U * num(b) + U // 16 * num(bits(4))); put(at + ("hi",), "secret", num(b)); put(at + ("top",), "secret", b[15])
            mult(at, "t1", beta, b[:8]); mult(at, "t2", b[15], b[8:15] + [beta]); cover(at, values)

        f, s, p = e.counts
        for n in range(f):
            for k in range(c.K):
                for r in ("r", "q"):
                    put(("f", n, r + "2", k), "secret", put(("f", n, r, k), "hide", big()) ** 2)
            put(("f", n, "point"), "secret", UNIT * num(bits(15))); step(("f", n, "step"))
        for n in range(s):
            at = ("s", n)
            [step(at + ("step %d" % i,), 1 + (i == 0)) for i in range(e.steps)]
            b = bits(7); put(at + ("guard",), "hide", GUARD * num(b)); mult(at, "tg", b[6], b[:6])
            j = num(bits(13)); z = TAB[j % 128] * inv(pow(2, j // 128, P)) % P
            put(at + ("m",), "hide", (j * P + 2 ** 12) >> 13); put(at + ("Z",), "secret", z); put(at + ("Zb",), "secret", z * (j >> 12))
            put(at + ("fraction",), "secret", 524243 * num(bits(37)))
            b, beta, lo = bits(49), bits(7), 0
            beta[6] *= "last bit" not in e.net.drop; e.net.met.add("last bit")
            put(at + ("exact",), "hide", CELL * num(b) + 524243 * num(bits(4))); put(at + ("beta",), "bit", beta[6])
            for d, w in enumerate((8, 7, 7, 7, 7, 7, 5)):
                mult(at, "digit %d" % d, beta[d] + (b[48] if d == 6 else 0), b[lo:lo + w] + ([beta[d - 1]] if d else [])); lo += w
            cover(at + ("exp",), 1); cover(at + ("verdict",), 1)
            phi = [put(at + ("release", "phi", j), "hide", big(), False) for j in range(4)]
            for a in range(1, e.points + 1):
                ph = sum(x * a ** j for j, x in enumerate(phi)) % P
                for k in range(3):
                    put(at + ("prod", a, k), "secret", ph * put(at + ("key", a, k), "hide", big(), False), False, [(ph, at + ("key", a, k))])
        [step(("p", n, "step")) for n in range(p)]
        cover(("link",), 3)
        [put(("in", j), "hide", big()) for j in range(f * (c.n + 1) + len(e.lows()) + 4)]
        G = [put(("G", i), "hide", big()) for i in range(c.half)]
        [put(("GG", i, j), "secret", G[i] * G[j]) for i in range(c.half) for j in range(i, c.half)]
        return out

    def prove(e, statement, w):
        """A proof exists for a true statement only. It shows nothing, once for each list, and its length varies."""
        sid, i, view, one, two, shifts, weights, sums = statement
        c, f = e.core, e.counts[0]
        fits = all(list(w["u"][n]) == c.latent(w["gam"], w["g"][n][:-1]) and w["z"][n] == c.dither(w["g"][n][-1]) for n in range(f))
        index = [(a + b) % 2 ** 44 for a, b in zip(w["index"], shifts)]
        fits = fits and abs(c.shell(index, "middle") - [x for g in w["g"] for x in g]).max() < 1e-6 and all(0 <= x < LOWS[k[2].split()[0]] for k, x in zip(e.lows(), w["low"]))
        xs = [x for u in w["u"] for x in u] + w["z"] + w["low"] + w["gam"]
        fits = fits and sums == [(sum(a * x for a, x in zip(ws, xs)) + m) % P for ws, m in zip(weights, w["mu"])]
        if fits and one == H("one", sid, i, w["index"], w["low"], w["gam"], w["mu"], w["salt"]) and two == H("two", sid, i, w["u"], w["z"], w["pepper"]):
            token = H("proof", statement, w["salt"]); token += bytes(token[0] % 9); e.true.add((H(statement), token)); e.judge.proofs[i, one].add(H(statement))
            return token

    def holds(e, statement, token): return (H(statement), token) in e.true
