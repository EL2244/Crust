"""The ideal batch and the parties for moulin_sketches_rounds.py, which plays the forms of Tables 1 and 2 of proofs/moulin-majority-sketches.md."""
from _two_nonces_parties import (CELL, DITHER, GS, KEY, SET, VAR, H, Net, Offsets, P, Party, Q, Refused, centre, controls, deal, flow, gauss, gen, lagrange, noise, np, pick, rd, rising, short, step, times)

ROOT = {P: 7, Q: 5}
big = lambda x: np.asarray(x).astype(object)
red = lambda x, m: (big(x) % m).astype(np.int64)
wide = lambda x: np.stack([x, 0 * x], -1).reshape(*x.shape[:-1], 16)          # K_q inside E_q
fill = lambda x, n: np.concatenate([x, np.zeros((*x.shape[:-1], n - x.shape[-1]), np.int64)], -1)
unit = lambda i, n: np.eye(n, dtype=np.int64)[i]
values = lambda x, shape, m: isinstance(x, np.ndarray) and x.shape == shape and x.min() >= 0 and x.max() < m
weights = lambda c: np.r_[1, c[3], c[4][1:]]


def emul(a, b, m):
    """The product in F_m[X]/(X^n - root), along the last axis."""
    a, b = (big(a), big(b)) if m == P else (np.asarray(a), np.asarray(b))
    n = a.shape[-1]
    return red(sum(a[..., i:i + 1] * (np.concatenate([ROOT[m] * b[..., n - i:], b[..., :n - i]], -1) % m) % m for i in range(n)), m)


def einv(a, m):
    n = len(a)
    rows = [[int(x) for x in emul(a, unit(i, n), m)] + [int(x) for x in unit(i, n)] for i in range(n)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x * pow(rows[i][i], -1, m) % m for x in rows[i]]
        rows = [r if j == i else [(x - r[i] * y) % m for x, y in zip(r, rows[i])] for j, r in enumerate(rows)]
    return np.array(rows[0][n:], np.int64)


def inner(key, w): return emul(key, w.reshape(*w.shape[:-1], *key.shape), Q).sum(-2) % Q


def admitted(v):
    lo = np.arange(120) * CELL
    up, dn = (v - lo) % P, (v - np.minimum(lo + CELL, P) + 1) % P
    return ((SET["window"][0] <= dn) & (dn <= up) & (up < SET["window"][1])).astype(np.int64)


class Engine:
    """The ideal part: a batch whose honest points fit, with the key entered."""

    def __init__(e, net, form, holders, f, n):
        g, b = np.random.default_rng(net.rng.integers(2**62)), net.builds
        word = lambda k: int(g.integers(2**k))
        x, E = gauss(g, VAR**0.5, (n, 2816)), [noise(word) for _ in range(n)]
        r = [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(n)]
        y = np.rint(x / (2 * GS) + g.normal(0, 1, (n, 2816)) * DITHER * ((2 * f + 1) / (f + 1)) ** 0.5).astype(np.int64)
        hat = g.integers(0, Q, (n, 2816))
        e.pub = (y - hat) % Q
        u = np.array([sum(t @ p for t, p in zip(KEY.turn, (GS * z).reshape(11, 256))) for z in x])
        V = np.concatenate([(np.array(E) + r - 14700 * int(KEY.gamma[0]))[:, None], -12 * u, np.tile(-600 * KEY.gamma[1:], (n, 1))], 1) % P
        e.true = dict(V=V, cells=np.array([np.arange(120) == z >> 37 for z in r], np.int64), hat=hat)
        keys = lambda m, d, lock: g.integers(0, m, (n if b("key for each attempt" + lock) else 1, f + 1 if b("key for each sender" + lock) else 1, d))
        if form == "seeds":
            e.true.update(Dw=g.integers(0, Q, (96, 16)), phiw=g.integers(0, Q, (n, 16)), a=g.integers(0, Q, (n, len(holders), 16)), k=keys(P, 8, "")[..., :8 if b("key in the extension") else 1])
        else:
            e.true.update(Dw=g.integers(0, Q, (192, 8)), phiw=g.integers(0, Q, (n, 8)), D=g.integers(0, P, 4), phi=g.integers(0, P, (n if b("mask for each attempt") else 1, 4)),
                          k=keys(P, 6, "; first lock"), k2=keys(Q, 16, "; second lock"))
        pts = {k: deal(g, v, f, holders, P if k in ("V", "cells", "k", "D", "phi") else Q) for k, v in e.true.items()}
        size = dict(k=(n, f + 1, 8 if form == "seeds" else 6), k2=(n, f + 1, 16), phi=(n, 4))
        spread = lambda k, v: np.broadcast_to(fill(v, size[k][-1]), size[k]).copy() if k in size else v
        e.true = {k: spread(k, v) for k, v in e.true.items()}
        e.part = {j: {k: spread(k, v[j]) for k, v in pts.items()} | dict(wpub=KEY.image(e.pub)) for j in holders}

    def v(e, a, c): return int(e.true["V"][a] @ weights(c)) % P
    def b(e, a, v): return int(e.true["cells"][a] @ admitted(v))
    def z(e, a, c): return (e.true["hat"][a, :1280] + times(c[3], KEY.s[:1280])) % Q


def products(B):
    """The local products of the deposit, attempt by attempt, modulo P and modulo q."""
    k, D, n = B["k"], fill(B["D"], 6), len(B["k"])
    each = np.concatenate([emul(k, fill(B["phi"], 6)[:, None], P)[:, :, None], emul(k, D, P)[:, :, None], red(big(k)[:, :, None] * B["cells"][:, None, :, None], P)], 2)
    return dict(DV=red(big(B["V"])[..., None] * B["D"], P), kP=each, Dw=inner(B["Dw"], KEY.image(B["hat"])), kQ=emul(B["k2"], wide(B["phiw"])[:, None], Q))


def lock(kP, k, v, o, Z):
    """A share of the first lock, from additive shares of the deposited products and of the keys."""
    return (kP[:, 0] + emul(k, o, P) - red(big(kP[:, 1]) * v, P) + emul((admitted(v) @ kP[:, 2:] - k) % P, Z, P)) % P


def stream(net, form, ctx, j, a, seeds):
    b = net.builds
    read = [seeds[0][:None if b("whole seed") else 1]] if form == "seeds" else [x for x, rule in zip(seeds, ("stream reads the first seed", "stream reads the second seed")) if b(rule)]
    return short(1280, Q, "z", (ctx, j, a) if b("names in the stream") else 0, np.concatenate(read))


def uniform(n, m, *a):
    """Field elements from a stream as in section 1 of specs/moulin-majority.md: whole bytes, low bits and rejection."""
    size, x = (m.bit_length() + 7) // 8, flow(600, *a)
    reads = [int.from_bytes(x[i:i + size], "little") % 2**m.bit_length() for i in range(0, 600, size)]
    return np.array([y for y in reads if y < m][:n], np.int64)


def seeds(net, form, j, raw, ctx, a):
    """The seeds of sender j for attempt a. With no label of its own, the second seed reads the bytes of the first."""
    b = net.builds
    at = (ctx if b("seed reads the context") else 0, j if b("seed reads the index") else 0, a if b("seed reads the attempt") else 0)
    if form == "seeds":
        return [uniform(8, P, "seed", at, raw)]
    return [uniform(6, P, "seed", at, raw), uniform(16, Q, "second seed" if b("second seed of its own") else "seed", at, raw)]


def gen_z(net, form): return unit(1, 8) if form == "seeds" and net.builds("Z outside") else unit(0, 8) if form == "seeds" else unit(4 if net.builds("Z outside") else 1, 6)


class Signer(Party):
    def __init__(s, net, j, corrupt, store, form):
        super().__init__(net, j, corrupt)
        s.j, s.store, s.form, s.batches, s.phases, s.approvals, s.builds = j, store, form, {}, {}, [], net.builds

    def held(s, ok):
        if not ok:
            raise Refused("held")

    def pad(s, S, m, shape, rule, *label):
        """One stream for each pair. With the rule dropped, the values of all senders lie on one place."""
        out, cut = np.zeros(shape, np.int64), rule and not s.builds(rule)
        for l in set(S) - {s.j}:
            x = gen(s.store["pair"][l], m, label).integers(0, m, shape)
            x = np.broadcast_to(x[:, :1], shape) if cut else x
            out = (out + x if l > s.j else out - x) % m
        return out

    @step("bid", "form", "holders", "n")
    def task(s, bid, form, holders, n):
        s.held(bid not in s.batches and form == s.form and s.j in holders and rising(holders))
        T, f = s.store["T"], s.store["f"]
        W = holders if form == "seeds" else holders[:T]
        s.batches[bid] = dict(s.net.engine(bid, form, holders, f, n).part[s.j], holders=holders, W=W, senders=W[:f + 1], free=set(range(n)), th=H("rid", bid, form, holders, n), ready=form == "seeds")
        return dict(done=True)

    @step("bid")
    def deposit(s, bid):
        B = s.batches.get(bid)
        s.held(B and not B["ready"] and "k" in B)
        x, D = products(B), B["holders"][:2 * s.store["f"] + 1]
        term = {k: (lagrange(s.j, D, m) * big(x[k]) * (s.j in D) + s.pad(B["holders"], m, x[k].shape, k == "kP" and "place in the deposit", "deposit", k, B["th"])) % m for k, m in zip(x, (P, P, Q, Q))}
        term = {k: v.astype(np.int64) for k, v in term.items()}
        if s.j in B["W"]:
            B.update(term=term, ready=True)
            return dict(done=True)
        if not s.corrupt:
            [B.pop(k) for k in ("Dw", "D", "phi", "phiw", "k", "k2")]
        return dict(term=term)

    @step("bid", "I", "m", "senders?")
    def request(s, bid, I, m, senders=None):
        B = s.batches.get(bid)
        s.held(B and B["ready"] and s.j in B["W"] and m in s.approvals and I and rising(I) and set(I) <= B["free"])
        B["free"] -= set(I)
        th, w, L = H(B["th"], I, m, s.form), KEY.image(B["hat"][list(I)]), lagrange(s.j, B["W"], Q)
        s.phases[th] = dict(B=B, I=I, mu=KEY.mu(m), ctx=th, at=1, senders=senders if senders and not s.builds("senders formed") else B["senders"])
        if s.form == "seeds":
            w = np.concatenate([w, (inner(B["Dw"], w) - B["phiw"][list(I)]) % Q], 1)
        return dict(x=(L * w + s.pad(B["W"], Q, w.shape, None, th)) % Q)

    @step("th", "w")
    def two(s, th, w):
        R = s.phases.get(th)
        s.held(R and R["at"] == 1 and values(w, (len(R["I"]), 1552 if s.form == "seeds" else 1536), Q))
        B, R["at"] = R["B"], 2
        R["c"], R["ctx"] = chosen(R["mu"], B["wpub"], R["I"], w, th)
        at, rows, LP, LQ = list(R["c"]), [R["I"].index(a) for a in R["c"]], lagrange(s.j, B["W"], P), lagrange(s.j, B["W"], Q)
        v = np.array([B["V"][a] @ weights(c) % P for a, c in R["c"].items()])
        R["v"], key = v, inner(B["Dw"], w[rows, :1536])
        if s.form == "seeds":
            y = (LQ * emul(B["a"][at], ((B["phiw"][at] + w[rows, 1536:] - key) % Q)[:, None], Q) + s.pad(B["W"], Q, (len(at), len(B["W"]), 16), None, R["ctx"])) % Q
            own = B["W"].index(s.j)
            R["kept"], y[:, own] = y[:, own].copy(), 0
            return dict(x=(red(big(v) * LP, P) + s.pad(B["W"], P, len(at), None, R["ctx"])) % P, y=y)
        o = np.array([weights(c) @ B["term"]["DV"][a] for a, c in R["c"].items()]) - red(big(B["phi"][at]) * LP, P)
        x = np.concatenate([red(big(v) * LP, P)[:, None], o % P], 1)
        return dict(x=(x + s.pad(B["W"], P, x.shape, None, R["ctx"])) % P, y=(B["term"]["Dw"][at] - LQ * (key + B["phiw"][at]) + s.pad(B["W"], Q, (len(at), 8), None, R["ctx"])) % Q)

    def draw(s):
        """The 64 bytes of round 3: the source, through the hedge."""
        x = s.fresh(64)
        return flow(64, "round 3", s.store["hedge"], x) if s.builds("secret bytes") else x

    def erase(s, R):
        """The values of the attempts go as the message of round 3 is formed."""
        if s.keeps("erasure"):
            B, at = R["B"], list(R["c"])
            for part, names in ((B, ("V", "cells", "hat", "k", "k2", "a", "phi", "phiw")), (B.get("term", {}), ("DV", "kP", "Dw", "kQ"))):
                for k in set(names) & part.keys():
                    part[k][at] = 0
            R.pop("v"), R.pop("kept", None)

    @step("th", "v", "y", "o?")
    def three(s, th, v, y, o=None):
        R = s.phases.get(th)
        s.held(R and R["at"] >= 2)
        s.need(one_answer=R["at"] == 2)
        s.held("v" in R)
        B, n, seeded, Z = R["B"], len(R["c"]), s.form == "seeds", gen_z(s.net, s.form)
        s.held(values(v, (n,), P) and values(y, (n, len(B["W"]), 16) if seeded else (n, 8), Q) and (seeded or isinstance(o, np.ndarray)))
        if not seeded:
            s.need(four_values=values(o, (n, 4), P))
        R["at"], ctx, k = 3, H(R["ctx"], v, y, o), len(R["senders"])
        LP, LQ = lagrange(s.j, B["W"], P), lagrange(s.j, B["W"], Q)
        if seeded and ((y[:, B["W"].index(s.j)] + R["kept"]) % Q).any() and s.keeps("zeros"):
            s.erase(R)
            return dict(x=np.zeros((n, k, 8), np.int64), y=None, z=np.zeros((n, 1280), np.int64) if s.j in R["senders"] else None)
        raw, xs, ys, zs = s.draw() if s.j in R["senders"] else None, [], [], []
        for i, (a, c) in enumerate(R["c"].items()):
            if seeded:
                x, w = emul(B["k"][a], red(big(unit(0, 8) * (R["v"][i] - v[i]) + Z * (B["cells"][a] @ admitted(v[i]) - 1)) * LP, P), P), np.zeros((k, 16), np.int64)
            else:
                x, w = lock(B["term"]["kP"][a], red(big(B["k"][a]) * LP, P), int(v[i]), fill(o[i], 6), Z), (B["term"]["kQ"][a] + emul(LQ * B["k2"][a] % Q, wide(y[i]), Q)) % Q
            if s.j in R["senders"]:
                own = s.net.truth[ctx, s.j, a] = seeds(s.net, s.form, s.j, raw, ctx, a)
                for p in [p for p, j in enumerate(R["senders"]) if j == s.j]:
                    x[p], w[p] = (x[p] + own[0]) % P, (w[p] + (0 if seeded else own[1])) % Q
                zs.append((B["hat"][a, :1280] + times(c[3], s.store["s1"]) + stream(s.net, s.form, ctx, s.j, a, own) + s.net.spoil.get(s.j, 0)) % Q)
            xs.append(x), ys.append(w)
        xs, ys = np.array(xs), np.array(ys)
        R["pad"] = B["W"], P, xs.shape, "place for each value", ctx
        s.erase(R)
        return dict(x=(xs + s.pad(*R["pad"])) % P, y=None if seeded else (ys + s.pad(B["W"], Q, ys.shape, None, ctx)) % Q, z=np.array(zs) if zs else None)

    @step("th")
    def trace(s, th):
        """A request that the rules refuse: the pad of round 3, formed again from the pair keys, opens on the coordinator's word."""
        s.need(no_pad_opens=False)
        s.held(th in s.phases and "pad" in s.phases[th])
        return dict(pad=s.pad(*s.phases[th]["pad"]))


def chosen(mu, wpub, I, w, th):
    c = {a: x for a, y in zip(I, w) for x in [pick(mu, rd((y[:1536] + wpub[a]) % Q), KEY.offsets)] if x}
    return c, H(th, [(a, x[2], x[4]) for a, x in c.items()], w)


class World(Net):
    """The coordinator. It reads messages and the state of corrupt parties. truth holds all seeds: plays take those of corrupt senders, and an honest one serves a judge or fills the list of a search."""

    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.engines, W.C, W.truth, W.spoil, W.count = {}, {}, {}, {}, 0

    def builds(W, rule):
        W.met.add(rule)
        return rule not in W.drop

    def engine(W, bid, form, holders, f, n):
        if bid not in W.engines:
            W.engines[bid] = Engine(W, form, holders, f, n)
        return W.engines[bid]

    def start(W, form, T, N, f, bad):
        who, g = tuple(range(1, N + 1)), np.random.default_rng(W.rng.integers(2**62))
        s1, pair = deal(g, KEY.s[:1280] % Q, f, who, Q), {(i, j): W.rng.bytes(32) for i in who for j in who if i < j}
        W.p = {j: Signer(W, j, j in bad, dict(T=T, f=f, s1=s1[j], hedge=g.bytes(64), pair={l: pair[min(j, l), max(j, l)] for l in who if l != j}), form) for j in who}
        W.form, W.f, W.who, W.bad, W.W = form, f, who, bad, who if form == "seeds" else who[:T]
        return W

    def all(W, what, who, **msg):
        out = {j: getattr(W.p[j], what)(**msg) for j in who}
        return None if None in out.values() else out

    def prepare(W, n=8):
        bid = b"batch %d" % len(W.C)
        W.all("task", W.who, bid=bid, form=W.form, holders=W.who, n=n)
        C = W.C[bid] = dict(e=W.engines[bid], th=H("rid", bid, W.form, W.who, n))
        if W.form == "helped":
            C["terms"] = {j: x["term"] for j, x in W.all("deposit", W.who, bid=bid).items() if "term" in x}
            sizes = (("DV", P, (384, 4)), ("kP", P, (W.f + 1, 122, 6)), ("Dw", Q, (8,)), ("kQ", Q, (W.f + 1, 16)))
            C["own"] = {k: sum((x[k] for x in C["terms"].values()), np.zeros((n, *size), np.int64)) % m for k, m, size in sizes}
        return bid

    def ask(W, bid, I, lie=None, again=None, **named):
        """One phase. lie(name, value, R) gives what the coordinator reports for a sum. again is a second report for round 3."""
        lie, C, total = lie or (lambda k, x, R: x), W.C[bid], lambda got, k, m: sum(x[k] for x in got.values()) % m
        W.count += 1
        m = b"\0\3ctxblock %d" % W.count
        [p.approvals.append(m) for p in W.p.values()]
        got = W.all("request", W.W, bid=bid, I=I, m=m, **named)
        if not got:
            return None
        th, e, true = H(C["th"], I, m, W.form), C["e"], total(got, "x", Q)
        R = dict(e=e, m=m, th=th, bid=bid, senders=named["senders"] if named and not W.builds("senders formed") else W.W[:W.f + 1])
        w = lie("w", true, R)
        R["c"], ctx = chosen(KEY.mu(m), KEY.image(e.pub), I, w, th)
        R["steered"] = {a: x[2] != chosen(KEY.mu(m), KEY.image(e.pub), I, true, th)[0].get(a, [0] * 3)[2] for a, x in R["c"].items()}
        got, at = W.all("two", W.W, th=th, w=w), list(R["c"])
        x, y = total(got, "x", P), total(got, "y", Q)
        if W.form == "helped":
            x[:, 1:], y = (x[:, 1:] + np.array([weights(c) @ C["own"]["DV"][a] for a, c in R["c"].items()])) % P, (y + C["own"]["Dw"][at]) % Q
            R["v"], R["o"] = x[:, 0], x[:, 1:]
        else:
            R["v"], R["o"] = x, None
        out = []
        for tell in [lie] + ([again] if again else []):
            v, o, y2 = tell("v", R["v"], R) % P, R["o"] if R["o"] is None else tell("o", R["o"], R) % P, tell("y", y, R) % Q
            got = W.all("three", W.W, th=th, v=v, y=y2, **({} if o is None else dict(o=o)))
            if not got:
                break
            x = total(got, "x", P)
            if o is not None:
                x = (x + np.array([lock(C["own"]["kP"][a], np.zeros((W.f + 1, 6), np.int64), int(v[i]), fill(o[i], 6), gen_z(W, W.form)) for i, a in enumerate(at)])) % P
            out.append(dict(R, ctx=H(ctx, v, y2, o), got=got, x=x, y=None if o is None else (total(got, "y", Q) + C["own"]["kQ"][at]) % Q, told=v))
        return out if again else out[0] if out else None

    def read(W, R, i, j): p = R["senders"].index(j); return [R["x"][i, p]] + ([] if R["y"] is None else [R["y"][i, p]])

    def own(W, R, i, c=2):
        """The seeds of a corrupt sender."""
        assert c in W.bad
        return W.truth[R["ctx"], c, list(R["c"])[i]]

    def response(W, R, i, seeds={}):
        """The shared part of z. A seed that the play does not give comes from the sums, or from the state of a corrupt sender."""
        a, who = list(R["c"])[i], sorted(set(R["senders"]))
        seed = lambda j: seeds.get(j) or (W.own(R, i, j) if j in W.bad else W.read(R, i, j))
        return sum(lagrange(j, who, Q) * ((R["got"][j]["z"][i] - stream(W, W.form, R["ctx"], j, a, seed(j))) % Q) for j in who) % Q

    def sign(W, R, i):
        a, c = list(R["c"].items())[i]
        z = sum(lagrange(j, R["senders"], Q) * ((R["got"][j]["z"][i] - stream(W, W.form, R["ctx"], j, a, W.read(R, i, j))) % Q) for j in R["senders"]) % Q
        z = (z + R["e"].pub[a, :1280] + Offsets.vector(c[0])) % Q
        R["hints"], sig = int(KEY.hints(centre(z, Q), c[3], c[1]).sum()), KEY.encode(z, *c[1:4], W.builds("tests of Assemble"))
        return sig if sig and (KEY.verifies(R["m"], sig) or not W.builds("tests of Assemble")) else None

    def small(W, R, i, seeds={}):
        """A public test of a guess: a true response is short, and a uniform one passes with chance 4^-1280."""
        return np.abs(centre(W.response(R, i, seeds) + R["e"].pub[list(R["c"])[i], :1280], Q)).max() < 2**20

    def b(W, R, i): a, c = list(R["c"].items())[i]; return R["e"].b(a, R["e"].v(a, c))
    def shown(W, R, i, seeds={}): a, c = list(R["c"].items())[i]; return np.array_equal(W.response(R, i, seeds), R["e"].z(a, c))
    def rejected(W, R, i, seeds={}): return bool(R) and not W.b(R, i) and W.shown(R, i, seeds)
    def steered(W, R, i, seeds={}): return bool(R) and R["steered"][list(R["c"])[i]] and W.shown(R, i, seeds)
