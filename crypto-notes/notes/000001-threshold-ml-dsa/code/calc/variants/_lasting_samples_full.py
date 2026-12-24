"""Samples as commitments at full size, under the session of _lasting_whole.py. The store is dealt: s, tags and digits come from seeds, and keys are the digit times s less the tag.

Products <a, x> for short x are exact, by a transform in double precision on limbs of 16 and 12 bits. The noise under counters is a rounded normal value.
"""
from _lasting_samples import C as X
import _lasting_samples_relation as rel
import _lasting_whole as whole
from _lasting_whole import *

Q2, RANK, COLS, CHUNK, SHIFTS, DEG, CUT = X["Q2"], X["rank"], X["columns"], X["chunk"], X["shifts"], 256, {P: X["cut"]["P"], X["Q2"] // P: X["cut"]["Q"]}
width = lambda c: 13.2 * sqrt(c[1] ** 2 + sum(w * w for w in functools.reduce(lambda a, _: a + [7 * a[-1] - a[-2]], range(c[0]), [1, 6])[:c[0]]))
TAGS = width(X["leaf"]) * sqrt(1024 * sum(x * x for x in range(-32, 32)) + sum(x * x for x in range(32)))  # the deviation of a tag on s
order = lambda t: t * X["stride"] % SHIFTS
_mldsa = whole._mldsa
TW = np.exp(1j * np.pi * np.arange(DEG) / DEG)


class Samples:
    def __init__(k, disk):
        k.disk, k.Q, k.g = disk, disk.f.Q, obj(1 << 11 * c for c in range(COLS))
        k.s, k.vec, k.share = functools.cache(k.s), functools.lru_cache(40)(k.vec), functools.cache(k.share)

    def s(k, j): return np.rint(normal(k.disk.root, "s", j).normal(0, width(X["s"]), (RANK, DEG))).astype(np.int64)
    def tags(k, j, h): return np.rint(normal(k.disk.root, "M", j, h).normal(0, TAGS, (COLS, RANK, DEG))).astype(np.int64)
    def digits(k, j, h): return normal(k.disk.root, "digit", j, h).integers(-1024, 1024, COLS)
    def keys(k, j, h): return k.digits(j, h)[:, None, None] * k.s(j) - k.tags(j, h)

    def vec(k, label, i):
        x = stream(192, RANK * DEG, label, i)
        return np.fft.fft(limbs(join(x) % Q2, 11).reshape(RANK, DEG, 11).transpose(2, 0, 1) * TW).transpose(2, 0, 1)

    def dots(k, parts, x):
        """parts lists (label, first coefficient, count). For each of the short vectors x the coefficients of <a, x> modulo Q2."""
        low = (x + 2048) % 4096 - 2048
        F, out = np.fft.fft(np.concatenate([low, (x - low) >> 12]) * TW).transpose(2, 1, 0), []
        for label, at, n in parts:
            for i in range(at // DEG, -(-(at + n) // DEG)):
                y = np.fft.ifft((k.vec(label, i) @ F).transpose(1, 2, 0)) * TW.conj()
                y = y.real[..., max(at - i * DEG, 0):at + n - i * DEG]
                assert abs(y - np.rint(y)).max() < 0.2
                y = np.rint(y).astype(np.int64)
                out.append(join((y[:, :len(x)] + (y[:, len(x):] << 12)).transpose(1, 2, 0)) % Q2)
        return np.concatenate(out, 1)

    def share(k, i): return functools.reduce(lambda y, c: y * (i + 1) + c[:k.disk.f.nx], k.disk.co[::-1], 0) % k.Q
    def share_tags(k, j, h): return k.disk.f.res(k.disk.f.nx, k.disk.root, "mx", j, h)
    def share_keys(k, j, h): return (k.g.dot(obj(k.digits(j, h))) * k.share(j) + k.share_tags(j, h)) % k.Q


centre = lambda top, p: (top << CUT[p]) + (1 << CUT[p] - 1)


def spread(ctr, sizes, p): return np.array([np.concatenate([np.repeat(order(t[c]), CHUNK)[:n] for t, n in zip(ctr, sizes)]) for c in range(COLS)]).astype(object) * (Q2 // p // SHIFTS)
def unary(ctr): return -(-sum(int(t.sum()) + t.size for t in ctr) // 8)


class Holder(Signer):
    def lab(s, j, use): return H(s.disk.name, s.sid, j, use)

    def sample(s, p, w, use, at=0, off=0):
        k, part = s.net.samples, (s.lab(s.i, use), at, len(w))
        full = (k.dots([part], k.s(s.i)[None])[0] + Q2 // p * w + chain(s.net.rng, X["e"], len(w)) + off) % Q2
        top = full >> CUT[p]
        return dict(part=part, top=top, res=full - centre(top, p), w=w, p=p)

    def tagged(s, h, xs):
        """Counters and tags toward h on the samples xs."""
        p, sizes = xs[0]["p"], [sum(len(x["w"]) for x in xs)]
        D = Q2 // p
        N = s.net.samples.dots([x["part"] for x in xs], s.net.samples.tags(s.i, h))
        N = (N + np.rint(s.net.rng.normal(0, width(X["y"]), N.shape)).astype(np.int64).astype(object)) % Q2
        pos, zone = (N % D).astype(float) / D, np.concatenate([X["W"] + 1024 * abs(x["res"]) for x in xs]).astype(float) / D + 1e-12
        ctr, at, step = [], 0, order(np.arange(SHIFTS)) * (D // SHIFTS / D)
        for n in sizes:
            t = np.zeros((COLS, -(-n // CHUNK)), np.int64)
            for i in range(t.shape[1]):
                a, b = at + i * CHUNK, at + min(n, i * CHUNK + CHUNK)
                y = (pos[:, None, a:b] + step[:, None]) % 1
                good = ((y >= zone[a:b]) & (y < 1 - zone[a:b])).all(2)
                assert good.any(1).all()
                t[:, i] = good.argmax(1)
            ctr, at = ctr + [t], at + n
        return ctr, (N + spread(ctr, sizes, p)) % Q2 // D

    def keyed_on(s, j, p, parts, ctr):
        """parts lists (use, first coefficient, top bits)."""
        k = s.net.samples
        N = obj(k.digits(j, s.i))[:, None] * centre(np.concatenate([x for _, _, x in parts]), p) - k.dots([(s.lab(j, u), a, len(x)) for u, a, x in parts], k.keys(j, s.i))
        return (N + spread(ctr, [sum(len(x) for _, _, x in parts)], p)) % Q2 // (Q2 // p)

    def slice(s, j, h, n): return n * [x for x in s.S if x != j].index(h)

    def commit(s, h, rows, covers, use):
        Q = s.f.Q
        if h == s.o[0]:
            s.ys = s.sample(Q, s.y % Q, "y")
            s.count("listed samples", (s.ys["top"], 176 - CUT[Q]))
        w = np.concatenate([obj(covers), s.f.res(2, s.fresh()), s.vals[s.f.m:]])
        x = s.sample(Q, w, "handed", s.slice(s.i, h, len(w)))
        ctr, m = s.tagged(h, [s.ys, x])
        s.held[h] = np.append(s.y % Q, w), m
        s.count("handed samples", (x["top"], 176 - CUT[Q]), unary(ctr), 32)
        return x["top"], ctr, None, None

    @step("nonces")
    def upload(s, nonces):
        s.held, count = {}, s.count
        s.count = lambda field, *a: None if field == "corrections" else count(field, *a)
        out = Signer.upload.__wrapped__(s, nonces)
        del s.count
        return out | dict(more=(out["more"], s.ys["top"]))

    @step("ct", "cm", "hand", "more")
    def toss1(s, ct, cm, hand, more):
        s.tops = {j: x[1] for j, x in more.items()}
        s.keyed = lambda j, top, ctr, use: s.keyed_on(j, s.f.Q, [("y", 0, s.tops[j]), ("handed", s.slice(j, s.i, len(top)), top)], ctr)
        out = Signer.toss1.__wrapped__(s, ct, cm, hand, more)
        s.more = {j: x[0] for j, x in more.items()}
        return out

    @step("got")
    def early(s, got):
        s.turn(4)
        f, k, seed, out = s.f, s.net.samples, s.total(1, got), {}
        s.chi, n = f.res(f.m, seed), f.m + 3 + 10 * s.G

        def make():
            g, cw = join(s.gm.T.astype(float) @ limbs(s.chi, f.size)) % f.Q, f.res(2 * n, seed, "columns").reshape(2, n)
            cw[:, f.m + 1:f.m + 3] = np.eye(2, dtype=int)
            return g, -f.adjoint(flip(f.cut(g)).reshape(-1), s.a) % f.Q, np.concatenate([s.chi, obj([1] + [0] * (n - f.m - 1))]), cw
        s.g, s.wl, s.wf1, s.cw = f.once(make, "early", s.dg)
        own = s.lam * s.wl.dot(k.share(s.i))
        for h in s.to():
            w, m = s.held[h]
            x = obj([(s.wf1.dot(w) + own) % f.Q]), s.cw.dot(w) % f.Q
            x = *x, flow(64, "tags", s.dg, m.dot(s.cw.T) % f.Q, (k.g.dot(m).dot(s.wf1) + s.lam * s.wl.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "early", s.dg, *x)
            s.count("early test", (x[0], f.w), (x[1], f.w), 96)
        s.at = 5
        return out

    def verify(s, e, hand, target, field):
        f, k = s.f, s.net.samples
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(x[3] == s.tag(j, s.i, "early", s.dg, *x[:3]) for j, x in hand.items()))
        d = {j: obj(k.digits(j, s.i)) for j in s.o}
        s.marked({j: x[2] == flow(64, "tags", s.dg, (s.key[j].dot(s.cw.T) - np.outer(d[j], x[1])) % f.Q,
                                  (k.g.dot(s.key[j]).dot(s.wf1) + f.weight(s.S, j) * s.wl.dot(k.share_keys(j, s.i)) - k.g.dot(d[j]) * x[0][0]) % f.Q) for j, x in hand.items()})
        return (sum(x[0][0] for x in hand.values()) + s.toward(s.i, 1, ("cover", 0))[0] - target) % f.Q == 0

    def check(s, group, forms, values, vw):
        f, k, out = s.f, s.net.samples, {}
        s.groups.remove(group)
        s.ck = ctx = flow(64, "check", vw, group, values)

        def make():
            (u, _), t = s.weigh(forms, values, obj(small(5 * len(forms), ctx)).reshape(5, -1))
            b, x, beta = f.res(5, "beta", ctx), np.eye(5, k=-1, dtype=int).astype(object), np.zeros((5, 5), object)
            x[:, -1] = [-c for c in f.r["field"][5]]
            for c in b[::-1]:
                beta = (beta.dot(x) + c * np.eye(5, dtype=int).astype(object)) % f.Q
            wf, at = np.zeros((5, f.m + 10 * s.G), object), f.m + 5 * group
            wf[:, at:at + 5], wf[:, at + 5 * s.G:at + 5 * s.G + 5] = np.eye(5, dtype=int).astype(object), beta
            return flip(u.reshape(5, -1, f.deg)).reshape(5, -1), t, np.array([-f.adjoint(y % f.Q, s.a) % f.Q for y in u]), wf
        s.phi, s.tt, s.W, s.wf = f.once(make, "check", ctx)
        lin, wf = s.phi.dot(s.ax), s.wf[:, f.m:]
        for h in s.to():
            w, m = s.held[h]
            x = (wf.dot(w[f.m + 3:]) - lin) % f.Q, flow(64, "lanes", ctx, (wf.dot(k.g.dot(m)[f.m + 3:]) + s.lam * s.W.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "check", ctx, *x)
            s.count("check", (x[0], f.w), 96)
        s.group = group
        return out

    def accept(s, hand, more=()):
        f, k, ctx = s.f, s.net.samples, s.ck
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(x[2] == s.tag(j, s.i, "check", ctx, *x[:2]) for j, x in hand.items()))
        verdicts = {j: x[1] == flow(64, "lanes", ctx, (s.wf[:, f.m:].dot(k.g.dot(s.key[j])[f.m + 3:]) + f.weight(s.S, j) * s.W.dot(k.share_keys(j, s.i))
                                                        - k.g.dot(obj(k.digits(j, s.i))) * x[0]) % f.Q) for j, x in hand.items()}
        s.marked({j: ok & dict(more).get(j, True) for j, ok in verdicts.items()})
        own = s.wf[:, f.m:].dot(np.concatenate([s.toward(s.i, 5 * s.G, "zeta"), s.toward(s.i, 5 * s.G, "zeta'")]))
        s.Wsum = W = cen(sum(x[0] for x in hand.values()) + own + s.phi.dot(s.sum - s.ct + s.pad), f.Q)
        s.need(K9_bound=s.within("K9", max(abs(W)), len(s.o) * f.r["bW"]), K9_class=not any((W + s.phi.dot(s.ph) - s.tt) % P))

    # ---- the proof of a score
    def listed(s):
        out, g = Signer.listed(s), s.net.rng
        c = np.rint(ifft(s.kappa * SCALE)).astype(np.int64)[:128]
        full = lambda c: fft(np.concatenate([c, [0], -c[:0:-1]])).real
        c[0] += int(np.ceil((s.kappa * SCALE - full(c)).max()))
        gamma, s.kap, s.kappa = s.kappa**2 * (1 - OMEGA2) / (1 + WIDE), c, full(c) / SCALE
        s.need(key_check=60 * (s.kappa**2).mean() + 54.9 * (s.kappa**2).std() < whole.BIG**2)
        s.fill, s.dirs, s.leaf, s.tree = (1 - np.sqrt(1 - (1 + WIDE) * gamma / s.kappa**2)) / gamma, {}, {}, {}
        for k in s.coins:
            a = g.standard_normal(257)
            s.dirs[k] = a / np.linalg.norm(a), g.integers(0, 32, 2)
            s.leaf[k] = s.leaf_of(k), s.fresh()
        for b in range(s.B):
            s.tree[b] = [[leaf(s.sid, s.i, k, *s.leaf[k]) for k in range(b * s.K, b * s.K + s.K)] + [bytes(48)] * (32 - s.K)]
            while len(s.tree[b][-1]) > 1:
                s.tree[b].append([flow(48, x, y) for x, y in zip(s.tree[b][-1][::2], s.tree[b][-1][1::2])])
        s.count("nodes", 48 * s.B)
        return out, [s.tree[b][-1][0] for b in range(s.B)]

    def leaf_of(s, k):
        a, j = s.dirs[k]
        w = [*np.rint(4096 * a), *s.kap, *[x >> i & 1 for x in j for i in range(5)], s.e[k], *[s.mu[k // s.K, i] for i in range(LINK)]]
        return s.sample(P, obj(w) % P, ("leaf", k // s.K))

    def tossed(s, got):
        s.nodes, s.more = {j: x[1] for j, x in s.more.items()}, {j: x[0] for j, x in s.more.items()}
        Signer.tossed(s, got)

    def turned(s, j, b):
        def make():
            g = normal(s.seed, "rotation", j, b)
            q_, t = np.linalg.qr(g.standard_normal((257, 257)))
            q_ = q_ * np.sign(np.diag(t))
            o = np.floor(q_ * 2**13 + g.random(q_.shape)).astype(np.int64)
            o1 = (o + g.integers(0, 16, o.shape)) // 16
            return q_, o1, o - 16 * o1
        return s.f.once(make, "rotation", s.seed, j, b)

    def shifts(s, j, k): return [int(x) for x in normal(s.seed, "shift", j, k).integers(0, 32, 2)]

    @step("b")
    def commit_block(s, b):
        rng, s.radius = s.net.rng, dict(getattr(s, "radius", {}))

        class Forced:
            """The latent of an attempt is the turned direction, at a radius inside the named shell."""
            left = list(range(b * s.K, b * s.K + s.K))

            def standard_normal(f, n):
                if n != 257:
                    return rng.standard_normal(n)
                k = f.left.pop(0)
                at = rel.shell(dict(j=s.dirs[k][1], shift=s.shifts(s.i, k)))
                while True:
                    r = np.sqrt(rng.chisquare(257, 4096))
                    r = r[(rel.LO[at] <= np.rint(1024 * r)) & (np.rint(1024 * r) <= rel.HI[at])]
                    if len(r):
                        s.radius[k] = int(np.rint(1024 * r[0]))
                        return r[0] * s.turned(s.i, b)[0] @ s.dirs[k][0]
        s.net.rng = Forced()
        try:
            return Signer.commit_block.__wrapped__(s, b)
        finally:
            s.net.rng = rng

    def public(s, j, link):
        c, (_, o1, o2) = s.call, s.turned(j, s.call["b"])
        ch = np.array(_mldsa.sample_in_ball(ps, s.content[c["b"]][2][c["k"]]), np.int64)
        st = dict(row=ROW, spec=rel.ranges(ROW), turn=s.f.once(lambda: rel.turn(ch), "turn", ch), o1=o1, o2=o2, shift=s.shifts(j, c["k"]), c_t=round(rel.constant(ROW.big_b, ROW.wide) / rel.UNIT),
                  lam=[int(x) for x in s.lw[c["k"]]], o=int(c["scores"][j]), l=[int(x) for x in link])
        return st, flow(64, "statement", c["v1"], j, link)

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        out = Signer.prove.__wrapped__(s, k, group, scores, cells)
        (x, salt), b, mid = s.leaf[k], k // s.K, {}
        st, name = s.public(s.i, s.link)
        st.update(a=cen(x["w"][:257], P), kappa=s.kap, j=[int(v) for v in s.dirs[k][1]])

        def matrix_(y, w):
            mid.update(s.sample(P, obj([*y, *w["e"], *w["g"]]) % P, ("call", b)))
            return projections(name, x["top"], mid["top"])
        w, info = rel.witness(st, s.net.rng, E=[int(s.e[k])], mu=[int(v) for v in x["w"][-LINK:]], r=s.radius[k], o=st["o"], matrix=matrix_, **s.lie)
        s.takes(b, "proved", witness=all(0 <= d <= 3 for n in st["spec"] for d in w[n]))
        s.net.trials.append(info["trials"])
        later = s.sample(P, obj(v for n in LATER for v in w[n]) % P, ("call", b), len(mid["w"]))
        path = [level[(k % s.K >> i) ^ 1] for i, level in enumerate(s.tree[b][:-1])]
        pub, hand = (x["top"], salt, path, mid["top"], obj(st["z"]), later["top"]), {}
        first = flow(64, "first", name, pub)
        chi = obj(small(2000, first)).reshape(400, 5)
        s.count("proof, listed", *[(y, 59) for y in (pub[0], pub[3], pub[5])], (pub[4] + (1 << 24), 25), 32 + 48 * len(path) + 22)
        for h in s.to():
            m = s.sample(P, obj(small(20, s.fresh())), ("masks", b), s.slice(s.i, h, 20))
            ctr, tags = s.tagged(h, [x, mid, later, m])
            cw, t = column_weights(first, s.i, h, m["top"], ctr, tags.shape[1]), joined(tags)
            U = rel.prove(w, named(t, st), st, chi, lifted(t[-20:-5]), m["w"][:15].reshape(3, 5))
            y = m["top"], ctr, cw.dot(np.concatenate([v["w"] for v in (x, mid, later, m)])) % P, np.array(U[1:]), flow(64, "proof", first, tags.dot(cw.T) % P, U[0])
            hand[h] = *y, s.tag(s.i, h, "proof", first, *y)
            s.count("proof, handed", (y[0], 59), unary(ctr), (y[2], 44), (y[3], 44), 96)
        return out | dict(pub=pub, hand=hand)

    lie = {}

    def formed(s, j, pub, y):
        """The tests that read no digit."""
        c, (st, name) = s.call, s.public(j, s.call["links"][j])
        first, node = flow(64, "first", name, pub), leaf(s.sid, j, c["k"], dict(top=pub[0]), pub[1])
        for i, other in enumerate(pub[2]):
            node = flow(48, *((node, other) if c["k"] % s.K >> i & 1 == 0 else (other, node)))
        s.need(tag_on_the_proof=y[5] == s.tag(j, s.i, "proof", first, *y[:5]), counts=[len(v) for v in (pub[0], pub[2], pub[3], pub[4], pub[5], y[0], y[2])] == [400, 5, 66, 59, 91, 20, 5] and y[3].shape == (3, 5),
               path=node == s.nodes[j][c["b"]], length_of_z=rel.short(pub[4]))
        return st | dict(G=s.f.once(lambda: projections(name, pub[0], pub[3]), "projections", first), z=list(pub[4])), first

    def holds_on(s, j, pub, y, st, first):
        b, d = s.call["b"], obj(s.net.samples.digits(j, s.i))
        keys = s.keyed_on(j, P, [(("leaf", b), 0, pub[0]), (("call", b), 0, pub[3]), (("call", b), 66, pub[5]), (("masks", b), s.slice(j, s.i, 20), y[0])], y[1])
        cw, t = column_weights(first, j, s.i, y[0], y[1], keys.shape[1]), joined(keys)
        U0 = rel.solve(named(t, st), joined(d[:, None])[0], st, obj(small(2000, first)).reshape(400, 5), lifted(t[-20:-5]), y[3])
        return y[4] == flow(64, "proof", first, (keys.dot(cw.T) - np.outer(d, y[2])) % P, U0)

    @step("hand", "links")
    def answer(s, hand, links):
        """links holds the proofs."""
        c = s.call
        s.need(block_state=s.state[c["b"]] == "weighed")
        s.state[c["b"]], s.over = "done", True
        s.need(proofs=set(links) == set(s.o))
        forms = {j: s.formed(j, *x) for j, x in links.items()}
        s.accept(hand, {j: s.holds_on(j, *links[j], *forms[j]) for j in s.o})
        s.over = False
        share = small_lag([j + 1 for j in s.S], 0)[s.S.index(s.i)] * s.grp.share[s.i] % q
        return (s.nonces[c["k"]][1][:1792] + _mldsa.times(c["c"], share) + s.grp.mask(s.i, s.S, H(c["v2"], c["links"]))) % q


ROW = next(r for r in rel.ROWS if r.no == 142)._replace(b5=7698, slack=1350000000)
SCALE, whole.BIG, LATER = ROW.derived[1] / 2**64, ROW.big_b, ["top", "joins", "r", "beta", *rel.ranges(ROW)]
leaf = lambda sid, j, k, x, salt: flow(48, "leaf", sid, j, k, salt, x["top"])
projections = lambda *a: np.rint(rel.S_G * normal(*a).standard_normal((rel.ROWS_G, 391))).astype(np.int64)
joined = lambda t: (t.reshape(5, 4, -1) * obj(1 << 11 * i for i in range(4))[:, None]).sum(1).T % P
lifted = lambda t: sum(rel.kmul(t.reshape(3, 5, 5)[:, i], np.eye(5, dtype=int).astype(object)[i]) for i in range(5)) % P


def named(t, st):
    out, at = {}, 0
    for n, size in [("a", 257), ("kappa", 128), ("bits", 10), ("E", 1), ("mu", 4), ("y", 59), ("e", 1), ("g", 6), ("top", 1), ("joins", 3), ("r", 1), ("beta", 1)] + [(n, len(x[0])) for n, x in st["spec"].items()]:
        out[n], at = t[at:at + size], at + size
    return out


def column_weights(first, j, h, top, ctr, n):
    cw = obj(small(5 * n, H(first, j, h, top, ctr))).reshape(5, n)
    cw[:, -5:] = np.eye(5, dtype=int)
    return cw


class Called(Run):
    def call(x, k, group):
        got = x.each("prove", k=k, group=group, scores=x.o[k], cells=x.cells[k])
        got = got and x.lie("proofs", got)
        hand = got and x.each("weigh_call", links=x.lie("links", {j: m["link"] for j, m in got.items()}), eps=x.lie("eps", sum(m["eps"] for m in got.values()) % P))
        return hand and x.each("answer", x.judge, hand=x.handed(x.lie("check", hand)), links=lambda h: {j: (m["pub"], m["hand"][h]) for j, m in got.items() if j != h})


whole.Signer, whole.Run = Holder, Called
