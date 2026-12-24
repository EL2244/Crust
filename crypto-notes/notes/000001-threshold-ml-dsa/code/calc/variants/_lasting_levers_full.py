"""The session of proofs/glaze-lasting-levers.md at full size: carries, crosses, a class, sums, one block ahead, and hashed weights or projections.

The tests of a session run on real samples (_lasting_samples_full.py). The store is dealt, and commitments and proofs of scores are ideal, as in _lasting_whole.py.
In a control only the parties that judge form keys and make the digit tests.
"""
from types import SimpleNamespace

import lasting_samples_levers as lev
from _lasting_late import lane, spare_weights, words
from _lasting_samples_full import *

SQ, MQ = lev.coin(CHAIN, POINTS, True, True)[:2]
UNITS = lev.crossed_coin(CHAIN, POINTS, True, [1] * SQ, {})[1]
MATES = {i: next((u for u in UNITS if i in u), (i,)) for i in range(SQ)}
EYE = lambda n: np.eye(n, dtype=int).astype(object)


def form(x):
    f = Form("late 256")
    f.r, f.t, f.m, f.hashed = x, x["t"], x["m"], x["hashed"]
    return f


def placed(size, blocks, groups):
    """Places of all values, the number of slots, the list of products and the first of the last samples."""
    coins, where, pairs = range(size * blocks), {}, set()
    wide_ = [(k, u, 0) for n in (4, 3) for k in coins for u in UNITS if len(u) == n]
    two = [(k, u) for k in coins for u in UNITS if len(u) == 2]
    for at, group in enumerate([[x] for x in wide_] + [[(*x, 2 * e) for e, x in enumerate(two[i:i + 2])] for i in range(0, len(two), 2)]):
        four, slot = divmod(at, 256)
        for k, u, off in group:
            where.update({("s", k, i): (4 * four + off + e) * 256 + slot for e, i in enumerate(u)})
            pairs |= {(4 * four + off + a, 4 * four + off + b) for b in range(len(u)) for a in range(b)}
    rest = [x for k in coins for x in [("s", k, i) for i in range(SQ)] + [("m", k, i) for i in range(MQ)] if x not in where]
    rest += [x for g in range(groups) for l in range(LANES) for x in [("r", g, l, i) for i in range(SQ + MQ)] + [("v", g, l)]]
    late_ = [("u", k) for k in coins] + [("mu", b, j) for b in range(blocks) for j in range(LINK)]
    n = 256 * max(-(-(len(where) + len(rest) + len(late_)) // 256), max(where.values()) // 1024 * 4 + 4)
    empty = sorted(set(range(n)) - set(where.values()))
    where.update(zip(rest, empty))
    where.update(zip(late_, empty[-len(late_):]))
    return where, n, [(j, j) for j in range(n // 256)] + sorted(pairs), empty[-len(late_)] // 256


def coin(k, opened, known):
    name = lambda x: None if x is None else ("sq", ("m", k, x[1])) if x[0] == "sq" else (x[0], k, *x[1:])
    return {j: {name(x): c for x, c in f.items()} for j, f in lev.crossed_coin(CHAIN, POINTS, True, opened, known)[0].items()}


def lanes(k, group, opened, known, seed):
    forms, w, out = coin(k, opened, known), spare_weights(SQ, MQ), []
    factor = lambda psi, x: sum(psi[j] * forms[j].get(x, 0) for j in range(MQ + 1)) % P
    for l in range(LANES):
        psi, _, h, place = lane(words(seed, "psi %d" % l, MQ + 1), words(seed, "omega %d" % l, SQ, True), lambda p: [factor(p, ("sq", ("m", k, i))) for i in range(MQ)], SQ, MQ)
        c, on, ws = {}, [], [w[p] for p in place]
        for t in range(SQ):
            for a in MATES[t]:
                if a < t:
                    c[a, t] = (factor(psi, ("pr", k, a, t)) - 2 * sum(ws[r] * c[r, a] * c[r, t] for r in MATES[t] if r < a)) * pow(2 * ws[a] * h[a], -1, P) % P
            on.append((ws[t] * h[t] ** 2 + sum(ws[r] * c[r, t] ** 2 for r in MATES[t] if r < t)) % P)
        eps = [{("s", k, a): h[a], **{("s", k, t): c[a, t] for t in MATES[a] if t > a}, ("r", group, l, place[a]): P - 1} for a in range(SQ)]
        eps += [{("m", k, i): h[SQ + i], ("r", group, l, place[SQ + i]): P - 1} for i in range(MQ)]
        plain = [{v: y for v, y in forms[j].items() if v is None or v[0] not in ("sq", "pr")} for j in range(MQ + 1)]
        lam = prog.mix(*[(-psi[j], plain[j]) for j in range(MQ + 1)], (1, {None: sum(psi[j] * known[j] for j in range(MQ + 1)) + sum(y * opened[i] for i, y in enumerate(on))}))
        out.append(dict(eps=eps, place=place, lam=lam))
    return out


def claims(k, block, group, made, eps, spares, link, weights):
    w, out = spare_weights(SQ, MQ), [(f, t) for x, ts in zip(made, eps) for f, t in zip(x["eps"], ts)]
    out += [({("mu", block, j): 1, ("u", k): weights[j]}, link[j]) for j in range(LINK)]
    for l, (x, ts) in enumerate(zip(made, eps)):
        f = prog.mix((1, x["lam"]), (1, {("r", group, l, i): -2 * w[i] * t for i, t in zip(x["place"], ts)}), (-1, {("v", group, l): 1}))
        out.append((f, (sum(w[i] * t * t for i, t in zip(x["place"], ts)) + spares[l]) % P))
    return out


class Lever(Holder):
    listed, tossed, commit_block = Signer.listed, Signer.tossed, Signer.commit_block
    ended = property(lambda s: s.over or s.at is None)      # a refusal in the chain leaves no next step, and this ends the pool and its open calls

    def setup(s, group, task):
        s.grp, s.task, (_, s.K, s.B, s.G) = group, task, task
        s.place, s.n, s.prods, s.last = s.f.once(lambda: placed(*task[1:]), "layout", task)
        s.coins, s.state, s.known, s.scores, s.nonces, s.content, s.sums, s.over = range(s.K * s.B), {}, {}, {}, {}, {}, None, False
        s.sqv, s.ready, s.live, s.next = {}, {}, [], 2
        s.need(cap=s.n <= s.f.r["slots"])

    judges = lambda s: s.only is None or s.i in s.only
    mine = lambda s, items: [x for x in items if x % len(s.S) == s.S.index(s.i)]
    sources = lambda s, blocks: [("s", k, i) for b in blocks for k in range(b * s.K, b * s.K + s.K) for i in range(SQ)]
    pads = lambda s, h: np.concatenate([s.toward(h, 3, "early zeta"), s.toward(h, 3, "early zeta'")])

    @step("nonces")
    def upload(s, nonces):
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        f, r, g, n = s.f, s.f.r, s.net.rng, s.n
        s.sid = s.dg = flow(64, "sid", s.S, s.task, nonces)
        s.a, s.lam, s.own = f.vectors((s.disk.name, s.task[0]), s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * f.ring.back(f.ring.add(f.ring.mul(s.a, s.own[0][:, None, :f.rank]), 2), f.Q).reshape(-1) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.ph, s.y = nz - (sa - s.ct), chain(g, r["y"], f.m)
        s.sh, s.Y, s.groups, s.rnd = f.ring.slots(s.ph), near(chain(g, r["Y"], 5 * s.G), 0), set(range(s.G)), [s.fresh(64)]
        s.ys, s.held, hand = s.sample(f.Q, s.y % f.Q, "y"), {}, {}
        s.count("listed samples", (s.ys["top"], 148))
        for h in s.o:
            pad = s.pads(h)
            w = np.concatenate([pad[:1], f.res(2, s.fresh()), s.Y + s.toward(h, 5 * s.G, "zeta"), s.toward(h, 5 * s.G, "zeta'"), pad[1:]]) % f.Q
            x = s.sample(f.Q, w, "handed", s.slice(s.i, h, len(w)))
            ctr, m = s.tagged(h, [s.ys, x])
            s.held[h], hand[h] = (np.append(s.y % f.Q, w), m), (x["top"], ctr, s.tag(s.i, h, 1, s.sid, s.ys["top"], x["top"], ctr))
            s.count("handed samples", (x["top"], 148), unary(ctr), 32)
        s.count("samples", (sa >> f.t, f.w - f.t))
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, 0, s.rnd[0])], 1
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=s.listed(), tops=s.ys["top"])

    def projected(s, seed):
        f = s.f
        s.gm, top = f.once(lambda: matrix(seed, f.m, s.n), "G", seed, s.n)
        s.need(K2=s.within("K2", top, f.r["gram"][0] / f.r["gram"][1] * f.r["slots"] * 128**2))
        s.z = s.y + small_dot(s.gm, s.ph)
        s.need(bits=s.within("bits of z", max(abs(s.z)), (1 << f.r["zbits"] - 1) - 1))
        s.count("projections", (s.z + (1 << f.r["zbits"] - 1), f.r["zbits"]))
        return s.z

    @step("ct", "qu", "cm", "hand", "more", "tops")
    def toss1(s, ct, qu, cm, hand, more, tops):
        s.turn(1)
        f, edge, count = s.f, 256 * s.last, 8 + 10 * s.G
        s.need(form=len(ct) == s.n and 0 <= min(ct) and max(ct[:edge]) >> f.w - f.t == 0 and max(ct[edge:]) < len(s.S) << f.w - f.t, own_commitment=cm.get(s.i) == s.cms,
               quotient=set(qu) == set(s.mine(range(s.last))) and all(len(v) == 256 and 0 <= min(v) and max(v) < len(s.S) for v in qu.values()),
               samples_first=set(hand) == set(tops) == set(s.o) and all(len(tops[j]) == f.m and len(x[0]) == count and x[1][0].max() < 256 for j, x in hand.items()),
               tag_on_samples=lambda: all(x[2] == s.tag(j, s.i, 1, s.sid, tops[j], *x[:2]) for j, x in hand.items()))
        s.sum, s.cm, s.more, s.got = ((ct << f.t) + (len(s.S) << f.t - 1)) % f.Q, cm, more, (hand, tops)
        move = np.zeros(s.n, object)
        for j, v in qu.items():
            move[256 * j:256 * j + 256] = v * ((1 << f.w) - f.Q)
        s.ct, s.ph = s.ct - move, s.ph - move
        s.sh = f.ring.slots(s.ph)
        s.view(ct, cm, more, {**tops, s.i: s.ys["top"]})
        z = s.projected(H("G", s.dg)) if f.hashed else None
        return s.opening(0, 3 if f.hashed else 2), z

    @step("got")
    def project(s, got):
        s.turn(2)
        s.toss = s.total(0, got)
        s.tossed(got)
        s.at = 3
        return s.projected(s.toss)

    @step("got", "z")
    def early(s, got, z):
        s.turn(3)
        f, k, out = s.f, s.net.samples, {}
        if f.hashed:
            s.toss = s.total(0, got)
            s.tossed(got)
        s.need(K3=s.within("K3", sum((z - s.z) ** 2), len(s.o) * f.r["b1"]))
        s.zsum, n = z, f.m + 8 + 10 * s.G
        s.view(z)

        def make():
            chi, x, beta = f.res(3 * f.m, "chi", s.dg).reshape(3, -1), np.eye(3, k=-1, dtype=int).astype(object), np.zeros((3, 3), object)
            x[:, -1] = [-c for c in f.r["field"][3]]
            for c in f.res(3, "beta", s.dg)[::-1]:
                beta = (beta.dot(x) + c * EYE(3)) % f.Q
            g = np.array([join(s.gm.T.astype(float) @ limbs(c, f.size)) % f.Q for c in chi])
            wf, cw = np.zeros((3, n), object), f.res(2 * n, s.toss, "columns").reshape(2, n)
            wf[:, :f.m], wf[:, [f.m, n - 5, n - 4]], wf[:, n - 3:], cw[:, f.m + 1:f.m + 3] = chi, EYE(3), beta, EYE(2)
            return chi, g, np.array([-f.adjoint(flip(f.cut(y)).reshape(-1), s.a) % f.Q for y in g]), wf, cw, np.concatenate([EYE(3), beta], 1)
        s.chi, s.g, s.wl, s.wf1, s.cw, s.wz = f.once(make, "early", s.dg)
        own = s.lam * s.wl.dot(k.share(s.i))
        for h in s.to():
            w, m = s.held[h]
            x = (s.wf1.dot(w) + own) % f.Q, s.cw.dot(w) % f.Q
            x = *x, flow(64, "tags", s.dg, s.i, h, *x, m.dot(s.cw.T) % f.Q, (s.wf1.dot(k.g.dot(m)) + s.lam * s.wl.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "early", s.dg, *x)
            s.count("early test", (x[0], f.w), (x[1], f.w), 96)
        s.held, s.at = {h: (w[:-5], m[:, :-5]) for h, (w, m) in s.held.items()}, 5
        return out

    def verify(s, hand):
        f, k, (given, tops) = s.f, s.net.samples, s.got
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(len(x[0]) == 3 and len(x[1]) == 2 and x[3] == s.tag(j, s.i, "early", s.dg, *x[:3]) for j, x in hand.items()))
        key = {j: s.keyed_on(j, f.Q, [("y", 0, tops[j]), ("handed", s.slice(j, s.i, len(x[0])), x[0])], x[1]) for j, x in given.items()}
        d = {j: obj(k.digits(j, s.i)) for j in s.o}
        s.marked({j: x[2] == flow(64, "tags", s.dg, j, s.i, *x[:2], (key[j].dot(s.cw.T) - np.outer(d[j], x[1])) % f.Q,
                                  (s.wf1.dot(k.g.dot(key[j])) + f.weight(s.S, j) * s.wl.dot(k.share_keys(j, s.i)) - k.g.dot(d[j]) * x[0]) % f.Q) for j, x in hand.items()})
        s.key = {j: v[:, :-5] for j, v in key.items()}
        target = s.chi.dot(s.zsum - s.z) - s.g.dot(s.sum - s.ct + s.pad)
        return not any((sum(x[0] for x in hand.values()) + s.wz.dot(s.pads(s.i)) - target) % f.Q)

    def quads(s):
        f, ring = s.f, s.f.ring
        (u, v), apart = map(list, zip(*f.pairs)), obj(x != y for x, y in f.pairs)[:, None]
        back = lambda j, k: ring.back(ring.mul(s.a[:, j, u], s.a[:, k, v]), f.Q)
        return ring.to(np.array([(back(j, k) + apart * back(k, j)) % f.Q for j, k in s.prods]))

    @step("hand")
    def multiply(s, hand):
        s.turn(5)
        f, ring, (a, b) = s.f, s.f.ring, map(list, zip(*s.prods))
        s.need(K4=not s.judges() or s.verify(hand))
        ct = f.once(lambda: ring.to(f.cut(s.sum)), "ct", s.dg)
        pub = f.once(lambda: ring.back(ring.mul(ct[:, a], ct[:, b]), f.Q), "ct2", s.dg)
        quad = ring.back(ring.add(ring.mul(f.once(s.quads, "aa", s.sid), s.own[0][:, None, f.rank:]), 2), f.Q)
        ax, ph = ring.to(f.cut(s.ax)), ring.to(f.cut(s.ph), 80)
        ds = s.lam * quad - ring.back(ring.mul(ct[:, a], ax[:, b]), f.Q) - ring.back(ring.mul(ct[:, b], ax[:, a]), f.Q)
        ow, pm = ring.exact(ring.mul(ph[:, a], ph[:, b])), chain(s.net.rng, f.r["pm"], 256 * len(a)).reshape(-1, 256)
        x = (ds - ow + pm + pub * (s.i == s.S[0]) + np.array([s.zs(256, "product", e, s.dg) for e in range(len(a))])) % f.Q
        s.ps, cb = ring.slots(x - pm + ow).reshape(-1, 256), bt(len(s.S)) - 43
        s.count("products", ((x << cb) // f.Q, cb))
        s.at = 6
        return (x << cb) // f.Q, s.squares([0, 1])

    def squares(s, blocks):
        s.live = list(blocks)
        return np.concatenate([s.shares([{("sq", x): 1} for x in s.sources([b])], "square", b, s.dg) for b in blocks])

    def shares(s, forms, *label):
        def own(x):
            if x is None or x[0] not in ("sq", "pr"):
                return s.i == s.S[0] if x is None else s.sh[s.place[x]]
            u, v = (s.place[x[1]],) * 2 if x[0] == "sq" else (s.place["s", x[1], x[2]], s.place["s", x[1], x[3]])
            return s.ps[s.prods.index((u // 256, v // 256)), u % 256]
        out = (obj(sum(c * own(x) for x, c in f.items()) for f in forms) + s.zp(len(forms), *label)) % P
        s.count("openings", (out, 44))
        return out

    def opened_squares(s, squares):
        s.need(form=len(squares) == len(s.live) * s.K * SQ, C7=lambda: s.f.once(lambda: all(x and residue(x) for x in squares), "C7", squares))
        ks = [k for b in s.live for k in range(b * s.K, b * s.K + s.K)]
        s.sqv, s.known = s.sqv | {k: [int(x) for x in squares[e * SQ:e * SQ + SQ]] for e, k in enumerate(ks)}, s.known | {k: {} for k in ks}
        s.view(squares)
        return s.ahead()

    @step("squares", "cy")
    def first(s, squares, cy):
        s.turn(6)
        s.need(carries=set(cy) == set(s.mine(range(len(s.prods)))) and all(len(v) == 256 and 0 <= min(v) and max(v) <= len(s.S) for v in cy.values()))
        s.ps = s.ps.copy()
        for e, v in cy.items():
            s.ps[e] = (s.ps[e] - s.f.ring.slots(s.f.Q * v)) % P
        return s.opened_squares(squares)

    @step("b")
    def word(s, b):
        s.turn("idle")
        s.need(word=b == s.next < s.B)
        s.next, s.at = b + 1, 8
        s.view("word", b)
        return s.squares([b])

    @step("squares")
    def later(s, squares):
        s.turn(8)
        return s.opened_squares(squares)

    def ahead(s):
        def make():
            forms = {(k, j): f for b in s.live for k in range(b * s.K, b * s.K + s.K) for j, f in coin(k, s.sqv[k], s.known[k]).items() if j not in s.known[k]}
            if s.sums is None:
                forms.update({("c", g, l): prog.spare(g, l, SQ, MQ) for g in range(s.G) for l in range(LANES)})
            return forms
        s.wait = s.f.once(make, "forms", s.dg)
        if s.wait:
            s.at = 7
            return s.shares(list(s.wait.values()), "prep", s.dg)
        s.ready, s.live, s.at = s.ready | {b: s.dg for b in s.live}, [], "idle"
        return True

    @step("sums")
    def program(s, sums):
        s.turn(7)
        s.need(form=len(sums) == len(s.wait))
        s.sums, s.known = dict(s.sums or {}), {k: dict(v) for k, v in s.known.items()}
        for x, t in zip(s.wait, sums):
            (s.known[x[0]] if len(x) == 2 else s.sums).update({x[1] if len(x) == 2 else x: int(t)})
        s.view(sums)
        return s.ahead()

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        b = k // s.K
        s.need(ready=b in s.ready and not s.ended, block_state=s.state.get(b) == "scored", group=group in s.groups - s.called, counts=set(scores) == set(s.S))
        s.state[b], s.called = "done", s.called | {group}
        pick = s.f.once(lambda: whole._steer.steer(s.grp.steer, whole._mldsa.message_hash(s.grp.pk, b"", s.content[b][1]), (cells * 4092 + len(s.S) * 2046) % q), "steer", cells, s.content[b][1])
        s.takes(b, "proved", own_score=scores[s.i] == s.scores[k], pick=pick[2] == s.content[b][2][k], window=inside(s.known[k][MQ] + sum(scores.values())))
        s.call = dict(k=k, b=b, group=group, scores=scores, c=pick[3], v1=H(s.content[b][0], s.ready[b], k, group, scores))
        s.made = s.f.once(lambda: lanes(k, group, s.sqv[k], s.known[k], s.call["v1"]), "made", s.call["v1"])
        s.link = [(s.mu[b, j] + s.lw[k][j] * s.e[k]) % P for j in range(LINK)]
        return dict(link=s.link, eps=s.shares([f for x in s.made for f in x["eps"]], "eps", s.call["v1"]))

    @step("links", "eps")
    def weigh_call(s, links, eps):
        c = s.call
        s.need(ready=not s.ended, block_state=s.state[c["b"]] == "proved")
        s.takes(c["b"], "weighed", counts=set(links) == set(s.S) and all(len(x) == LINK for x in links.values()), own_link=links.get(s.i) == s.link, form=len(eps) == LANES * (SQ + MQ))
        c.update(links=links, v2=H(c["v1"], links, eps))
        found = s.f.once(lambda: claims(c["k"], c["b"], c["group"], s.made, [[int(x) for x in e] for e in eps.reshape(LANES, -1)],
                                        [s.sums["c", c["group"], l] for l in range(LANES)], [sum(x) % P for x in zip(*links.values())], s.lw[c["k"]]), "claims", c["v2"])
        return s.check(c["group"], [f for f, _ in found], [t for _, t in found], c["v2"])

    @step("hand", "links")
    def answer(s, hand, links):
        s.need(ready=not s.ended)
        return Signer.answer.__wrapped__(s, hand, links)


class Levers(Run):
    """The coordinator. It counts the rounds of the chain and the bits that it hands to each party for sums and carries."""

    def __init__(x, world, S, task):
        x.net, x.disk, x.grp = world
        x.f, x.S, x.lies, x.p, x.rounds, x.down = x.disk.f, S, {}, {i: Lever(x.net, i, x.disk) for i in S}, 0, Counter()
        x.f.memo.clear()
        for p in x.p.values():
            p.setup(x.grp, task)
        x.task, x.o, x.cells, x.picks = task, {}, {}, {}

    def each(x, name, who=None, **m):
        x.rounds += name in ("start", "upload", "toss1", "project", "early", "multiply", "first", "program", "prove", "weigh_call", "answer")
        return Run.each(x, name, who, **m)

    def branch(x, lies, judge=None):
        y = Run.branch(x, lies, judge)
        y.cells, y.picks, y.down = dict(x.cells), dict(x.picks), Counter(x.down)
        for p in y.p.values():
            p.nonces = dict(p.nonces)
        return y

    lead = property(lambda x: x.p[x.S[0]])
    share_out = lambda x, rows: lambda i: {e: rows[e] for e in x.p[i].mine(range(len(rows)))}

    def tested(x, msg=None):
        """From the reply to Upload to the messages of Multiply."""
        up, f, edge, log = x.up, x.f, 256 * x.lead.last, (len(x.S) - 1).bit_length()
        ct = x.lie("ct", sum(m["ct"] for m in up.values()))
        qu, ct = x.lie("qu", (ct[:edge] >> f.w - f.t).reshape(-1, 256)), np.append(ct[:edge] % (1 << f.w - f.t), ct[edge:])
        x.down["samples"] = (len(ct) * (f.w - f.t) + (len(ct) - edge) * log + edge * log / len(x.S)) / 8
        got = x.each("toss1", ct=ct, qu=x.share_out(qu), cm={j: m["cm"] for j, m in up.items()}, hand=x.handed({j: m["hand"] for j, m in up.items()}), more={j: m["more"] for j, m in up.items()},
                     tops=lambda h: {j: m["tops"] for j, m in up.items() if j != h})
        if not got:
            return None
        pieces, z = x.echo({j: m[0] for j, m in got.items()}), {j: m[1] for j, m in got.items()}
        z = z if f.hashed else x.each("project", got=pieces)
        got = z and x.each("early", got=pieces if f.hashed else None, z=x.lie("z", sum(z.values())))
        if got and msg:
            x.scored(0, msg)
        x.made = got and x.each("multiply", hand=lambda h: x.handed(got)(h) if x.p[h].judges() else None)
        return x.made

    def carried(x):
        """The carries, the squares of the first two blocks, and their programs."""
        f, lead, cb = x.f, x.lead, bt(len(x.S)) - 43
        c = 2 * sum(m[0] for m in x.made.values()) + len(x.S)
        cy = c + (1 << cb) >> cb + 1
        x.net.room["carry"] = max(x.net.room.get("carry", 0), abs(c - (cy << cb + 1)).max() / 2**cb)
        off = f.ring.slots(f.Q * cy).reshape(-1, 256)
        x.true = sum(p.sh for p in x.p.values()) % P
        x.false = sum(int(sum((sum(p.ps[e] for p in x.p.values()) - off[e] - x.true[256 * a:256 * a + 256] * x.true[256 * b:256 * b + 256]) % P != 0)) for e, (a, b) in enumerate(lead.prods))
        x.down["carries"] = cy.size * (len(x.S) - 1).bit_length() / len(x.S) / 8
        squares = (sum(m[1] for m in x.made.values()) - obj(off[divmod(lead.place[y], 256)] for y in lead.sources([0, 1]))) % P
        return x.finish(x.each("first", squares=squares, cy=x.share_out(x.lie("cy", cy))))

    def opens(x, b): return (lambda got: got and x.each("later", squares=x.lie("squares", sum(got.values()) % P)))(x.each("word", b=b))

    def finish(x, got):
        while got and x.lead.at == 7:
            got = x.each("program", sums=x.lie("sums", sum(got.values()) % P))
        return got

    def passing(x, b): return [k for k in x.o if k // x.task[1] == b and inside(x.lead.known[k][MQ] + sum(x.o[k].values()))]

    def coin(x, k):
        bits = [int(x.true[x.lead.place["s", k, i]] < P // 2) for i in range(SQ)]
        return prog.value(CHAIN, POINTS, next((i for i in range(CHAIN) if not bits[i]), CHAIN), sum(v << i for i, v in enumerate(bits[CHAIN:]))), (x.lead.known[k][MQ] + x.true[x.lead.place["u", k]]) % P
