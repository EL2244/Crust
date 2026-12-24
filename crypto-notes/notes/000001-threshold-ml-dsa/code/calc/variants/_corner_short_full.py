"""The short session of proofs/glaze-samples-short.md at full size, on the parties of _lasting_levers_full.py: nonces in stock, the test in one round, wires on sixes and early differences."""
import _corner_short as short
from _inputs_kit import Refused
from _lasting_levers_full import *

BIG_, TWO, SRC_, MASKS_ = short.plan(CHAIN, POINTS)
NQ = len(SRC_) + sum(map(len, MASKS_.values()))
at = lambda k, x: None if x is None else ("u", k) if x == ("u",) else ("x", (k, x[1]), (k, x[2])) if x[0] == "x" else (k, x)
named_ = lambda k, f: {at(k, x): c for x, c in f.items()}


def placed(size, blocks, groups, early):
    coins, where, pairs = range(size * blocks), {}, set()
    two = [(k, p) for k in coins for p in TWO]
    rows = [{e: (k, v) for e, v in u.items()} for u in BIG_ for k in coins] + [{e + 3 * y: (k, p[y]) for e, (k, p) in enumerate(two[i:i + 3]) for y in (0, 1)} for i in range(0, len(two), 3)]
    for y, u in enumerate(rows):
        six, slot = divmod(y, 256)
        where.update({v: (6 * six + e) * 256 + slot for e, v in u.items()})
        pairs |= {(6 * six + a, 6 * six + b) for a, b in short.CROSS if a in u and b in u and (y < len(BIG_) * len(coins) or b == a + 3)}
    rest = [(k, x) for k in coins for x in SRC_ if (k, x) not in where]
    rest += [x for g in (coins if early else range(groups)) for l in range(LANES + early) for x in [("sp", g, l, i) for i in range(NQ)] + [("v", g, l)]]
    last = [("u", k) for k in coins] + [("mu", b, j) for b in (coins if early else range(blocks)) for j in range(LINK)]
    n = 256 * max(-(-(len(where) + len(rest) + len(last)) // 256), 6 * -(-len(rows) // 256))
    empty = sorted(set(range(n)) - set(where.values()))
    where.update(zip(rest, empty))
    where.update(zip(last, empty[-len(last):]))
    return where, n, [(j, j) for j in range(n // 256)] + sorted(pairs), empty[-len(last)] // 256


def lanes(k, spare, count, opened, known, seed):
    """For each lane the weights and the forms of the differences on the spare set."""
    forms, out = short.coin(CHAIN, POINTS, opened, known), []
    for l in range(count):
        got = short.lane(CHAIN, POINTS, forms, lambda x: words(seed, repr((k, l, x)), 1, x[0] == "omega")[0])
        if got is None:
            return None
        out.append((got[0], got[1], [named_(k, f) | {("sp", spare, l, i): P - 1} for i, f in enumerate(got[2])]))
    return out


def claims(k, mu, spare, made, df, opened, known, sums, link, weights):
    forms = short.coin(CHAIN, POINTS, opened, known)
    out = [(f, t) for x, ts in zip(made, df) for f, t in zip(x[2], ts)] + [({("mu", mu, j): 1, ("u", k): weights[j]}, link[j]) for j in range(LINK)]
    for l, ((psi, on, _), ts) in enumerate(zip(made, df)):
        lam = prog.mix(*[(-psi[m], named_(k, {x: c for x, c in f.items() if x is None or x[0] != "x"})) for m, f in forms.items()],
                       (1, {None: sum(psi[m] * known[m] for m in forms) + sum(on[x] * y for x, y in zip(SRC_, opened))}), (1, {("sp", spare, l, i): -2 * t for i, t in enumerate(ts)}), (-1, {("v", spare, l): 1}))
        out.append((lam, (sum(t * t for t in ts) + sums["c", spare, l]) % P))
    return out


class Short(Lever):
    def setup(s, group, task):
        s.grp, s.task, (_, s.K, s.B, s.G, s.one, s.soon) = group, task, task
        s.place, s.n, s.prods, s.last = s.f.once(lambda: placed(s.K, s.B, s.G, s.soon), "layout", task)
        s.coins, s.state, s.known, s.scores, s.nonces, s.content, s.sums, s.over = range(s.K * s.B), {}, {}, {}, {}, {}, None, False
        s.sqv, s.ready, s.live, s.next, s.stock, s.made = {}, {}, [], 1, set(), {}
        s.need(cap=s.n <= s.f.r["slots"])

    @step()
    def stocked(s):
        x = s.fresh(64)
        s.stock.add(x)
        return x

    @step("S", "task", "nonces")
    def upload(s, S, task, nonces):
        s.need(own_nonce=nonces.get(s.i) in s.stock, size=s.disk.T <= len(S) <= 32 and len(set(S)) == len(S) and s.i in S, unmarked=not s.marks & set(S), task=task == s.task)
        s.stock = s.stock - {nonces[s.i]}
        s.S, s.o, s.nonce, s.at, s.sent = list(S), [j for j in S if j != s.i], nonces[s.i], 0, Counter(nonces=64)
        if not s.one:
            return Lever.upload.__wrapped__(s, nonces)
        f, r, g, n = s.f, s.f.r, s.net.rng, s.n
        s.sid = s.dg = flow(64, "sid", s.S, s.task, nonces)
        s.a, s.lam, s.own = f.vectors((s.disk.name, s.task[0]), s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * f.ring.back(f.ring.add(f.ring.mul(s.a, s.own[0][:, None, :f.rank]), 2), f.Q).reshape(-1) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.ph, s.y, s.zeta = nz - (sa - s.ct), chain(g, r["y"], f.m), (s.zs(f.m, "one, first", s.sid), s.zs(f.m, "one, second", s.sid))
        s.sh, s.Y, s.groups, s.rnd = f.ring.slots(s.ph), near(chain(g, r["Y"], 5 * s.G), 0), set(range(s.G)), [s.fresh(64)]
        s.ys, s.held, hand = s.sample(f.Q, np.append(s.y + s.zeta[0], s.zeta[1]) % f.Q, "y"), {}, {}
        s.count("listed samples", (s.ys["top"], 148))
        for h in s.o:
            w = np.concatenate([f.res(2, s.fresh()), s.Y + s.toward(h, 5 * s.G, "zeta"), s.toward(h, 5 * s.G, "zeta'")]) % f.Q
            x = s.sample(f.Q, w, "handed", s.slice(s.i, h, len(w)))
            ctr, m = s.tagged(h, [s.ys, x])
            s.held[h], hand[h] = (np.append(s.ys["w"], w), m), (x["top"], ctr, s.tag(s.i, h, 1, s.sid, s.ys["top"], x["top"], ctr))
            s.count("handed samples", (x["top"], 148), unary(ctr), 32)
        s.count("samples", (sa >> f.t, f.w - f.t))
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, 0, s.rnd[0])], 1
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=s.listed(), tops=s.ys["top"])

    def beta(s):
        x, b = np.eye(3, k=-1, dtype=int).astype(object), np.zeros((3, 3), object)
        x[:, -1] = [-c for c in s.f.r["field"][3]]
        for c in s.f.res(3, "beta", s.d1)[::-1]:
            b = (b.dot(x) + c * EYE(3)) % s.f.Q
        return b

    def claimed(s, j, c):
        """The weights of the two claims of prover j, on its listed places and on its share."""
        def make():
            f = s.f
            chi = f.res(2 * f.m, "chi", s.d1, j, c).reshape(2, -1)
            g = [join(s.gm.T.astype(float) @ limbs(y, f.size)) % f.Q for y in chi]
            return chi, np.concatenate([chi, chi.reshape(2, -1, 3).dot(s.b).reshape(2, -1) % f.Q], 1), np.array([-f.adjoint(flip(f.cut(y)).reshape(-1), s.a) % f.Q for y in g])
        return s.f.once(make, "claimed", s.d1, j, c)

    def columns(s, j, h, top, ctr):
        n = 2 * s.f.m + len(top)
        cw = s.f.res(2 * n, "columns", s.d1, j, h, top, ctr).reshape(2, n)
        cw[:, 2 * s.f.m:2 * s.f.m + 2] = EYE(2)
        return cw

    turned_ = lambda s, v: v.reshape(-1, 3).dot(s.b.T).reshape(-1) % s.f.Q
    cut_ = lambda s, v: np.concatenate([np.zeros((*v.shape[:-1], s.f.m + 3), object), v[..., 2 * s.f.m + 2:]], -1)      # Check reads the places of groups from m + 3 on

    @step("ct", "qu", "cm", "hand", "more", "tops")
    def toss1(s, ct, qu, cm, hand, more, tops):
        if not s.one:
            return Lever.toss1.__wrapped__(s, ct, qu, cm, hand, more, tops)
        s.turn(1)
        f, edge, k, out = s.f, 256 * s.last, s.net.samples, {}
        s.need(form=len(ct) == s.n and min(ct) >= 0 and max(ct[:edge], default=0) >> f.w - f.t == 0 and max(ct[edge:]) < len(s.S) << f.w - f.t, own_commitment=cm.get(s.i) == s.cms,
               quotient=set(qu) == set(s.mine(range(s.last))) and all(len(v) == 256 and 0 <= min(v) and max(v) < len(s.S) for v in qu.values()),
               samples_first=set(hand) == set(tops) == set(s.o) and all(len(tops[j]) == 2 * f.m and len(x[0]) == 2 + 10 * s.G and x[1][0].max() < 256 for j, x in hand.items()),
               tag_on_samples=lambda: all(x[2] == s.tag(j, s.i, 1, s.sid, tops[j], *x[:2]) for j, x in hand.items()))
        s.sum, s.cm, s.more, s.got = ((ct << f.t) + (len(s.S) << f.t - 1)) % f.Q, cm, more, (hand, tops)
        move = np.zeros(s.n, object)
        for j, v in qu.items():
            move[256 * j:256 * j + 256] = v * ((1 << f.w) - f.Q)
        s.ct, s.ph = s.ct - move, s.ph - move
        s.sh = f.ring.slots(s.ph)
        s.view(ct, cm, more, {**tops, s.i: s.ys["top"]})
        s.d1 = s.dg
        s.gm, top = f.once(lambda: matrix(H("G", s.d1), f.m, s.n), "G", s.d1)
        s.need(K2=s.within("K2", top, f.r["gram"][0] / f.r["gram"][1] * f.r["slots"] * 128**2))
        s.b = s.beta()
        s.c = s.bend((s.y + s.zeta[0] + s.turned_(s.zeta[1]) - small_dot(s.gm, s.ax, 9)) % f.Q)
        _, wf, wl = s.claimed(s.i, s.c)
        s.count("early test", (s.c, f.w))
        for h in s.to():
            (w, m), top = s.held[h], s.sent_to[h]
            cw = s.columns(s.i, h, *top)
            x = cw.dot(w) % f.Q
            x = x, flow(64, "tags", s.d1, s.i, h, s.c, x, m.dot(cw.T) % f.Q, (wf.dot(k.g.dot(m)[:2 * f.m]) + s.lam * wl.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "early", s.d1, s.c, *x)
            s.count("early test", (x[0], f.w), 96)
        s.held = {h: (s.cut_(w), s.cut_(m)) for h, (w, m) in s.held.items()}
        return s.opening(0, 5), s.c, out

    bend = staticmethod(lambda c: c)

    def verify(s, hand):
        if not s.one:
            return Lever.verify(s, hand)
        f, k, (given, tops), (cs, hand) = s.f, s.net.samples, s.got, hand
        s.need(tag_on_opening=lambda: set(hand) == set(cs) == set(s.o) and all(len(cs[j]) == f.m and len(x[0]) == 2 and x[2] == s.tag(j, s.i, "early", s.d1, cs[j], *x[:2]) for j, x in hand.items()))
        key = {j: s.keyed_on(j, f.Q, [("y", 0, tops[j]), ("handed", s.slice(j, s.i, len(x[0])), x[0])], x[1]) for j, x in given.items()}
        d, ok = {j: obj(k.digits(j, s.i)) for j in s.o}, {}
        for j, x in hand.items():
            (chi, wf, wl), cw = s.claimed(j, cs[j]), s.columns(j, s.i, *given[j][:2])
            ok[j] = x[1] == flow(64, "tags", s.d1, j, s.i, cs[j], x[0], (key[j].dot(cw.T) - np.outer(d[j], x[0])) % f.Q,
                                 (wf.dot(k.g.dot(key[j])[:2 * f.m]) + f.weight(s.S, j) * wl.dot(k.share_keys(j, s.i)) - k.g.dot(d[j]) * chi.dot(cs[j])) % f.Q)
        s.marked(ok)
        s.key = {j: s.cut_(v) for j, v in key.items()}
        z = cen(sum(cs.values()) + s.zeta[0] + s.turned_(s.zeta[1]) + small_dot(s.gm, (s.sum - s.ct + s.pad) % f.Q, 9), f.Q)
        s.need(K3=s.within("K3", sum(z ** 2), len(s.o) * f.r["b1"]))
        return True

    @step("hand", "got?", "cs?")
    def multiply(s, hand, got=None, cs=None):
        if s.one:
            s.turn(5)
            s.toss = s.total(0, got)
            s.tossed(got)
            s.view({**cs, s.i: s.c})
            hand, s.at = (cs, hand), 5
        return Lever.multiply.__wrapped__(s, hand)

    def opens_first(s, blocks): return [f for b in blocks for k in range(b * s.K, b * s.K + s.K) for f in [{("sq", (k, x)): 1} for x in SRC_] + [named_(k, y) for m, y in short.coin(CHAIN, POINTS, None, {}).items() if m in MASKS_[0]]]

    def squares(s, blocks):
        s.live = list(blocks)[:1]
        return s.shares(s.opens_first(s.live), "square", s.live[0], s.dg)

    def product(s, x):
        u, v = (s.place[x[1]],) * 2 if x[0] == "sq" else (s.place[x[1]], s.place[x[2]])
        return s.prods.index((u // 256, v // 256)), u % 256

    def shares(s, forms, *label):
        own = lambda x: s.i == s.S[0] if x is None else s.ps[s.product(x)] if x[0] in ("sq", "x") else s.sh[s.place[x]]
        out = (obj(sum(c * own(x) for x, c in f.items()) for f in forms) + s.zp(len(forms), *label)) % P
        s.count("openings", (out, 44))
        return out

    def opened_squares(s, squares):
        size, names = len(SRC_) + len(MASKS_[0]), [m for m in short.coin(CHAIN, POINTS, None, {}) if m in MASKS_[0]]
        s.need(form=len(squares) == s.K * size, C7=lambda: s.f.once(lambda: all(x and residue(x) for x in squares.reshape(-1, size)[:, :len(SRC_)].flat), "C7", squares))
        for k, v in zip(range(s.live[0] * s.K, s.live[0] * s.K + s.K), squares.reshape(-1, size)):
            s.sqv, s.known = s.sqv | {k: [int(x) for x in v[:len(SRC_)]]}, s.known | {k: dict(zip(names, map(int, v[len(SRC_):])))}
        s.view(squares)
        return s.ahead()

    def ahead(s):
        ks = [k for b in s.live for k in range(b * s.K, b * s.K + s.K)]

        def make():
            forms, made = {(k, m): named_(k, f) for k in ks for m, f in short.coin(CHAIN, POINTS, s.sqv[k], s.known[k]).items() if m not in s.known[k]}, {}
            spare = lambda g, l: {**{("sq", ("sp", g, l, i)): 1 for i in range(NQ)}, ("v", g, l): P - 1}
            forms.update({("c", g, l): spare(g, l) for g in (ks if s.soon else range(s.G)) for l in range(LANES + s.soon) if ("c", g, l) not in (s.sums or {})})
            for k in ks if s.soon and (ks[0], ("u",)) in forms else ():
                made[k] = lanes(k, k, LANES + 1, s.sqv[k], s.known[k], H("early", s.dg))
                forms.update({("d", k, l, i): f for l, x in enumerate(made[k] or ()) for i, f in enumerate(x[2])})
                forms.update({("l", k, j): {("mu", k, j): 1, ("u", k): s.lw[k][j]} for j in range(LINK)})
            return forms, made
        s.wait, made = s.f.once(make, "forms", s.dg)
        s.need(pivot=None not in made.values())
        s.made = s.made | made
        if s.wait:
            s.at = 7
            return s.shares(list(s.wait.values()), "prep", s.dg)
        s.ready, s.live, s.at = s.ready | {b: s.dg for b in s.live}, [], "idle"
        return True

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        b = k // s.K
        s.need(ready=b in s.ready and not s.ended, block_state=s.state.get(b) == "scored", group=group in s.groups - s.called, counts=set(scores) == set(s.S))
        s.state[b], s.called = "done", s.called | {group}
        pick = s.f.once(lambda: whole._steer.steer(s.grp.steer, whole._mldsa.message_hash(s.grp.pk, b"", s.content[b][1]), (cells * 4092 + len(s.S) * 2046) % q), "steer", cells, s.content[b][1])
        s.takes(b, "proved", own_score=scores[s.i] == s.scores[k], pick=pick[2] == s.content[b][2][k], window=inside(s.known[k]["u",] + sum(scores.values())))
        s.call = c = dict(k=k, b=b, group=group, scores=scores, c=pick[3], v1=H(s.content[b][0], s.ready[b], k, group, scores))
        s.link = [(s.mu[k if s.soon else b, j] + s.lw[k][j] * s.e[k]) % P for j in range(LINK)]
        if s.soon:
            df = [[s.sums["d", k, l, i] for i in range(NQ)] for l in range(LANES + 1)]
            found = s.f.once(lambda: claims(k, k, k, s.made[k], df, s.sqv[k], s.known[k], s.sums, [s.sums["l", k, j] for j in range(LINK)], s.lw[k]), "claims", c["v1"])
            return dict(link=s.link, hand=s.check(group, [f for f, _ in found], [t for _, t in found], c["v1"]))
        s.now = s.f.once(lambda: lanes(k, group, LANES, s.sqv[k], s.known[k], c["v1"]), "made", c["v1"])
        s.takes(b, "proved", pivot=s.now is not None)
        return dict(link=s.link, eps=s.shares([f for x in s.now for f in x[2]], "eps", c["v1"]))

    @step("links", "eps")
    def weigh_call(s, links, eps):
        c = s.call
        s.need(ready=not s.ended, block_state=s.state[c["b"]] == "proved")
        s.takes(c["b"], "weighed", counts=set(links) == set(s.S) and all(len(x) == LINK for x in links.values()), own_link=links.get(s.i) == s.link, form=len(eps) == LANES * NQ)
        c.update(links=links, v2=H(c["v1"], links, eps))
        found = s.f.once(lambda: claims(c["k"], c["b"], c["group"], s.now, [[int(x) for x in e] for e in eps.reshape(LANES, -1)], s.sqv[c["k"]], s.known[c["k"]], s.sums,
                                        [sum(x) % P for x in zip(*links.values())], s.lw[c["k"]]), "claims", c["v2"])
        return s.check(c["group"], [f for f, _ in found], [t for _, t in found], c["v2"])

    def holds(s, j, links):
        (e, mu), c = s.net.nodes[s.sid, j], s.call
        k = c["k"]
        return [(mu[k if s.soon else c["b"], i] + s.lw[k][i] * e[k]) % P for i in range(LINK)] == links[j] and (c["scores"][j] - e[k] - s.net.theta[s.sid, j, k]) % P == 0

    @step("hand", "links")
    def answer(s, hand, links):
        s.need(ready=not s.ended)
        if s.soon:
            c = s.call
            s.need(block_state=s.state[c["b"]] == "proved")
            s.state[c["b"]], s.over = "weighed", True
            s.need(counts=set(links) == set(s.S) and all(len(x) == LINK for x in links.values()), own_link=links[s.i] == s.link, link_sum=[sum(x) % P for x in zip(*links.values())] == [s.sums["l", c["k"], j] for j in range(LINK)])
            c.update(links=links, v2=H(c["v1"], links))
        try:
            return Signer.answer.__wrapped__(s, hand, None)
        except Refused:
            s.over = True      # a refusal in the call above, also one at the proofs, stops each later Prove, Weigh and Answer
            raise


class Shorts(Levers):
    def __init__(x, world, S, task):
        Levers.__init__(x, world, S, (task[0], 1, 1, 1))
        x.p, x.task = {i: Short(x.net, i, x.disk) for i in S}, task
        for p in x.p.values():
            p.setup(x.grp, task)

    def upload(x):
        x.kept = x.each("stocked")
        x.up = x.each("upload", S=x.S, task=x.task, nonces=x.kept)
        for i, m in x.up.items():
            x.p[i].sent_to = {h: y[:2] for h, y in m["hand"].items()}
        return x.up

    def tested(x, msg=None):
        if not x.lead.one:
            return Levers.tested(x, msg)
        up, f, edge, log = x.up, x.f, 256 * x.lead.last, (len(x.S) - 1).bit_length()
        ct = x.lie("ct", sum(m["ct"] for m in up.values()))
        qu, ct = x.lie("qu", (ct[:edge] >> f.w - f.t).reshape(-1, 256)), np.append(ct[:edge] % (1 << f.w - f.t), ct[edge:])
        x.down["samples"] = (len(ct) * (f.w - f.t) + (len(ct) - edge) * log + edge * log / len(x.S)) / 8
        got = x.each("toss1", ct=ct, qu=x.share_out(qu), cm={j: m["cm"] for j, m in up.items()}, hand=x.handed({j: m["hand"] for j, m in up.items()}), more={j: m["more"] for j, m in up.items()},
                     tops=lambda h: {j: m["tops"] for j, m in up.items() if j != h})
        if not got:
            return None
        cs = x.lie("cs", {j: m[1] for j, m in got.items()})
        x.made = x.each("multiply", hand=lambda h: {j: m[2][h] for j, m in got.items() if j != h} if x.p[h].judges() else None, got=x.echo({j: m[0] for j, m in got.items()}), cs=lambda h: {j: c for j, c in cs.items() if j != h})
        if x.made and msg:
            x.scored(0, msg)
        return x.made

    def carried(x):
        f, lead, cb = x.f, x.lead, bt(len(x.S)) - 43
        c = 2 * sum(m[0] for m in x.made.values()) + len(x.S)
        cy = c + (1 << cb) >> cb + 1
        x.net.room["carry"] = max(x.net.room.get("carry", 0), abs(c - (cy << cb + 1)).max() / 2**cb)
        off = f.ring.slots(f.Q * cy).reshape(-1, 256)
        x.true = sum(p.sh for p in x.p.values()) % P
        x.false = sum(int(sum((sum(p.ps[e] for p in x.p.values()) - off[e] - x.true[256 * a:256 * a + 256] * x.true[256 * b:256 * b + 256]) % P != 0)) for e, (a, b) in enumerate(lead.prods))
        x.down["carries"] = cy.size * (len(x.S) - 1).bit_length() / len(x.S) / 8
        back = obj(sum(off[lead.product(y)] for y in g if y[0] in ("sq", "x")) for g in lead.opens_first([0]))
        return x.finish(x.each("first", squares=x.lie("first", (sum(m[1] for m in x.made.values()) - back) % P), cy=x.share_out(x.lie("cy", cy))))

    def passing(x, b): return [k for k in x.o if k // x.task[1] == b and inside(x.lead.known[k]["u",] + sum(x.o[k].values()))]

    def coin(x, k):
        bits = [int(x.true[x.lead.place[k, y]] < P // 2) for y in SRC_]
        return prog.value(CHAIN, POINTS, next((i for i in range(CHAIN) if not bits[i]), CHAIN), sum(v << i for i, v in enumerate(bits[CHAIN:]))), (x.lead.known[k]["u",] + x.true[x.lead.place["u", k]]) % P

    def call(x, k, group):
        if not x.lead.soon:
            return Levers.call(x, k, group)
        got = x.each("prove", k=k, group=group, scores=x.o[k], cells=x.cells[k])
        return got and x.each("answer", x.judge, hand=x.handed({j: m["hand"] for j, m in got.items()}), links=x.lie("links", {j: m["link"] for j, m in got.items()}))
