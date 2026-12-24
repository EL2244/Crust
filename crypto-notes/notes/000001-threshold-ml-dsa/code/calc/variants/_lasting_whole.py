"""Signers and a coordinator for lasting_whole_run.py and lasting_whole_main.py: the early order, with the late check or the final check, on a key on small groups.

The row is row 142 of proofs/glaze-groups.md fitted again, by refit() of glaze_joined_prices.py, to Rime's steering with no centred row. The key is made as in group_keys_toy.py,
at the widths (0.7, 0.45) on groups of four, with responses modulo q. Latents are plain normal vectors, and commitments and proofs of scores are ideal.
"""
import copy
from itertools import combinations
from math import lcm, log, sqrt

import _lasting_program as prog
from _few import rime
from _group_keys import BITS, GRID, KEYS
from _group_keys import W as NOISE
from _inputs_kit import Net
from _lasting_full import *
from _lasting_late import LANES, LINK, root, squares
from _lasting_pool import check_call, fields

_steer, _mldsa = rime("_steer"), rime("_mldsa")
q, ZETAS, TWIST, ps = _mldsa.Q, _mldsa.ZETAS, np.exp(1j * np.pi * np.arange(256) / 256), _mldsa.SETS[87]
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
_steer.FILTER.update({87: 1507})
T, N, CHAIN, POINTS, BIG, WIDE, DEV2, OMEGA2 = 17, 25, 14, 128, 0.0769787, 0.000440691, 20500, 6120000 / 99131081
VAR, RHO = np.repeat([11024995648 / 17, 396524324 / 17], [7, 8])[:, None], np.repeat([0.7, 0.45], [1792, 2048])
NAT = prog.LN2 / log(2)
LEVEL, WINDOW = round(2.984 * NAT), round(3.5 * NAT)
prog.FAR = LEVEL + WINDOW // 2 + P // 2
SRC, MASKS = squares(CHAIN, POINTS, True)
inside = lambda v: (v - LEVEL) % P < WINDOW
normal = lambda *parts: np.random.default_rng(list(H(*parts)))
small_lag = lambda pts, x: np.array([a * pow(b, -1, q) % q for a, b in lag(pts, x)], np.int64)


class Group:
    """The signing key: seeds for groups of four, parts, Shamir shares and the public key."""

    def __init__(g, rng):
        g.key, step = KEYS[T, N, 4], (N - T + 1) * 2**GRID
        g.seeds, g.salt, g.root = {x: rng.bytes(32) for size in (1, 4) for x in combinations(range(N), size)}, rng.bytes(64), functools.cache(g.root)
        parts = [(g.copy((i,), (i,)) + np.rint(rng.standard_normal(3840) * step * sqrt(NOISE)).astype(np.int64) + step // 2) // step for i in range(N)]
        g.share, seed = np.zeros((N, 1792), np.int64), rng.bytes(32)
        for i in range(N):
            at = [(i + a) % N for a in range(1, T)]
            values = np.array([parts[i][:1792] % q] + [normal("share", g.salt, i, j, g.root(tuple(sorted((i, j))))).integers(0, q, 1792) for j in at])
            g.share = (g.share + np.array([small_lag([0] + [x + 1 for x in at], j + 1) @ values % q for j in range(N)])) % q
        g.ahat = _mldsa.expand_a(ps, seed)
        g.t1, t0 = _mldsa.power2round(sum(_mldsa.mat_vec(g.ahat, a[:1792], ZETAS) + a[1792:] for a in parts) % q)
        g.pk, g.steer = _mldsa.pk_encode(seed, g.t1), _steer.Key(ps, g.ahat, t0, DEV2, flips=6)

    def root(g, x):
        more = combinations([j for j in range(N) if j not in x], 4 - len(x) if len(x) > 1 else 0)
        return hashlib.shake_256(repr(x).encode() + b"".join(g.seeds[tuple(sorted(x + y))] for y in more)).digest(64)

    def copy(g, z, x): return np.rint(normal("copy", g.salt, z, x, g.root(x)).standard_normal(3840) * RHO * sqrt(g.key.alpha[len(z)]) * 2**GRID).astype(np.int64)

    def rest(g, i, s):
        d, over = lcm(*range(1, g.key.m + 1)), lcm(*g.key.kappa.values())
        total, unit = sum(int(w * 2**BITS * d * over) * g.copy(z, x) for (z, x), w in g.key.rest(i, s, g.key.weights(len(s))).items()), 2 ** (BITS + GRID) * over
        return ((total + unit // 2) // unit) / d

    def mask(g, i, s, label): return sum((1 if j > i else -1) * normal(label, g.root(tuple(sorted((i, j))))).integers(0, q, 1792) for j in s if j != i)


def layout(main, size, blocks, groups):
    coins = range(size * blocks)
    names = [x for k in coins for x in [("s", k, i) for i in range(SRC)] + [("m", k, i) for i in range(MASKS)] + [("u", k)]]
    names += [("mu", b, j) for b in range(len(coins) // 4 if main else blocks) for j in range(LINK)]
    names += [x for g in range(groups) for l in range(LANES) for x in [("r", g, l, i) for i in range(SRC + MASKS)] + [("v", g, l)]]
    return {x: i for i, x in enumerate(names)}


class Signer(Engine):
    def setup(s, group, task):
        """The caller's approval: form, size of a block, blocks and groups. The party forms the layout."""
        s.grp, s.task, (_, s.K, s.B, s.G) = group, task, task
        s.place, s.coins = layout(s.f.main, s.K, s.B, s.G), range(s.K * s.B)
        s.n = -(-len(s.place) // s.f.deg) * s.f.deg
        s.opened = [i for x, i in s.place.items() if x[0] == "s"]
        s.hidden = sorted(set(range(s.n)) - set(s.opened))
        s.state, s.known, s.log, s.scores, s.nonces, s.content, s.sums, s.over = {}, {k: {} for k in s.coins}, ([], []), {}, {}, {}, None, False

    def listed(s):
        pad = lambda x: (s.sh[s.place[x]] + s.zp(1, s.sid, x)[0]) % P
        s.e, s.mu, s.secret = {k: pad(("u", k)) for k in s.coins}, {x[1:]: pad(x) for x in s.place if x[0] == "mu"}, s.fresh()
        s.net.nodes[s.sid, s.i] = dict(s.e), dict(s.mu)
        x = s.x = fft(s.grp.rest(s.i, tuple(s.S)).reshape(15, 256))
        gamma = (abs(x) ** 2 / VAR).sum(0)
        s.kappa = np.sqrt((1 + WIDE) * gamma / (1 - OMEGA2))
        s.need(key_check=60 * (s.kappa**2).mean() + 54.9 * (s.kappa**2).std() < BIG**2)
        s.fill = (1 - np.sqrt(1 - (1 + WIDE) * gamma / s.kappa**2)) / gamma
        return H("secret", s.sid, s.i, s.secret)

    def carried(s, e): return s.secret if e == 0 else None

    def tossed(s, got):
        s.need(secrets=all(s.more[j] == H("secret", s.sid, j, got[j][1]) for j in s.S))
        s.seed = H("seed", s.dg)
        s.lw = {k: obj(small(LINK, s.seed, k % 4 if s.f.main else k)) for k in s.coins}

    @step("b")
    def commit_block(s, b):
        s.need(block_state=b not in s.state)
        s.state[b], out = "committed", {}
        for k in range(b * s.K, b * s.K + s.K):
            g, n0 = s.net.rng.standard_normal(257), s.net.rng.standard_normal((15, 256)) * np.sqrt(VAR)
            pull = (1 + WIDE) * fft(g[:256]) / s.kappa - s.fill * (s.x.conj() * fft(n0) / VAR).sum(0)
            y = np.rint(n0 + ifft(s.x * pull) + 16 * s.net.rng.standard_normal(n0.shape)).astype(np.int64).reshape(-1)
            s.nonces[k], out[k] = (g, y), (_mldsa.mat_vec(s.grp.ahat, y[:1792], ZETAS) + y[1792:]) % q // 4092
        return out

    @step("b", "msg", "ctilde")
    def score(s, b, msg, ctilde):
        s.need(block_state=s.state.get(b) == "committed")
        s.state[b], s.content[b] = "scored", (H(s.sid, s.seed, b, msg), msg, ctilde)
        for k, x in ctilde.items():
            g, kc = s.nonces[k][0], ifft(s.kappa * fft(_mldsa.sample_in_ball(ps, x)))
            theta = 128.5 * log(1 + WIDE) - BIG**2 / (2 * (1 + WIDE)) - (kc * g[:256]).sum() - sqrt(BIG**2 - (kc**2).sum()) * g[256] - WIDE / 2 * (g**2).sum()
            s.net.theta[s.sid, s.i, k] = round(theta * NAT)
            s.scores[k] = (s.e[k] + round(theta * NAT)) % P
        return {k: s.scores[k] for k in ctilde}

    def links(s): return [{("mu", g, j): 1, **{("u", 4 * g + p): s.lw[p][j] for p in range(4)}} for g in range(len(s.coins) // 4) for j in range(LINK)]

    def ahead(s):
        """The forms that open next, with their names. Spare sums leave with the first openings, and links of the main form with the last."""
        def make():
            forms = {(k, j): f for k in s.coins for j, f in prog.coin(k, CHAIN, POINTS, True, s.sqv[k], s.known[k]).items() if j not in s.known[k]}
            if s.sums is None:
                forms.update({("c", g, l): prog.spare(g, l, SRC, MASKS) for g in range(s.G) for l in range(LANES)})
            if s.f.main and (0, MASKS) in forms:
                forms.update({("l", *divmod(i, LINK)): f for i, f in enumerate(s.links())})
            return forms
        s.wait = s.f.once(make, "forms", s.dg)
        if s.wait:
            s.at = 7
            return s.shares(list(s.wait.values()), "prep", s.dg)
        if s.f.main:
            return s.opening(2, 9)
        s.at = "ready"
        return True

    @step("squares", "hidden")
    def first(s, squares, hidden):
        s.squared(squares, hidden)
        s.sqv = {k: [int(x) for x in squares[k * SRC:k * SRC + SRC]] for k in s.coins}
        s.log = [{("sq", x): 1} for x in s.place if x[0] == "s"], list(squares)
        return s.ahead()

    @step("sums")
    def program(s, sums):
        s.turn(7)
        s.need(form=len(sums) == len(s.wait))
        s.sums, s.known, s.log = dict(s.sums or {}), {k: dict(v) for k, v in s.known.items()}, (s.log[0] + list(s.wait.values()), s.log[1] + list(sums))
        for x, t in zip(s.wait, sums):
            (s.known[x[0]] if len(x) == 2 else s.sums).update({x[1] if len(x) == 2 else x: int(t)})
        s.view(sums)
        return s.ahead()

    def all_opened(s): return s.log

    called = frozenset()  # the first mark of a group, which Prove takes with the state of the block

    def takes(s, b, then, **tests):
        """The block gets its next state only if these tests pass, and a refusal spends it."""
        s.state[b] = "done"
        s.need(**tests)
        s.state[b] = then

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        b = k // s.K
        s.need(ready=s.at == "ready" and not s.over, block_state=s.state.get(b) == "scored", group=s.f.main or group in s.groups - s.called, counts=set(scores) == set(s.S))
        s.state[b], s.called = "done", s.called | {group}
        pick = s.f.once(lambda: _steer.steer(s.grp.steer, _mldsa.message_hash(s.grp.pk, b"", s.content[b][1]), (cells * 4092 + len(s.S) * 2046) % q), "steer", cells, s.content[b][1])
        s.takes(b, "proved", own_score=scores[s.i] == s.scores[k], pick=pick[2] == s.content[b][2][k], window=inside(s.known[k][MASKS] + sum(scores.values())))
        s.call = dict(k=k, b=b, group=group, scores=scores, c=pick[3], v1=H(s.content[b][0], s.dg, k, group, scores))
        if s.f.main:
            s.link = [(s.mu[k // 4, j] + sum(s.lw[p][j] * s.e[k // 4 * 4 + p] for p in range(4))) % P for j in range(LINK)]
            s.call["v2"] = s.call["v1"]
            return dict(link=s.link, eps=None)
        s.made = s.f.once(lambda: prog.lanes(k, group, CHAIN, POINTS, True, s.sqv[k], s.known[k], s.call["v1"]), "made", s.call["v1"])
        s.link = [(s.mu[b, j] + s.lw[k][j] * s.e[k]) % P for j in range(LINK)]
        return dict(link=s.link, eps=s.shares([f for x in s.made for f in x["eps"]], "eps", s.call["v1"]))

    @step("links", "eps")
    def weigh_call(s, links, eps):
        c = s.call
        s.need(block_state=s.state[c["b"]] == "proved")
        s.takes(c["b"], "weighed", counts=set(links) == set(s.S) and all(len(x) == LINK for x in links.values()), own_link=links.get(s.i) == s.link, form=len(eps) == LANES * (SRC + MASKS))
        c.update(links=links, v2=H(c["v1"], links, eps))
        found = s.f.once(lambda: prog.claims(c["k"], c["b"], c["group"], CHAIN, POINTS, True, s.made, [[int(x) for x in e] for e in eps.reshape(LANES, -1)],
                                             [s.sums["c", c["group"], l] for l in range(LANES)], [sum(x) % P for x in zip(*links.values())], s.lw[c["k"]]), "claims", c["v2"])
        return s.check(c["group"], [f for f, _ in found], [t for _, t in found], c["v2"])

    def holds(s, j, links):
        """The ideal proof: the score and the share of the link are those of the leaf."""
        (e, mu), c = s.net.nodes[s.sid, j], s.call
        k = c["k"]
        link = [(mu[k // 4, i] + sum(s.lw[p][i] * e[k // 4 * 4 + p] for p in range(4)) if s.f.main else mu[c["b"], i] + s.lw[k][i] * e[k]) % P for i in range(LINK)]
        return link == links[j] and (c["scores"][j] - e[k] - s.net.theta[s.sid, j, k]) % P == 0

    @step("hand", "links")
    def answer(s, hand, links):
        c = s.call
        s.need(block_state=s.state[c["b"]] == ("proved" if s.f.main else "weighed"))
        s.state[c["b"]], s.over = "done", True
        if s.f.main:
            s.need(counts=set(links) == set(s.S) and all(len(x) == LINK for x in links.values()), own_link=links[s.i] == s.link, link_sum=[sum(x) % P for x in zip(*links.values())] == [s.sums["l", c["k"] // 4, j] for j in range(LINK)])
        else:
            s.accept(hand)
            links = c["links"]
        s.over = False
        s.need(proofs=all(s.holds(j, links) for j in s.o))
        share = small_lag([j + 1 for j in s.S], 0)[s.S.index(s.i)] * s.grp.share[s.i] % q
        return (s.nonces[c["k"]][1][:1792] + _mldsa.times(c["c"], share) + s.grp.mask(s.i, s.S, H(c["v2"], links))) % q


class Run:
    """A coordinator. lies maps the name of a message to a function that changes it. Only the parties in judge take the changed reply to its end."""

    def __init__(x, world, S, task):
        x.net, x.disk, x.grp = world
        x.f, x.S, x.lies, x.p, x.false = x.disk.f, S, {}, {i: Signer(x.net, i, x.disk) for i in S}, None
        x.f.memo.clear()
        for p in x.p.values():
            p.setup(x.grp, task)
        x.task, x.o, x.cells, x.picks = task, {}, {}, {}

    def branch(x, lies, judge=None):
        y = copy.copy(x)
        y.lies, y.p, y.o = lies, {i: copy.copy(p) for i, p in x.p.items()}, copy.deepcopy(x.o)
        for p in y.p.values():
            for name in ("state", "marks", "sent", "scores", "sq", "content") + (() if x.f.main else ("groups",)):
                setattr(p, name, copy.copy(getattr(p, name, None)))
            p.only = judge
        y.judge = judge
        return y

    judge = None
    def lie(x, name, v): return x.lies.get(name, lambda v: v)(v)
    def each(x, name, who=None, **m): return (lambda got: None if any(v is None for v in got.values()) else got)({i: getattr(x.p[i], name)(**{k: v(i) if callable(v) else v for k, v in m.items()}) for i in who or x.S})
    def handed(x, got): return lambda h: {j: m[h] for j, m in got.items() if j != h}
    def echo(x, got): return lambda h: {j: (m[0], m[1], m[2].get(h)) for j, m in got.items()}

    def upload(x):
        x.up = x.each("upload", nonces=x.each("start", S=x.S, task=x.task))
        return x.up

    def multiply(x, msg=None):
        up = x.up
        got = x.each("toss1", ct=x.lie("ct", sum(m["ct"] for m in up.values())), cm={j: m["cm"] for j, m in up.items()}, hand=x.handed({j: m["hand"] for j, m in up.items()}), more={j: m["more"] for j, m in up.items()})
        got = got and x.each("project", got=x.echo(got))
        if got and msg:
            x.scored(0, msg)
        got = got and x.each("toss2", z=x.lie("z", sum(got.values())))
        got = got and x.each("early", got=x.echo(got))
        got = got and x.each("multiply", x.judge, hand=x.handed(got))
        if got and not x.judge:
            x.slots, spread, most = decode(x.f, list(got.values()))
            x.net.room.update({k: max(x.net.room.get(k, 0), 2 * v) for k, v in (("Decode", most), ("Decode, one deviation", spread))})
            x.true = sum(p.sh for p in x.p.values()) % P
            x.false = int(sum((x.slots + sum(p.sq for p in x.p.values()) - x.true**2) % P != 0))
        return got

    def program(x):
        lead, back = x.p[x.S[0]], x.lie("hidden", x.slots)
        got = x.each("first", squares=back[lead.opened], hidden=lambda i: back[[y for y in lead.hidden if y % len(x.S) == x.S.index(i)]])
        while got and lead.at == 7:
            got = x.each("program", sums=x.lie("sums", sum(got.values()) % P))
        if got and x.f.main:
            got = x.each("lanes", got=x.echo(got))
            got = got and x.each("toss4", cl=x.lie("cl", sum(got.values()) % x.f.Q))
            got = got and x.each("final", got=x.echo(got))
            got = got and x.each("done", x.judge, hand=x.handed(got))
        return got

    def scored(x, b, msg):
        got, x.msg = x.each("commit_block", b=b), msg
        for k in got[x.S[0]]:
            x.cells[k] = sum(m[k] for m in got.values())
            x.picks[k] = x.f.once(lambda: _steer.steer(x.grp.steer, _mldsa.message_hash(x.grp.pk, b"", msg), (x.cells[k] * 4092 + len(x.S) * 2046) % q), "steer", x.cells[k], msg)
        out = x.each("score", b=b, msg=msg, ctilde={k: x.picks[k][2] for k in got[x.S[0]]})
        x.o.update({k: {j: out[j][k] for j in x.S} for k in got[x.S[0]]})

    def passing(x, b): return [k for k in x.o if k // x.task[1] == b and inside(x.p[x.S[0]].known[k][MASKS] + sum(x.o[k].values()))]

    def coin(x, k):
        """The coin by its formula on the true slots, and by the opened values."""
        lead = x.p[x.S[0]]
        bits = [int(x.true[lead.place["s", k, i]] < P // 2) for i in range(SRC)]
        return prog.value(CHAIN, POINTS, next((i for i in range(CHAIN) if not bits[i]), CHAIN), sum(v << i for i, v in enumerate(bits[CHAIN:]))), (lead.known[k][MASKS] + x.true[lead.place["u", k]]) % P

    def call(x, k, group):
        """The responses, or None."""
        got = x.each("prove", k=k, group=group, scores=x.o[k], cells=x.cells[k])
        if got and not x.f.main:
            links = x.lie("links", {j: m["link"] for j, m in got.items()})
            got = x.each("weigh_call", links=links, eps=x.lie("eps", sum(m["eps"] for m in got.values()) % P))
            return got and x.each("answer", x.judge, hand=x.handed(x.lie("check", got)), links=None)
        return got and x.each("answer", x.judge, hand=None, links=x.lie("links", {j: m["link"] for j, m in got.items()}))

    def sign(x, k, z):
        offset, w1, ctilde, c = x.picks[k]
        return _steer.combine(ps, x.grp.ahat, x.grp.t1, w1, ctilde, c, (offset + sum(z)) % q)


def world(name, seed):
    net = Net(seed)
    net.nodes, net.theta, net.room = {}, {}, {}
    return net, Disk(Form(name), net, T, N), Group(net.rng)


def honest(w, task, tally):
    """One session of a random set. It gives the run, stopped at its first signature."""
    net, x = w[0], Run(w, sorted(w[0].rng.choice(N, T, replace=False).tolist()), task)
    before, msg = len(net.refused), net.rng.bytes(16)
    tally["sessions"] += 1
    ok = x.upload()
    x.uploaded = ok and x.branch({})
    ok = ok and x.multiply(msg)
    x.saved, x.called = ok and x.branch({}), None
    ok = ok and x.program()
    if ok:
        tally["slots"] += len(x.slots)
        tally["false slots"] += x.false
        tally["coins"] += len(x.p[x.S[0]].coins)
        tally["true coins"] += sum(a == b for a, b in map(x.coin, x.p[x.S[0]].coins))
        group = 0
        for b in range(task[2]):
            if b:
                x.scored(b, msg)
            tally["attempts"] += task[1]
            tally["in the window"] += len(x.passing(b))
            if x.passing(b) and (x.f.main or group < task[3]):
                k, x.ready = x.passing(b)[0], x.branch({})
                z, group = x.call(k, group), group + 1
                tally["calls"] += 1
                sig = z and x.sign(k, list(z.values()))
                if sig:
                    tally["signed"] += 1
                    tally["verified"] += _mldsa.stock_verify(ps, w[2].pk, b"", msg, sig)
                    tally["forged"] += _mldsa.stock_verify(ps, w[2].pk, b"", msg + b"x", sig)
                    tally["signed with one response left out"] += bool(x.sign(k, list(z.values())[1:]))
                    x.called = k
                    break
    tally.update("refused at " + r for r in {r for _, _, r in net.refused[before:]})
    return x


def control(w, name, play, rules):
    """The play must give no result, with a refusal at one party at least and by these tests alone. Which parties refuse is not read."""
    before = len(w[0].refused)
    out = play()
    seen = sorted({r for _, _, r in w[0].refused[before:]})
    good = not out and bool(seen) and set(seen) <= set(rules)
    print("ok  " if good else "FAIL", "control, %s: refused at %s" % (name, ", ".join(seen)), flush=True)
    return good


def bump(at, by, mod=None): return lambda v: np.array([(a + by * (i == at)) % mod if mod else a + by * (i == at) for i, a in enumerate(v)], object)


def shifted_sum(x, judge, projected, eighths=4):
    """One entry of the sum of samples moves by this many eighths of X_0. With projected, the sum of projections moves with it, by a value that fits the bits of this sum."""
    by = x.f.r["X0"] * eighths // 8 >> x.f.t

    def move(z):
        step = obj(y.p[y.S[0]].gm[:, 5]) * (by << x.f.t)
        assert max(abs(step)) >> x.f.r["zbits"] + 4 == 0
        return z + step
    y = x.uploaded.branch({"ct": bump(5, by), **({"z": move} if projected else {})}, judge)
    return y.multiply()


def void(x, judge, opening=None, hidden=None, more=(), score=False):
    """One coin gets a false opening or a false hidden slot, and its last opening is moved into the window. Then it is called.
    With score the last opening stays as summed, and a party that does not judge moves its score into the window, which only the proofs refuse."""
    y, k = x.saved.branch(dict(more), judge), 1
    lead = y.p[y.S[0]]

    def sums(v):
        names = list(lead.wait)
        v = bump(names.index((k, opening)), 1, P)(v) if (k, opening) in names else v
        return bump(names.index((k, MASKS)), LEVEL + 9 - sum(y.o[k].values()) - v[names.index((k, MASKS))], P)(v) if (k, MASKS) in names and not score else v
    y.lies.update(sums=sums, **({"hidden": bump(lead.place["m", k, hidden], 1, P)} if hidden is not None else {}))
    y.lies.update({name: functools.partial(f, lead) for name, f in more})
    got = y.program()
    if got and score:
        move_score(y, k, lead.known[k][MASKS])
    return got and y.call(k, 0)


def move_score(y, k, last):
    bad = y.S[-1]
    y.p[bad].scores[k] = y.o[k][bad] = (y.o[k][bad] + LEVEL + 9 - last - sum(y.o[k].values())) % P


def group_twice(y, last):
    """Prove on two blocks names one group, with no Weigh between. y holds a ready pool whose first block is scored, and last is the number of the last opening."""
    y.scored(1, b"control")
    for k in (1, y.task[1] + 1):
        move_score(y, k, y.p[y.S[0]].known[k][last])
        got = y.each("prove", k=k, group=0, scores=y.o[k], cells=y.cells[k])
    return got


def report(w, tally, goal):
    print("honest sessions of random sets of 17 among 25:", ", ".join("%s %d" % x for x in tally.items()))
    print("largest share of each bound that an honest party met:", ", ".join("%s %.3g" % x for x in w[0].room.items()), flush=True)
    return (tally["signed"] == tally["verified"] >= goal and tally["coins"] == tally["true coins"] > 0 and not any(k.startswith("refused") for k in tally)
            and tally["false slots"] == tally["forged"] == tally["signed with one response left out"] == 0)


def bytes_agree(x):
    """The counted bytes of the first party against the model."""
    p, f = x.p[x.S[0]], x.f
    opened = len(p.log[0]) - len(p.opened)
    model = {a: b for a, b, _ in fields(T, p.n, len(p.opened), 0, "final" if f.main else f.name, 10 * p.G)}
    calls = p.sent["check"] // check_call(T, 5, f.name)[0] if not f.main else 0
    model["openings"], seen = 5.5 * (opened + calls * LANES * (SRC + MASKS)), dict(p.sent)
    model.update({} if f.main else {"check": calls * check_call(T, 5, f.name)[0]})
    print("bytes sent, counted; by the model:", ", ".join("%s %d; %d" % (k, seen.get(k, 0), v) for k, v in model.items()))
    return set(seen) == set(model) and all(abs(seen[k] - v) <= 4 * (k == "openings") for k, v in model.items())
