"""Coins for seed_engine_inputs.py (rows B20 to B25 of proofs/seed-engine.md). Seeds of groups and pair keys are ideal, a coin has four bits from five fair bits, and scores lie modulo 16."""
from _seed_inputs_world import *

WINDOW = range(12, 16)


class Desk(Seat):
    def panel(s, name, size): return super().panel(name, size) if s.forms["turn"] else s.prep[:size]

    def place(s, kind, ring_, name, n, senders, msg, done, mod=None, to=None, top=None, join=None, pad=True):
        """Pads of bits lie at positions in one stream for each round and pair."""
        if ring_ is not B:
            return super().place(kind, ring_, name, n, senders, msg, done, mod, to, top, join, pad)
        at, both_ = s.log.setdefault(("at", s.r), {}), s.on("B22 a pad for each place of both ends")

        def padded():
            out = msg()
            for l in set(senders) - {s.j}:
                a, pair = at.get(l if both_ else 0, 0), (min(l, s.j), max(l, s.j))
                out = out ^ values(B, 4096, None, s.keys.pairs[pair], pair, "coin-pad", s.r + 1, s.g)[a:a + n]
            at.update({l: at.get(l, 0) + n for l in (senders if both_ else (0,))})
            return out
        return super().place(kind, ring_, name, n, senders, padded, done, mod, to, top, join, False)

    def family(s, p, active): return [V for V in s.keys.sets if (p not in V if s.on("B23 masks over the sets without their owner") else not set(V) & set(active))]

    def bits_of(s, V, b, p, K_):
        """The bits b_U of one block and one active signer."""
        one = s.on("B23 a position for each attempt")
        x = s.piece(V, B, "bit", (b, p if s.on("B23 a position for each active signer") else 0), 4 * K_ if one else 4)
        return x.reshape(4, K_) if one else np.repeat(x[:, None], K_, 1)

    def mask(s, b, p, active, K_):
        """Points of the mask of p, and its value at p."""
        sets = s.family(p, active)
        points = np.bitwise_xor.reduce([B.sc(weight(0, s.j, 0, (0,) + V), s.bits_of(V, b, p, K_)) for V in sets if s.j not in V] + [np.zeros((4, K_), np.uint8)])
        return points, word(np.bitwise_xor.reduce([s.bits_of(V, b, p, K_) for V in sets])) if s.j == p else None


def circuit(sizes_, active, kept):
    def block(s, b, K_):
        fair = s.draw(B, "src", ("fair", b), 5 * K_).reshape(5, K_)
        masks = [s.mask(b, p, active[b], K_) for p in active[b]]

        def coin():
            two = s.gate("kept", B, ("q", b, 2), [(fair[2], fair[3])], 0 * fair[0])
            yield
            three = s.gate("kept", B, ("q", b, 3), [(two.v, fair[4])], 0 * fair[0])
            yield
            return [fair[0], fair[1], two.v, three.v]
        E_, w = yield from par(coin(), adder(s, ("sum", b), [list(x) for x, _ in masks], 4))
        s.log["E", b], s.log["rho", b], s.log["own", b] = np.array(E_), [x for x, _ in masks], next((x for _, x in masks if x is not None), None)

        def opens(l, prods, lin):
            form = lambda: np.bitwise_xor.reduce([lin] + [B.mul(x, y) for x, y in prods])
            return s.show("open", B, ("d", b, l), K_, form, 2 * s.f + 1 if prods else s.f + 1, row=(prods, lin) if s.on("B24 the rows of d") else None)
        d = []
        if kept:
            d = [opens(l, [], x) for l, x in enumerate((yield from adder(s, ("last", b), [w, E_], 4)))]
            yield
        for l in range(0 if kept else 4):
            d.append(opens(l, [(w[l - 1], E_[l - 1])] * (l > 0), w[l] ^ E_[l] ^ ((1 ^ d[-1].e) * (w[l - 1] ^ E_[l - 1]) if l else 0 * w[0])))
            yield
        s.log["d", b] = word([x.e for x in d])

    def prog(s):
        yield from par(*[block(s, b, K_) for b, K_ in enumerate(sizes_)])
        return {}
    return prog


class Signer(Batch):
    @step("row", "groups")
    def take_groups(s, row, groups):
        """The key, by the lemma on keys of the design."""
        s.base(row["T"] > 2 * row["f"] and row["Ta"] <= row["T"], "row")
        s.test("B20 more than f active signers", row["Ta"] > row["f"])
        s.store["key"][name_of(row)] = Box(row=row, groups=groups)
        return name_of(row)

    @step("kid")
    def bytes_(s, kid):
        s.salt_ = (kid, s.fresh(32))
        return s.salt_[1]

    @step("kid", "S", "sizes", "salts", "active?", "prep?")
    def start(s, kid, S, sizes, salts, active=None, prep=None):
        s.base(s.salt_ == (kid, salts.get(s.j)) and sorted(salts) == sorted(S), "salt")
        k, s.salt_ = s.store["key"][kid], None
        row = k.row
        s.base(len(set(S)) == len(S) == row["T"] and set(S) <= set(range(1, row["N"] + 1)) and sum(sizes) > 0, "set")
        at, T = {j: i + 1 for i, j in enumerate(sorted(S))}, row["T"]
        pid = name_of("pool", kid, S, sizes, salts)
        turns = [tuple(1 + (b + i) % T for i in range(row["Ta"])) for b in range(len(sizes))] if active is None or s.uses("B20 active sets by the rule") else active
        s.test("B20 distinct active signers", all(len(set(x)) == row["Ta"] for x in turns))
        prep = tuple(at.values()) if prep is None or s.uses("B21 all signers prepare") else tuple(at[j] for j in prep)
        group = lambda V: tuple(j for j in sorted(S) if at[j] not in V)
        sets = list(combinations(range(1, T + 1), row["f"]))
        keys = Box(f=row["f"], kid=pid, sets=sets, seeds={at[s.j]: {V: k.groups[group(V)] for V in sets if at[s.j] not in V}}, mem={at[s.j]: {}},
                   pairs={(min(at[s.j], at[l]), max(at[s.j], at[l])): k.groups[min(s.j, l), max(s.j, l)] for l in S if l != s.j})
        e = Desk(s, keys, at[s.j], dict(kid=pid, prep=prep, outs=(), carried=(), fix={}, salts=pid), row)
        e.at = at
        s.cur = Box(e=e, turns=turns, row=row, run=e.batch(circuit(sizes, turns, row["kept"])), ready=False, scored={}, first=True)
        return s.move(None)

    @step("reply")
    def round(s, reply):
        b = s.cur
        if b is None or b.run is None:
            raise Refused("base: order")
        if b.first and not s.uses("B22 Join"):
            reply = np.bitwise_xor.reduce([values(K, 1, None, b.e.keys.pairs[min(a, b.e.j), max(a, b.e.j)], "join", b.e.rid, a, b.e.j)[0, :4] for a in b.e.prep if a != b.e.j])
        b.first = False
        return s.move({RING.get(k, k): v for k, v in reply.items()} if isinstance(reply, dict) else reply)

    def passed(s, b, out):
        b.ready = True
        return out.digest

    def failed(s, b): [b.e.log.pop(("own", i), None) for i in range(len(b.turns))]      # a failed pool drops its masks

    @step("b")
    def score(s, b):
        c = s.cur
        s.test("B25 the own pass first", c.ready)
        s.base(c.e.j in c.turns[b] and b not in c.scored and ("own", b) in c.e.log, "role")
        c.scored[b] = n_ = s.net.rng.integers(0, 16, len(c.e.log["own", b]))
        c.sent = (n_ - c.e.log["own", b]) % 16
        return c.sent

    @step("b", "k", "scores")
    def prove(s, b, k, scores):
        c = s.cur
        s.base(b in c.scored and sorted(scores) == sorted(c.turns[b]) and scores[c.e.j] == c.sent[k] and (c.e.log["d", b][k] + sum(scores.values())) % 16 in WINDOW, "window")
        return True


class Pool(World):
    def __init__(w, net, S, C=(), N=6, f=2, Ta=3, kept=False, coins="hashed", turn=False):
        MEMO.clear()
        w.net, w.S, w.C, w.pr, all_ = net, S, C, dict(N=N, f=f, T=len(S), Ta=Ta, kept=kept, coins=coins, turn=turn, link="opened"), range(1, N + 1)
        w.at = w.p = {j: Signer(net, j, None, j in C) for j in all_}
        groups = {G_: net.rng.bytes(32) for g in range(2, N + 1) for G_ in combinations(all_, g)}
        w.kid = [x.take_groups(row=w.pr, groups={G_: k for G_, k in groups.items() if j in G_}) for j, x in w.p.items()][min(set(all_) - set(C)) - 1]

    def pool(w, sizes_, move=None, absent=(), last=True, **more):
        """Gives for each signer that was asked its digest, or None. Messages of an absent signer are left out of the sums. The coordinator may keep back the last reply."""
        w.who, w.seen = [j for j in w.S if j not in absent], {}
        out = dict.fromkeys(w.who)
        if not w.kid:
            return out
        salts = {j: w.p[j].bytes_(kid=w.kid) for j in w.S}
        sent = {j: w.p[j].start(kid=w.kid, S=w.S, sizes=sizes_, salts=salts, **more) for j in w.who}
        if None in sent.values():
            return out
        reply, stage = {v: np.bitwise_xor.reduce([m[v] for j, m in sent.items() if j != v]) for v in w.who}, "join"
        while True:
            move and move(stage, sent, reply)
            if stage == "verdict" and not last:
                return out
            w.seen[stage], sent = reply, {j: w.p[j].round(reply=reply[j]) for j in w.who}
            if stage == "verdict" or None in sent.values():
                return out | (sent if stage == "verdict" else {})
            b = w.p[w.who[0]].cur
            stage = "verdict" if "own" in b.e.log else b.e.r
            reply = {v: {W.name: W.total(np.concatenate([m[v][W.name] for m in sent.values() if v in m])) for W in b.e.log["own"]} if stage == "verdict" else
                     {x.name: add_up(x, [m[x.name] for m in sent.values() if x.name in m]) for x in b.places} for v in w.who}

    def value(w, get):
        """For judges: a number from the points of its bits at f + 1 honest signers."""
        of = w.honest()[:w.pr["f"] + 1]
        return word(value(B, {w.e(j).j: get(w.e(j).log).ravel() for j in of}, tuple(w.e(j).j for j in of)).reshape(4, -1))

    def coin(w, b): return w.value(lambda x: x["E", b])
    def d(w, b): return w.e(w.C[0] if w.C else w.S[0]).log["d", b]

    def guess(w, b):
        """d less the masks as the cheaters read them from their own seeds. A piece that they lack counts as zero."""
        e, turn_, K_ = w.e(w.C[0]), w.p[w.C[0]].cur.turns[b], len(w.d(b))
        one = lambda V, p: next((w.e(c).bits_of(V, b, p, K_) for c in w.C if w.e(c).j not in V), np.zeros((4, K_), np.uint8))
        return (w.d(b) - sum(word(np.bitwise_xor.reduce([one(V, p) for V in e.family(p, turn_)])) for p in turn_)) % 16

    def called(w, b):
        """The scores of a block, and for each attempt whether all honest active signers prove it."""
        who = [j for j in w.S if w.e(j).j in w.p[j].cur.turns[b]]
        o = {w.e(j).j: w.p[j].score(b=b) for j in who}
        if any(x is None for x in o.values()):
            return None
        true = (w.coin(b) + sum(w.p[j].cur.scored[b] for j in who)) % 16
        return true, np.array([all(w.p[j].prove(b=b, k=k, scores={i: int(x[k]) for i, x in o.items()}) for j in who if j not in w.C) for k in range(len(true))])


def whole(S, C=(), **more):
    def run_(net):
        w = Pool(net, S, C, **more)
        ok = w.passed(w.pool((12, 12, 12)))
        for b in range(3 * ok):
            ok = ok and (w.d(b) == (w.coin(b) + sum(w.value(lambda x: x["rho", b][i]) for i in range(w.pr["Ta"]))) % 16).all()
            true, took = w.called(b)
            ok = ok and (took == np.isin(true, WINDOW)).all()
        return ok
    return run_


def shows(b, mod=16, Ta=3, **more):
    def play(net):
        w = Pool(net, FIVE, (4, 5), Ta=Ta)
        return w.passed(w.pool((24,) * (b + 1), **more)) and ((w.guess(b) - w.coin(b)) % mod == 0).all()
    return play


def differences(net):
    w = Pool(net, FIVE, (4, 5))
    return w.passed(w.pool((24,))) and (lambda d, E_: len(set(E_)) > 1 and ((d - d[0]) % 16 == (E_ - E_[0]) % 16).all())(w.d(0), w.coin(0))


def outside(kept, last=True):
    """The top bit of d is flipped, and the coordinator calls attempts that then lie in the window, after Verdict or in place of its reply."""
    def play(net):
        w = Pool(net, FIVE, (4, 5), kept=kept)
        w.pool((24,), last=last, move=lambda st, sent, reply: [e.update({("d", 0, 3): e["d", 0, 3] ^ 1}) for e in reply.values() if isinstance(e, dict) and ("d", 0, 3) in e])
        got = w.called(0)
        return got is not None and (got[1] & ~np.isin(got[0], WINDOW)).any()
    return play


def unasked(**more):
    """An honest signer gives its bytes and is never asked again. True if another honest signer passes."""
    def play(net):
        w = Pool(net, (1, 2, 3, 4, 5, 6), (4, 5))
        got = w.pool((8,), absent=(6,), **more)
        return any(got[j] for j in w.honest())
    return play


FIVE = (1, 2, 3, 4, 5)
honest = [whole((1, 2, 4, 5, 6), turn=True), whole(FIVE, (4, 5), kept=True), whole((1, 2, 3, 4, 5, 6), Ta=4, coins="opened", turn=True), whole((2, 4, 5), f=1, Ta=2, kept=True, coins="opened")]
table = [("B20 more than f active signers", "B20, f active signers: the coins show", [shows(3, Ta=2)]),
         ("B20 active sets by the rule, B20 distinct active signers", "B20, an active set from the request, with a cheater twice: the coins show", [shows(0, active=[(4, 5, 5)])]),
         ("B22 a pad for each place of both ends", "B22, pads at positions in the own message: honest pools fail", [lambda net: not whole((1, 2, 3, 4, 5, 6), turn=True)(net) and {r for _, _, r in net.refused} == {"engine: Verdict"}]),
         ("B21 all signers prepare", "B21, preparers from the request: a pass, though an honest signer has not started", [unasked(prep=FIVE)]),
         ("B23 a position for each attempt", "B23, one mask for all attempts: differences of coins show", [differences]),
         ("B23 a position for each active signer", "B23, one position for all active signers: the low bit of each coin shows", [shows(1, 2)]),
         ("B23 masks over the sets without their owner", "B23, masks over the sets that miss all active signers: the coins show", [shows(1)]),
         ("B24 the rows of d", "B24, the rows of d: an attempt outside the window is proved", [outside(False), outside(True)]),
         ("B25 the own pass first", "B25, scores before the reply to Verdict: the same", [outside(False, False), outside(True, False)])]
idle = [("B20 active sets by the rule", "B20, active sets by the rule, for distinct signers", [shows(0, active=[x]) for x in ((3, 4, 5), (1, 4, 5), (4, 5, 5))]),
        ("B22 Join", "B22, Join", [unasked()])]
