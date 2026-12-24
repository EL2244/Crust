"""The engine of _seed_engine.py with the forms of Table A in proofs/seed-engine.md: a link in one list, opened coins for the check, and the tested wires of each form. The order of the two coins of the link (section 3) has switches too."""
from _seed_programs import *

BASE = {("row", "open", "Z"): "B9 the row of a square", "whole weights": "B9 whole weights", "a blind for each wire": "A2 a blind for each wire"}
SKIP = ("salt", "f of the set-up")      # the holder makes these tests before the engine starts


class Switch:
    """The switches of the base. Three of them are rows here, and cheaters skip the tests on lists."""

    def __init__(d, host): d.host = host

    def __contains__(d, x):
        if x in SKIP or d.host.corrupt and x in ("own lists", "2f + 1", "distinct parties"):
            return True
        return x in BASE and not d.host.uses(BASE[x])


class Seat(Party):
    def __init__(s, host, keys, j, req, forms, **more):
        super().__init__(keys, j, req, Switch(host), **more)
        s.host, s.forms, s.on, s.coins, s.early, s.late, s.second = host, forms, host.uses, [], None, (), None

    def test(s, rule, holds):
        if s.host.keeps(rule) and not holds:
            raise Stop(rule)

    def claim(s, rule, name, prods, lin):
        if s.on(rule):
            s.row("own", B, name, prods, lin)

    def tied(s, rule, *tie):
        if s.on(rule):
            s.ties.append(tie)

    def batch(s, prog):
        def whole(s):
            if s.forms["coins"] == "opened" and not s.on("A7 weights after the last reply"):
                s.early = s.open_coin(K, "weights", "weights")
            return (yield from prog(s))
        return super().batch(whole)

    def start_link(s, dealers):
        """The inputs for the numbers N_t go in round 1, or beside the first coin. With no sum there is no link."""
        if not s.forms["sums"]:
            return
        if s.forms["link"] != "opened" or s.on("link o1 after the inputs"):
            return super().start_link(dealers)
        s.late = dealers

    def opened(s, i):
        """The second coin opens after the quotients, or beside the first coin."""
        if i == 1 and not s.on("link o2 after the quotients"):
            s.second = super().opened(2)
        return s.second if i == 2 and s.second else super().opened(i)

    def lam(s, key, name, n): return values(P, NR * n, None, "lam", key, name).reshape(NR, -1)

    def chi(s, g, p, note, listed):
        """The call on part 0. It gives h_0 and the exponents."""
        out = H("link", g, p, 0, None, note if s.on("A5 notes under chi") else 0, listed if s.on("A5 quotients under chi") else 0, size=64 + 40 * NR)
        return out[:64] if s.on("A5 part 0 under the tree") else g, [int.from_bytes(out[64 + 40 * t:104 + 40 * t], "little") % ORDER for t in range(NR)]

    def tree(s, g, p, h):
        state = [h, 1]

        def coin(part):
            out = H("link", g, p, state[1], state[0], part, size=104)
            state[:] = out[:64], state[1] + 1
            return K.values(out[64:], 1)
        return coin

    def roots(s, g, p, D, note, listed):
        h, chi = s.chi(g, p, note, listed)
        sets = [(x, sum(a * c[t].astype(object) for t, a in enumerate(chi))) for x, c in D.lams] + [(x, np.array([-c for c in chi], object)) for x in (D.N, D.k)]
        D.sets, (D.coef, D.root) = sets, leaves(H(s.rid, g, p, note, listed, chi, *[c for _, c in D.lams]), sets, sum(c * (int(e) - Q) for c, e in zip(chi, note)), ORDER)
        return s.tree(g, p, h)

    def link(s):
        if not s.forms["sums"]:
            return
        if s.forms["link"] == "opened":
            super().start_link(s.late)
            return (yield from super().link())
        g, key, total = s.g, s.key if s.on("A3 weights after round r1") else s.rid, P.zero(NR)
        for D in s.dealers.values():
            D.lams = []
        for name, wire, terms in s.ties:
            lam = s.lam(key, name, len(wire))
            total = (total - (lam * wire % Q).sum(1)) % Q
            for number, back in terms:
                s.dealers[number.p].lams.append((number, back(lam) % Q))
        for p, D in s.dealers.items():
            if s.j == p:
                read = lambda x: sum(w * b.astype(np.int64) for w, b in zip(x.w, x.x.reshape(len(x.w), -1)))
                D.sets, D.g = D.lams, g
                D.Z = [sum(int((c[t] * (read(x) & 4095)).sum()) + (int((c[t] * (read(x) >> 12)).sum()) << 12) for x, c in D.lams) for t in range(NR)]
                D.own = s.do("e", np.array([(z - int(n)) % Q for z, n in zip(D.Z, D.nu)]), D)
                D.gap = [z - int(e) - int(n) for z, e, n in zip(D.Z, D.own, read(D.N))]
            D.e = s.note(P, ("link", p, "e"), p, NR, lambda D=D: D.own)
            D.k = s.number(("link", p, "k"), p, NR, lambda D=D: s.do("k", np.array([x // Q + 1 for x in D.gap]), D, s), [Q << i for i in range(43)])
            listed, D.d = s.places[-1].msg, (sum(len(x.w) * x.n for x in [x for x, _ in D.lams] + [D.N, D.k]) - 1).bit_length()
            D.m = s.input(K, ("link", p, "m"), p, D.d * (D.d + 1), lambda mask, D=D, p=p, listed=listed: s.prove(D, s.roots(g, p, D, D.own, listed), mask))
        yield
        for p, D in s.dealers.items():
            total, coins = (total + D.point + D.e.e) % Q, s.roots(g, p, D, D.e.e, D.k.e)
            c, r, at, rows = D.root, [], 0, []
            for k in range(D.d):
                point = []
                for i in range(k + 1):
                    a, b, z = D.m.v[at:at + 1], D.m.v[at + 1:at + 2], coins(D.m.e[at:at + 2])
                    at += 2
                    if i == k:
                        rows.append((a, b, c))
                    c = a ^ kmul(z, a ^ b) if i == k else c ^ kmul(r[i], a ^ b) ^ kmul(z, a ^ kmul(z, b))
                    point.append(z)
                r = point
            s.row("tree", K, ("link", p, "AB"), [tuple(np.concatenate([x[i] for x in rows]) for i in (0, 1))], np.concatenate([x[2] for x in rows]))
            last = weighted(H(s.rid, g, p, D.m.e, D.root, *r), D.coef, r)
            s.row("last", K, ("link", p, "last"), [], c ^ ONE ^ K.total(ksc(np.concatenate([x.v for x, _ in D.sets]), last)))
        s.tie = np.concatenate([total, [0] * (11 - NR)])[None]

    def drawn_coin(s, W, at): return ("src", ("check coin", W.name, at), 1, None if s.on("A6 coins over all sets") else s.prep[-1])

    def open_coin(s, W, name, at):
        o = s.draw(W, *s.drawn_coin(W, at))
        box = s.show("open", W, ("check coin", W.name, name), 1, lambda: o, s.f + 1)
        s.coins.append((W, o, box))
        return box

    def seed(s, reply): return H("weights", s.rid, reply)

    def fold(s, W, rows):
        if s.forms["coins"] == "hashed" or s.req["fix"].get("no fold"):
            return (yield from super().fold(W, rows))
        w, X, Y, Zs, at, log = s.weights(W, sum(len(r[3]) for r in rows)), [], [], W.zero(1), 0, s.log.setdefault(W.name, Box(at={}, coins=[], left=[]))
        for ring, name, prods, lin, mod in rows:
            o = w[at:at + len(lin)] * (16 // mod) & 15 if mod else w[at:at + len(lin)]
            log.at[name], at, times_ = o, at + len(lin), W.mul if ring.whole else W.sc
            X += [times_(x, o) for x, _ in prods]
            Y += [W.up(y) for _, y in prods]
            log.left += [(name, o)] * len(prods)
            Zs = W.sub(Zs, W.total(times_(lin, o)))
        if not X:
            return [Zs]
        count = sum(map(len, X))
        room = s.on("A2 room for the last mask") or int(np.prod(sizes(count))) > count      # without the rule, x_0 falls off if the products fill the blocks
        X, Y = np.concatenate(X + [s.draw(W, "last", W.name, 1)] * room), np.concatenate(Y + [W.zero(1)] * room)
        for i, b in enumerate(plan := sizes(len(X))):
            size = int(np.prod(plan[i + 1:], dtype=int))
            X, Y = (np.concatenate([v, W.zero(b * size - len(v))]).reshape((b, size) + W.tail) for v in (X, Y))

            def node(v, m):
                out = v[m] if m < b else W.zero(size)
                for t in range(b if m >= b else 0):
                    out = W.add(out, W.sc(weight(W.fam, m, t, tuple(range(b))), v[t]))
                return out
            G_ = s.show("kept", W, ("level", W.name, i), 2 * b - 2, lambda: np.concatenate([W.dot(node(X, m), node(Y, m)) for m in range(1, 2 * b - 1)]), 2 * s.f + 1)
            if s.on("A7 zeta after its level"):
                yield
            coin = s.open_coin(W, i, i if s.on("A6 a value for each coin") else 0)
            yield
            z = coin.e
            s.test("A8 no node", not (W.node(z) if s.on("A8 nodes modulo 2") else any(not W.sub(z, W.up(POINT[W.fam].at(m))).any() for m in range(15))))
            log.coins.append((b, z))
            mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
            Zs = mix(np.concatenate([W.sub(Zs, W.total(G_.v[:b - 1])), G_.v])[:, None], 2 * b - 1)
            X, Y = mix(X, b), mix(Y, b)
        x = s.show("open", W, ("open", W.name), 1, lambda: X, s.f + 1)
        yield
        return [W.sub(X, x.e), W.sub(W.mul(x.e, Y), Zs)]

    def check(s):
        used = [W for W in CHECK if any(r[0].fam == W.fam for r in s.rows)]
        if used and s.forms["coins"] == "opened":
            if not s.early:
                s.early = s.open_coin(K, "weights", "weights")
                yield from s.round()
            s.key = s.seed(s.early.e)
        run_ = par(*[s.fold(W, [r for r in s.rows if r[0].fam == W.fam]) for W in used])
        while True:
            try:
                next(run_)
            except StopIteration as end:
                tested = dict(zip(used, end.value))
                break
            yield from s.round()
        while s.riders:
            s.riders.popitem()[1]()
            yield from s.round()
        for W, o, box in s.coins if s.on("A8 the coin less its reply") else ():
            tested.setdefault(W, []).append(W.sub(o, box.e))
        if s.tie is not None and (not s.req["fix"].get("no fold") or s.on("A2 the gap of ties with no fold")):
            tested.setdefault(F, []).append(s.tie)
        if not s.rows and s.tie is None and s.on("A2 the wire 0"):
            tested[K] = [K.zero(1)]
        s.log["tested"], s.log["g"] = tested, s.g
        blind = lambda W, v, i: s.draw(W, "blind", (v, 0 if "a blind for each wire" in s.drop else i), 1)
        part = {v: s.zero_test(tested, s.prep, v, blind, ("verdict", s.g, v)) for v in s.targets}
        s.log["own"] = own = part.pop(s.j)
        reply = yield part if s.j in s.prep else {}
        if set(reply) != set(own) or not all(fits(reply[W], W, 1) for W in own):
            raise Stop("form")
        return all(not W.add(reply[W], m).any() for W, m in own.items())

    def zero_test(s, tested, senders, v, blind, label):
        """The message of this party toward v, for each ring."""
        out = {}
        for W, wires in tested.items():
            m = W.zero(1)
            for i, d in enumerate(wires if s.j in senders else ()):
                m = W.add(m, W.mul(blind(W, v, i), d))
            m = W.sc(weight(W.fam, 0, s.j, senders), m) if s.j in senders else m
            out[W] = W.add(m, s.pads(W, 1, None, senders if v in senders else senders + (v,), *label))
        return out
