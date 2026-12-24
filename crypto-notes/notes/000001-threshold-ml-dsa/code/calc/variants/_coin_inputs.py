"""The engine of proofs/pingo-coin.md as parties that take messages (Table A there)."""
from functools import lru_cache, wraps
from itertools import combinations

import numpy as np

from _inputs_kit import Party, Refused, step
from _shared_coin import BLOCKS, INV, MUL, ONE, ROUNDS, TABLES, H, basis, circuit, field, power, sizes, times, weight_at, xor

ROWS = {"5 of 5": dict(N=5, T=5, f=2, active=3, chain=12, far=21), "5 of 7": dict(N=7, T=5, f=2, active=5, chain=12, far=21), "5 of 7, 3": dict(N=7, T=5, f=2, active=3, chain=12, far=21),
        "7 of 10": dict(N=10, T=7, f=3, active=4, chain=14, far=22), "6 of 9": dict(N=9, T=6, f=2, active=6, chain=21, far=24)}  # the last one only in the toy
unpack = lambda b, n: np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little")[:n]
pack = lambda x: np.packbits(x.ravel(), bitorder="little").tobytes()
elements = lambda b: np.frombuffer(b, np.uint8).reshape(-1, 32)
add = lambda *m: xor([np.frombuffer(x, np.uint8) for x in m]).tobytes()


def key(net, row, form="apart"):
    """Stores as key generation leaves them: one seed for each set of g parties, at its holders."""
    row = ROWS[row] | dict(form=form)
    seeds = {u: net.rng.bytes(32) for u in combinations(range(1, row["N"] + 1), row["N"] - row["active"] + 1)}
    kid = net.rng.bytes(64)
    return {i: dict(kid=kid, row=row, holders=list(seeds), seeds={u: x for u, x in seeds.items() if i in u}) for i in range(1, row["N"] + 1)}


def wires(fair, beta, chain, K):
    fair, w = iter(fair), {0: np.zeros(K, np.uint8), ("q", 0): np.ones(K, np.uint8)}
    for t in range(2):
        w |= {("m", t, 0): w["q", 0]} | {("m", t, 1 << b): next(fair) for b in range(4)}
        for B, size in enumerate(BLOCKS):
            w |= {("r", t, B, n): next(fair) for n in range(size)}
            w |= {("p", t, B, 0): w["q", 0], ("p", t, B, 1): w["r", t, B, 0]}
    w |= {("c", n): next(fair) for n in range(chain)}
    return w | {("q", 1): w["c", 0]} | {("b", a, l): x for a, bits in enumerate(beta) for l, x in enumerate(bits)}


@lru_cache(None)
def names(slots, chain, far):
    """The places of one attempt, round by round."""
    w, out = wires(np.zeros((94 + chain, 1), np.uint8), np.zeros((slots, 13, 1), np.uint8), chain, 1), []
    for r in range(1, ROUNDS + 1):
        places = circuit(w, r, [range(slots)], chain, far, [w[0]] * 13)
        w |= {p[0]: w[0] for p in places}
        out.append([p[0] for p in places])
    return out


def closing(f):
    """A message with a missing or another field ends the pool too."""
    @wraps(f)
    def run(s, **msg):
        before, out = len(s.net.refused), f(s, **msg)
        if [x[2] for x in s.net.refused[before:]] == ["fields"] and s.keeps("a refusal ends the pool"):
            s.st = s.asked = None
        return out
    return run


class Signer(Party):
    """One signer. With a rank of its own choice it is a cheater's place, and at rank 0 it computes values from the seeds that it holds."""

    def __init__(s, net, i, store, corrupt=False, rank=None):
        super().__init__(net, i, corrupt)
        s.i, s.store, s.rank, s.st, s.asked, s.disk, s.past, s.stuck, s.passed = i, store, rank, None, None, None, {}, None, None

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def sigma(s, group):
        group = tuple(sorted(set(group)))
        over = [u for u in s.store["holders"] if set(group) <= set(u)]
        return (H("sigma", s.store["kid"], group, [s.store["seeds"][u] for u in over], size=32), group) if all(u in s.store["seeds"] for u in over) else None

    def point(s, draw, without=None):
        return xor([MUL[s.phi[U], draw(*x)] for U, x in s.sets.items() if x and s.j not in U and without not in U] or [0 * draw(b"", ())])

    def read(s, kind, r, size, at):
        """Bytes of the streams that read the name, in the form of the key."""
        label = lambda kind: s.pid if kind == "last" or s.forms("pid in " + kind) else s.store["kid"]
        if s.form == "apart":
            return lambda *x: H(*x, kind, label(kind), r if s.forms("round in masks") else 0, size=size)
        at = at if s.forms("positions") else 0
        return lambda *x: H(*x, "draw", label("draw"), size=at + size)[at:]

    def rows(s, kind, r, count, at):
        """Points of rows of one bit for each attempt."""
        B = -(-s.K // 8)
        get = s.read(kind, r, count * B, at)
        out = s.point(lambda *x: unpack(get(*x), None).reshape(count, 8 * B)[:, :s.K])
        if not s.forms(kind + " per attempt"):
            out = np.repeat(out[:, :1], s.K, axis=1)
        return out if kind == "fair" or s.forms("mask per place") else np.repeat(out[:1], count, axis=0)

    def wide(s, x, rule): return x if s.forms(rule) else x * ONE  # an element read as one byte
    def pad(s, size, *label): return add(bytes(size), *[H(*x, *label, size=size) for x in s.pairs.values()])

    def link(s, r, g, e, count):
        """One call gives the digest and the coins of a round."""
        rule = "weight" if r <= ROUNDS else "coin" if r <= ROUNDS + len(s.plan) else "gamma"
        x = field(count + 2, "chain", r, g if s.forms("digest in chain") else 0, e if s.forms(rule + " reads the reply") else 0)
        forced = r == ROUNDS + 1 and getattr(s.net, "node", False)  # a play may force the first coin to node 0
        return x[:2].tobytes(), s.wide(x[2:], rule + " width") * (not forced) if count else x[2:]

    def weights(s, g, e, rows):
        g, w = s.link(ROUNDS, g, e, rows * s.K)
        w = w.reshape(rows, s.K, 32)
        w = w if s.forms("weight per attempt") else np.repeat(w[:, :1], s.K, axis=1)
        return g, w if s.forms("weight per place") else np.repeat(w[:1], rows, axis=0)

    @step("kid", "S", "blocks", "f?", "active?", "chain?", "form?", "turns?")
    def name_pool(s, kid, S, blocks, **told):
        row, s.st, s.asked, s.past, s.passed = s.store["row"], None, None, {}, None
        if kid != s.store["kid"] or s.rank is None and s.i not in S or sorted(S) != list(S) or min(blocks) < 0 or sum(blocks) > 2**16:
            raise Refused("base request")
        s.need(size_of_S=len(S) == row["T"], distinct=len(set(S)) == len(S), members=all(1 <= j <= row["N"] for j in S), attempts=sum(blocks) >= 1, count_of_blocks=len(blocks) <= 2**16)
        s.asked = dict(kid=kid, S=S, blocks=blocks, told=told, mine=s.stuck or H("fresh", s.fresh(64), size=32))
        return s.asked["mine"]

    @closing
    @step("strings")
    def start(s, strings):
        a, s.asked, s.st = s.asked, None, None
        if not s.keeps("one start"):
            s.asked = a
        if a is None:
            raise Refused("one start")
        row, told, S, blocks = s.store["row"], a["told"], a["S"], a["blocks"]
        row = row | {x: told[x] for x in ("f", "active", "chain") if not s.forms(x + " from the row") and x in told}
        s.T, s.f, s.K, s.j = len(S), row["f"], sum(blocks), S.index(s.i) + 1 if s.rank is None else s.rank
        if len(strings) != s.T or any(len(x) != 32 for x in strings):
            raise Refused("base list")
        s.need(own_bytes=a["mine"] in strings, own_place=lambda: a["mine"] not in strings or strings[s.j - 1] == a["mine"])
        s.chain, s.far = row["chain"], row["far"]
        s.form = row["form"] if s.forms("form") else told.get("form", row["form"])
        cyclic = [tuple((b * (row["active"] < s.T) + n) % s.T + 1 for n in range(row["active"])) for b in range(len(blocks))]
        s.turns = cyclic if s.forms("turns") else told.get("turns", cyclic)
        s.pid = H("pool", a["kid"], S, blocks if s.forms("layout in pid") else 0, strings)
        ranks = range(1, s.T + 1)
        s.sets = {U: s.sigma([S[l - 1] for l in ranks if l not in U]) for U in combinations(ranks, s.f)}
        s.pairs = {l: x for l in ranks if s.j and l != s.j for x in [s.sigma((S[s.j - 1], S[l - 1]))] if x}
        s.phi, s.L = {U: weight_at(s.j, 0, (0,) + U) for U in s.sets}, weight_at(0, s.j, ranks) if s.j else 1
        bit = lambda b, k, i: s.point(lambda *x: unpack(H(*x, "bit", s.pid, b % 2**16, size=-(-(s.T + 1) * 13 * k // 8)), (s.T + 1) * 13 * k).reshape(s.T + 1, 13, k)[i], i)
        beta = [np.concatenate([bit(b, k, A[n]) for b, (k, A) in enumerate(zip(blocks, s.turns)) if k or not b], axis=1) for n in range(len(s.turns[0]))]  # a block number has 2 bytes
        s.first = wires(s.rows("fair", 0, 94 + s.chain, 0), beta, s.chain, s.K)
        s.plan = []
        return s.send(dict(r=1, g=s.pid if s.forms("pid in chain") else bytes(64), w=dict(s.first), shown=[], rows=[], at=(94 + s.chain) * -(-s.K // 8)))

    def cover(s, size, r, g): return s.pad(size, "pad", r, g if s.forms("view in pads") else s.pid) if s.forms("pads") else bytes(size)

    def hide(s, st, message):
        s.st, st["size"] = st, len(message)
        return add(message, s.cover(len(message), st["r"], st["g"]))

    def send(s, st):
        """The message of round r."""
        r = st["r"]
        if r <= ROUNDS:
            try:
                places = circuit(st["w"], r, s.turns, s.chain, s.far, st["shown"])
            except (KeyError, IndexError):
                raise Refused("base value")
            masked = sum(p[3] for p in places)
            mu = iter(s.rows("mask", r, masked, st["at"]) if masked else ())
            st.update(places=places, mu=np.array([next(mu) if p[3] else st["w"][0] for p in places]), at=st["at"] + masked * -(-s.K // 8), bits=len(places) * s.K)
            st["term"] = MUL[s.L, np.array([xor([MUL[x, y] for x, y in p[1]] + [p[2]]) for p in places]) ^ st["mu"]] & 1
            return pack(unpack(s.hide(st, pack(st["term"])), st["bits"]))
        if r > ROUNDS + len(s.plan):
            return s.hide(st, MUL[s.L, st["X"][0]].tobytes())
        b, size = s.plan[r - ROUNDS - 1], int(np.prod(s.plan[r - ROUNDS:]))
        X, Y = (np.concatenate([v, np.zeros((b * size - len(v), 32), np.uint8)]).reshape(b, size, 32) for v in (st["X"], st["Y"]))
        at = lambda v, n: v[n] if n < b else xor([MUL[weight_at(n, i, range(b)), v[i]] for i in range(b)])
        inner = (lambda x, y: xor(MUL[x, y[:, :1]])) if r == ROUNDS + 1 else (lambda x, y: times(x, y, add=True))
        get, each = s.read("mask", r, 32 * (2 * b - 2), st["at"]), np.arange(2 * b - 2) * s.forms("mask per place of a level")
        st.update(X=X, Y=Y, b=b, mu=s.point(lambda *x: s.wide(elements(get(*x))[each], "mask width")), at=st["at"] + 32 * (2 * b - 2))
        return s.hide(st, MUL[s.L, np.array([inner(at(X, n), at(Y, n)) for n in range(1, 2 * b - 1)]) ^ st["mu"]].tobytes())

    @closing
    @step("reply", "round?")
    def take(s, reply, round=None):
        st, s.st = s.st, None
        if st is None:
            raise Refused("base order")
        try:
            if round not in (None, st["r"]):
                s.need(one_reply=False)
                st = s.past[round]
            s.disk = s.past[st["r"]] = st
            return s.answer(dict(st, w=dict(st["w"]), shown=list(st["shown"]), rows=list(st["rows"])), reply)
        except Refused:
            s.st = None if s.keeps("a refusal ends the pool") else st
            raise

    def restart(s): s.st, s.asked, s.past = None if s.keeps("a restart drops the pool") else s.disk, None, {}

    def answer(s, st, reply):
        r, g = st["r"], st["g"]
        s.need(length=len(reply) == st["size"], fill=lambda: r > ROUNDS or not unpack(reply, None)[st["bits"]:].any())
        if "own" in st:
            s.need(verdict=reply == st["own"][:len(reply)])
            s.passed = sum((b.astype(int) << l for l, b in enumerate(st["shown"])), np.zeros(s.K, int)), g
            return True
        if r <= ROUNDS:
            e = unpack(reply, st["bits"])
            for p, m, x in zip(st["places"], st["mu"], e[:len(e) - len(e) % max(s.K, 1)].reshape(-1, s.K) if s.K else e.reshape(len(st["places"]), 0)):
                st["w"][p[0]] = x ^ m
                st["shown"] += [] if p[3] else [x]
                st["rows"] += [(p[1], p[2] ^ m ^ x)] if p[3] or s.forms("open places") else []
            if r < ROUNDS:
                return s.send(dict(st, r=r + 1, g=s.link(r, g, reply, 0)[0]))
            rows = st["rows"]
            g, w = s.weights(g, reply, len(rows))
            s.plan = sizes(sum(len(p) for p, _ in rows) * s.K + 1) if s.K else []
            get = s.read("last", 0, 32, st["at"] + 32 * sum(2 * b - 2 for b in s.plan))
            last = s.point(lambda *x: elements(get(*x))) * s.forms("last mask")
            X = np.concatenate([MUL[x[:, None], o] for (p, _), o in zip(rows, w) for x, _ in p] + [last])
            Y = np.concatenate([y for p, _ in rows for _, y in p] + [[0]]).astype(np.uint8)[:, None] * ONE
            Z = xor([xor(MUL[z[:, None], o]) if s.K else 0 * ONE for (_, z), o in zip(rows, w)])
            return s.send(dict(st, r=r + 1, g=g, weight=w, X=X, Y=Y, Z=Z, coins=[]))
        e = elements((reply + bytes(st["size"]))[:st["size"]])
        after, (coin,) = s.link(r, g, reply, 1)
        if r <= ROUNDS + len(s.plan):
            s.need(node=coin[1:].any() or coin[0] > 14)
            b, shown = st["b"], e ^ st["mu"]
            X, Y = (xor(times(basis(b, coin)[:, None], v)) for v in (st["X"], st["Y"]))
            Z = times(basis(2 * b - 1, coin), np.concatenate([[st["Z"] ^ xor(shown[:b - 1])], shown]), add=True)
            return s.send(dict(st, r=r + 1, g=after, X=X, Y=Y, Z=Z, coins=st["coins"] + [(b, coin)]))
        delta = times(coin, st["X"][0] ^ e[0]) * s.forms("gamma") ^ times(e[0], st["Y"][0]) ^ st["Z"]
        name = after if s.forms("digest in verdict") else g
        part = {v: add(MUL[s.L, times(s.blind(name, v), delta)].tobytes(), s.pad(32, "verdict", name, v * s.forms("target in pads")) if s.forms("verdict pads") else bytes(32))
                for v in range(1, s.T + 1)}
        s.st = dict(st, r=r + 1, g=after, size=32, own=part.get(s.j), delta=delta)
        return {v: m for v, m in part.items() if v != s.j or not s.forms("own message")}

    def blind(s, name, v):
        v *= s.forms("target in blinds")
        get = (lambda *x: H(*x, "blind", name, v, size=32)) if s.form == "apart" else lambda *x: H(*x, "blinds", name, size=32 * v + 32)[-32:]
        return s.point(lambda *x: s.wide(elements(get(*x))[0], "blind width")) if s.forms("blind") else ONE


def thief(net, stores, who, rank=0):
    """A reader of the seeds in the named stores: at rank 0 the part of each value that these seeds give, and else that of a point."""
    any_ = next(iter(stores.values()))
    return Signer(net, "reader", any_ | dict(seeds={u: x for i in who for u, x in stores[i]["seeds"].items()}), True, rank)


def coins(w, chain, far):
    """E and the sum of the masks from values, by the definition."""
    K, slots = len(w[0]), sum(1 for n in w if n and n[0] == "b") // 13
    E = np.zeros(K, int)
    for k in range(K):
        E[k] = 256 * next((n for n in range(chain) if not w["c", n][k]), far)
        for t, (thr, to, *_) in enumerate(TABLES):
            cell = sum(int(w["m", t, 1 << b][k]) << b for b in range(4))
            zero = next((n for n, (B, x) in enumerate((B, x) for B in range(5) for x in range(BLOCKS[B])) if not w["r", t, B, x][k]), None)
            E[k] += 16**t * (cell if zero is not None and thr[cell] >> 42 - zero & 1 else to[cell])
    return E, sum(w["b", a, l].astype(int) << l for a in range(slots) for l in range(13))


class Pool:
    """The coordinator. It holds the cheaters' places, adds messages, and lets a move change its replies. The judge holds all seeds. Only the count of a win reads its hidden values, apart from plays that say what they take from it."""

    def __init__(p, net, stores, S, blocks, corrupt=(1, 2), who=None, told={}, each={}, readers=()):
        p.net, p.stores, p.S, p.blocks, p.ranks = net, stores, S, blocks, range(1, len(S) + 1)
        place = lambda r, i: Signer(net, i, stores[i]) if i in stores and i not in corrupt else thief(net, stores, corrupt, r)
        p.who = who or {r: place(r, i) for r, i in zip(p.ranks, S)}
        p.honest, p.judge, p.readers = [r for r, x in p.who.items() if not x.corrupt], thief(net, stores, stores), list(readers)
        p.ask = lambda r: dict(kid=stores[1]["kid"], S=S, blocks=blocks, **told) | each.get(r, {})
        p.strings = [x.name_pool(**p.ask(r)) for r, x in p.who.items()]
        p.spy, p.sums = next((x for x in p.who.values() if x.corrupt), p.judge), {}

    def start(p, strings=None, other={}):
        strings = strings or p.strings
        if None in p.strings:
            return False
        for x in [p.judge] + p.readers:
            x.name_pool(**p.ask(0))
            x.start(strings=strings)
        p.sent, p.r = {r: x.start(strings=other.get(r, strings)) for r, x in p.who.items()}, 1
        return None not in p.sent.values()

    def total(p, sent=None):
        """The true replies."""
        sent = sent or p.sent
        if isinstance(sent[1], dict):
            return {v: add(*[m[v] for j, m in sent.items() if j != v]) for v in p.ranks}
        size = min(map(len, sent.values()))
        return dict.fromkeys(p.ranks, add(*[m[:size] for m in sent.values()]))

    def go(p, move=lambda p, reply: None, until=99):
        """Rounds up to the end, or up to the messages of round until. Gives the honest signers that passed."""
        while p.r < until and None not in p.sent.values() and True not in p.sent.values():
            reply = p.total()
            p.last, p.sums[p.r] = isinstance(p.sent[1], dict), reply[1]
            move(p, reply)
            for x in [] if p.last else [p.judge] + p.readers:
                x.take(reply=reply[p.honest[0]])
            p.sent, p.r = {r: x.take(reply=reply[r]) for r, x in p.who.items()}, p.r + 1
        return [r for r in p.honest if p.who[r].passed]

    def run(p, move=lambda p, reply: None): return p.go(move) if p.start() else []
    def true(p): return sum(coins(p.judge.first, p.judge.chain, p.judge.far)) % 2**13
    def false(p): return any((p.who[r].passed[0] != p.true()).any() for r in p.honest if p.who[r].passed)
    def rows(p, r, total=None): return unpack(total or p.sums[r], len(p.places(r)) * p.judge.K).reshape(-1, p.judge.K)
    def places(p, r=None): return (lambda x: x[r - 1] if r else sum(x, []))(names(len(p.judge.turns[0]), p.judge.chain, p.judge.far))
