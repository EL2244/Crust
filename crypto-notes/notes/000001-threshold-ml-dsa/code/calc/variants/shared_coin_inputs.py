"""The engine for the coins of Pingo, as parties that take messages and make the tests of Table A (proofs/pingo-coin.md).

Run: python3 shared_coin_inputs.py   (five to eight minutes)

Circuit, check and Verdict have their true sizes, and bits are packed. Seeds of groups come from dealt stores, and SHAKE256 stands for all hashes.
A move reads messages and the stores of the cheaters. A play wins if an honest signer passes with a false d, or if hidden bits show.
Four rows are granted more: repeated bytes at one signer, a coin forced to a node, and the value Y in the two rows on gamma alone.
"""
import sys
from itertools import product

from _coin_inputs import *
from _inputs_kit import controls

FIVE, C, TOP, bad = (1, 2, 3, 4, 5), (1, 2), ("s", 12), []
number = lambda a: int.from_bytes(np.ascontiguousarray(a).tobytes(), "little")
inverse = lambda a: power(a, 2**256 - 2)
through = lambda points, at: xor([MUL[weight_at(at, n, points), x] for n, x in points.items()])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def pool(net, K, form="apart", **more): return Pool(net, key(net, "5 of 5", form), FIVE, (K,), **more)


def solve(columns, goal):
    """Bits x with the sum of x_n columns[n] equal to goal over GF(2), or None."""
    pivots = {}
    for n, c in enumerate(columns):
        tag = 1 << n
        while c and c.bit_length() in pivots:
            c, tag = c ^ pivots[c.bit_length()][0], tag ^ pivots[c.bit_length()][1]
        if c:
            pivots[c.bit_length()] = c, tag
    tag = 0
    while goal and goal.bit_length() in pivots:
        goal, tag = goal ^ pivots[goal.bit_length()][0], tag ^ pivots[goal.bit_length()][1]
    return None if goal else [tag >> n & 1 for n in range(len(columns))]


def flip(p, reply, marks, who=None):
    """Flips the bits (place, attempt) that lie in this round."""
    here = p.places(p.r) if p.r <= ROUNDS else []
    mask = np.zeros((len(here), p.judge.K), np.uint8)
    for name, k in marks:
        if name in here:
            mask[here.index(name), k] ^= 1
    for v in (who or reply) if here else ():
        reply[v] = add(reply[v], pack(mask))


def lie(K, move, marks=((TOP, 0),), form="apart", pools=1):
    """The marked bits flip, and then the move. All honest signers must pass with a false d."""
    def play(net):
        for _ in range(pools):
            p = pool(net, K, form)
            if len(p.run(lambda p, reply: (flip(p, reply, marks), move(p, reply)))) == 3 and p.false():
                return True
    return play


def still(p, reply): pass
def put(reply, at, x): reply.update({v: m[:32 * at] + add(m[32 * at:32 * at + 32], x.tobytes()) + m[32 * at + 32:] for v, m in reply.items()})
def flipped(p): return p.spy.st["weight"][-1, 0]


def error(p):
    """The error of the claim after the levels so far, a public value."""
    D = flipped(p)
    for b, coin in p.spy.st["coins"]:
        D = times(D, basis(2 * b - 1, coin)[0])
    return D


def aimed(guess):
    """Flips that sum to zero under weights computed before round 1. With guess, on a guess of the reply of round 25."""
    def move(p, reply):
        if p.r == 1:
            g, every, K = p.spy.pid, p.places(), p.judge.K
            for r in range(1, ROUNDS):
                g = p.spy.link(r, g, b"", 0)[0]
            p.guess = pack(p.net.rng.integers(0, 2, K, dtype=np.uint8))
            w, goal = p.spy.weights(g, p.guess, len(every))[1], every.index(("s", 11))
            pick = solve([number(x) for x in w[:goal].reshape(-1, 32)], number(w[goal, 0]))
            p.marks = [(("s", 11), 0)] + [(every[n // K], n % K) for n, x in enumerate(pick) if x]
        flip(p, reply, p.marks)
        if guess and p.r == ROUNDS:
            reply.update(dict.fromkeys(reply, p.guess))
    return move


def ground(p, reply):
    """A set of top bits whose weights sum to zero, by trying replies."""
    for n in range(1, 2**p.judge.K) if p.r == ROUNDS else ():
        pick = n >> np.arange(p.judge.K) & 1
        e = add(reply[1], pack(pick.astype(np.uint8)))
        if not xor(p.spy.weights(p.spy.st["g"], e, len(p.places()))[1][-1][pick == 1]).any():
            return reply.update(dict.fromkeys(reply, e))


def ahead(p, reply):
    """One false value at a spare node cancels the error at a coin that is computed before the reply."""
    if p.r == ROUNDS + 1:
        b = p.spy.st["b"]
        w = basis(2 * b - 1, p.spy.link(p.r, p.spy.st["g"], reply[1], 1)[1][0])
        put(reply, b - 1, times(times(flipped(p), w[0]), inverse(w[b])))


def byte_coin(p, reply):
    """False values at two spare nodes cancel the error at the element 200, and the move tries replies until the coin is this element."""
    b = p.spy.st.get("b")
    w = lambda m: weight_at(200, m, range(2 * b - 1))
    for _ in range(4000) if p.r == ROUNDS + 1 else ():
        free, trial = elements(p.net.rng.bytes(32))[0], dict(reply)
        put(trial, b, free)
        put(trial, b - 1, MUL[INV[w(b)], MUL[w(0), flipped(p)] ^ MUL[w(b + 1), free]])
        if (p.spy.link(p.r, p.spy.st["g"], trial[1], 1)[1][0] == MUL[200, ONE]).all():
            return reply.update(trial)


def given(p, reply):
    """A false x that cancels the error. The move is handed Y, which it would have to guess."""
    if p.r == ROUNDS + 1 + len(p.spy.plan):
        put(reply, 0, times(error(p), inverse(p.judge.st["Y"][0])))


def byte_gamma(p, reply):
    """For each byte c the false x that cancels the error if gamma is c. The move takes one whose coin is c, and it is handed Y."""
    if p.r == ROUNDS + 1 + len(p.spy.plan):
        X, shift = elements(reply[1])[0], times(error(p)[None], inverse(p.judge.st["Y"][0] ^ MUL[np.arange(256)[:, None], ONE]))
        put(reply, 0, next((x for c, x in enumerate(shift) if p.spy.link(p.r, p.spy.st["g"], (X ^ x).tobytes(), 1)[1][0][0] == c), shift[0]))


def split_open(search):
    """The top bit flips and the reply to Open is split, so that the hidden part of each blind cancels. The sum toward cheater 1 gives the hidden part of Y,
    and each honest signer gets its own message. With search, the move tries all pairs of one-byte coins at each pair of signers, and it takes a new pool if none fits."""
    def play(net):
        stores, found = key(net, "5 of 5"), False
        while not found:
            won, found = once(net, stores)
        return won

    def once(net, stores):
        H3, m = (3, 4, 5), {}
        part = {j: thief(net, stores, C, j) for j in H3}
        p = Pool(net, stores, FIVE, (4,), readers=part.values())

        def shifts(X, D, Y, at, coin, L, phi):
            a, lp, g0 = {j: MUL[L[j], MUL[phi[j], phi[j]]] for j in H3}, {j: MUL[L[j], phi[j]] for j in H3}, coin(X)
            for u, w in ((3, 4), (3, 5), (4, 5)):
                ratio = MUL[a[u], INV[a[w]]]
                if not search:
                    du = times(D, inverse(MUL[lp[u], g0 ^ Y[u]] ^ MUL[ratio, MUL[lp[w], g0 ^ Y[w]]]))
                    return {u: du, w: MUL[ratio, du]}
                base, (gu, gw) = MUL[lp[u], Y[u]] ^ MUL[ratio, MUL[lp[w], Y[w]]], np.divmod(np.arange(2**16), 256)
                inv = inverse(base ^ MUL[np.arange(256)[:, None], ONE])
                top = D ^ MUL[MUL[lp[u], gu ^ g0[0]][:, None], at[u] ^ X] ^ MUL[MUL[lp[w], gw ^ g0[0]][:, None], at[w] ^ X]
                du = times(top, inv[MUL[lp[u], gu] ^ MUL[ratio, MUL[lp[w], gw]]])
                for n in range(2**16):
                    if coin(X ^ du[n])[0] == gu[n] and coin(X ^ MUL[ratio, du[n]])[0] == gw[n]:
                        return {u: du[n], w: MUL[ratio, du[n]]}
            return {}

        def move(p, reply):
            flip(p, reply, [(TOP, 0)])
            L, phi = {j: part[j].L for j in H3}, {j: part[j].phi[C] for j in H3}
            if p.r == ROUNDS + 1 + len(p.spy.plan) and not p.last:
                X, D, g = elements(reply[1])[0], error(p), p.spy.st["g"]
                Y, at = {j: part[j].st["Y"][0] for j in H3}, {j: through({0: X} | {c: p.who[c].st["X"][0] for c in C}, j) for j in H3}
                coin = lambda x: p.spy.link(p.r, g, x.tobytes(), 1)[1][0]
                delta = dict.fromkeys(H3, 0 * ONE) | shifts(X, D, Y, at, coin, L, phi)
                name = {j: p.spy.link(p.r, g, (X ^ delta[j]).tobytes(), 1)[0] if p.spy.forms("digest in verdict") else g for j in H3}  # the label that each signer reads
                m.update(X=X, D=D, name=name, Y=Y, at=at, delta=delta, g0=coin(X), gam={j: coin(X ^ delta[j]) for j in H3})
                reply.update({j: (X ^ delta[j]).tobytes() for j in H3})
            if p.last:
                was = {j: through({0: m["D"]} | {c: p.who[c].st["delta"] for c in C}, j) for j in H3}
                known = {j: was[j] ^ times(m["gam"][j] ^ m["g0"], m["at"][j] ^ m["X"]) ^ times(m["delta"][j], m["gam"][j] ^ m["Y"][j]) for j in H3}
                lam = lambda j, v: MUL[L[j], part[j].blind(m["name"][j], v)]
                A, B = (lambda v: xor([times(lam(j, v), known[j]) for j in H3])), lambda v: xor([times(lam(j, v), MUL[phi[j], m["delta"][j]]) for j in H3])
                pads = lambda v: xor([elements(part[j].pad(32, "verdict", m["name"][j], v))[0] for j in H3])
                Y = times(xor([elements(p.sent[j][1])[0] for j in H3]) ^ pads(1) ^ A(1), inverse(B(1)))
                reply.update({v: (A(v) ^ times(Y, B(v)) ^ pads(v) ^ xor([elements(p.sent[j][v])[0] for j in H3 if j != v])).tobytes() for v in H3})
        won = len(p.run(move)) == 3 and p.false() and (not search or len({p.who[v].passed[1] for v in H3}) == 3)
        return won, any(x.any() for x in m["delta"].values())
    return play


def last(change): return lambda p, reply: p.last and reply.update({v: change(p, v, dict(reply)) for v in p.honest})
def to(p, j, v): return elements(p.sent[j].get(v) or p.who[j].st["own"])[0]
def deltas(p): return {0: error(p)} | {c: p.who[c].st["delta"] for c in C}
def scale(p, j): return MUL[p.who[j].L, through(deltas(p), j)]


def one_pad(p, v, reply):
    """Two messages of one signer differ by a known multiple of the sum of two blinds."""
    both = {j: times(to(p, j, v) ^ to(p, j, 1), inverse(scale(p, j))) for j in (1, 2, (v - 2) % 3 + 3)}
    return (to(p, v, 1) ^ times(scale(p, v), through(both, v))).tobytes()


def no_pad(p, v, reply):
    """A message toward v shows a third point of its blind."""
    blind = {j: times(to(p, j, v), inverse(scale(p, j))) for j in (1, 2, (v - 2) % 3 + 3)}
    return times(scale(p, v), through(blind, v)).tobytes()


def tries(net):
    """After a false bit, 256 replies to Verdict: the true sum plus each multiple of the error by a byte."""
    p = pool(net, 4)
    p.start()
    p.go(lambda p, reply: flip(p, reply, [(TOP, 0)]), until=ROUNDS + 2 + len(sizes(4 * 252 + 1)))
    true, D = p.total(), error(p)
    for v, x in product(p.honest, range(256)):
        p.who[v].passed or p.who[v].take(reply=add(true[v], MUL[x, D].tobytes()))
    return all(p.who[v].passed for v in p.honest) and p.false()


def series(net):
    """Pools of one attempt with a false top bit and true replies to Verdict, until one honest signer passes."""
    for _ in range(100):
        p = pool(net, 1)
        if p.run(lambda p, reply: flip(p, reply, [(TOP, 0)])) and p.false():
            return True


def fair(p): return {n: x for n, x in p.judge.first.items() if n and n[0] in "mrc" and n[1:] not in ((0, 0), (1, 0))}
def shown(p, a, b, r): return {n for n, x in fair(p).items() for row in p.rows(r, add(a, b)) if (row == x).all()}


def twice(how):
    """In each round a false reply comes first and then the true one. The two sums differ by factors of products."""
    def play(net):
        p, seen = pool(net, 40), set()
        p.start()
        while p.r < 12 and None not in p.sent.values():
            true, false = p.total(), p.total()
            flip(p, false, [(n, k) for n in p.places(p.r) if n[0] in "mpq" for k in range(40)])
            first = {j: x.take(reply=false[j], round=p.r) for j, x in p.who.items()}
            for x in p.who.values() if how == "restart" else ():
                x.restart()
            p.judge.take(reply=true[1])
            p.sent = {j: x.take(reply=true[j], round=p.r) for j, x in p.who.items()}
            p.r += 1
            seen |= shown(p, p.total(first)[1], p.total()[1], p.r) if None not in [*first.values(), *p.sent.values()] else set()
        assert len(seen) in (0, 80)
        return len(p.go()) == 3 and not p.false() and seen
    return play


def again(how):
    """A pool passes, and one more run with a false first reply shows fair bits of it."""
    def play(net):
        p = pool(net, 40, "merged" if how == "name, merged" else "apart")
        false = lambda p, reply: flip(p, reply, [(n, k) for n in p.places(1) if n[0] in "pq" for k in range(40)])
        if how == "start":
            p.start(), p.go(false, until=2)
            other, good = p.total()[1], p.run()
        else:
            good, q = p.run(), Pool(net, p.stores, FIVE, (40,))
            if not q.start(p.strings if how == "list" else None):
                return False
            q.go(false, until=2)
            other = q.total()[1]
        seen = shown(p, p.sums[2], other, 2) if len(good) == 3 and not p.false() else set()
        assert len(seen) in (0, 11)
        return seen
    return play


def reads(K, found, form="apart"):
    """An honest run that passes, and a reading of its replies."""
    def play(net):
        p = pool(net, K, form)
        return len(p.run()) == 3 and not p.false() and found(p)
    return play


def digit(p, source): return np.array([source[("E", b)] for b in range(8)])
def replies(p, r): return dict(zip(p.places(r), p.rows(r)))
def low(p): return coins(p.judge.first, 12, 21)[0] >> np.arange(8)[:, None] & 1
def by_attempt(p): return (lambda e, E: (e ^ e[:, :1] == E ^ E[:, :1]).all())(digit(p, replies(p, 12)), low(p))
def by_place(p): return (lambda e, E: (e ^ e[:1] == E ^ E[:1]).all())(digit(p, replies(p, 12)), low(p))
def by_round(p): return all((replies(p, r)["p", 0, B, r + 1] ^ replies(p, r + 1)["p", 0, B, r + 2] == p.judge.st["w"]["p", 0, B, r + 1] ^ p.judge.st["w"]["p", 0, B, r + 2]).all() for r in (3, 4, 5) for B in range(5))
def by_position(p): return (replies(p, 1)["m", 0, 3] == p.judge.first["m", 0, 1] & 1 ^ p.judge.st["w"]["m", 0, 3]).all()
def equal(p): return len(set(coins(p.judge.first, 12, 21)[0])) == 1


def by_level(p):
    """Block 1 of the first level sums weights over the products 64 to 127, and 31 bytes of its value fix the sum for each place."""
    rows = p.judge.st["rows"]
    of = [(n, x[0] & y[0]) for n, (terms, _) in enumerate(rows) for x, y in terms][64:128]
    at = sorted({n for n, _ in of})
    found = solve([number(p.judge.st["weight"][n, 0, 1:]) for n in at], number(elements(p.sums[ROUNDS + 1])[0, 1:]))
    return found == [xor([x for m, x in of if m == n]) for n in at]


def by_places(p):
    """The sum of the first two values of the first level has no mask, and it sums weights over the products 64 to 191."""
    of = [(n, x[0] & y[0]) for n, (terms, _) in enumerate(p.judge.st["rows"]) for x, y in terms][64:192]
    at, e = sorted({n for n, _ in of}), elements(p.sums[ROUNDS + 1])
    return len(at) == 68 and solve([number(p.judge.st["weight"][n, 0]) for n in at], number(e[0] ^ e[1])) == [xor([x for m, x in of if m == n]) for n in at]


def factors(st):
    """The public factor of each entry of the vectors after the levels."""
    out = ONE[None]
    for b, coin in st["coins"]:
        out = times(out[:, None], basis(b, coin)[None]).reshape(-1, 32)
    return out


def weighted(st): return times(factors(st)[:252], np.array([st["weight"][n, 0] for n, (terms, _) in enumerate(st["rows"]) for _ in terms]))


def lefts(p, count=252):
    """The reply to Open sums weights over the first left factors. Products with one wire on the left share an unknown, which leaves 226 for all 252."""
    wire, sums = [id(x) for terms, _ in p.spy.disk["rows"] for x, _ in terms][:count], {}
    for w, x in zip(wire, weighted(p.spy.disk)):
        sums[w] = sums.get(w, 0) ^ number(x)
    assert count < 252 or len(sums) == 226
    found = solve(list(sums.values()), number(elements(p.sums[ROUNDS + 4])))
    return found and [dict(zip(sums, found))[w] for w in wire]


def by_last(p, count=252): return lefts(p, count) == [x[0] for terms, _ in p.judge.st["rows"] for x, _ in terms][:count]


def at_node(net):
    net.node = True
    return reads(1, lambda p: by_last(p, 64))(net)


def two(kind):
    """Two honest pools under one key."""
    def play(net):
        p = pool(net, 40)
        q = Pool(net, p.stores, FIVE, (40,), who={r: x.corrupt and thief(net, p.stores, C, r) or Signer(net, r, p.stores[r]) for r, x in p.who.items()})
        if not len(p.run()) == len(q.run()) == 3 or p.false() or q.false():
            return False
        if kind == "mask":
            return (digit(p, replies(p, 12)) ^ digit(q, replies(q, 12)) == low(p) ^ low(q)).all()
        return (coins(p.judge.first, 12, 21)[0] == coins(q.judge.first, 12, 21)[0]).all()
    return play


def bare(K, pools):
    """The first factor of the first product, from messages of round 1. Pads among honest signers are taken as one unknown string for all pools."""
    def play(net):
        stores, fits, truth = key(net, "5 of 5"), [], []
        for _ in range(pools):
            part = {j: thief(net, stores, C, j) for j in (0, 3, 4, 5)}
            p = Pool(net, stores, FIVE, (K,), readers=part.values())
            p.start()
            seen = {j: unpack(add(p.sent[j], part[j].cover(len(p.sent[j]), 1, part[j].st["g"])), K) for j in (3, 4, 5)}
            guess = lambda j, wire, x: wire ^ MUL[x, part[j].phi[C]]
            term = lambda j, x, y, m: MUL[part[j].L, MUL[guess(j, part[j].first["m", 0, 1], x), guess(j, part[j].first["m", 0, 2], y)] ^ guess(j, part[j].st["mu"][0], m)] & 1
            fits.append([[[np.all([seen[j] ^ pad == term(j, x, y, m) for j, pad in zip((3, 4, 5), (a, b, a ^ b))], axis=0) for y, m in product((0, 1), repeat=2)] for x in (0, 1)]
                         for a, b in (product((0, 1), repeat=2) if pools > 1 else [(0, 0)])])
            truth.append(p.judge.first["m", 0, 1] ^ part[0].first["m", 0, 1])
        fits = np.array(fits).sum(axis=3)
        best = np.log(fits.sum(axis=2) + 1e-9).sum(axis=0).argmax(axis=0)
        votes = np.take_along_axis(fits, best[None, None, None], axis=1)[:, 0]
        return np.mean((votes[:, 1] > votes[:, 0]) == np.array(truth)) > 0.65
    return play


def stuck(net):
    """The bytes of step 1 repeat at one honest signer, and it gets the old list with a changed reply. The play takes the signer whose weight on the hidden piece has the low bit 1."""
    stores, gap = key(net, "5 of 5"), []
    part = {j: thief(net, stores, C, j) for j in (0, 3, 4, 5)}
    p = Pool(net, stores, FIVE, (200,), readers=part.values())
    p.start()
    j, true = next(j for j in (3, 4, 5) if MUL[part[j].L, part[j].phi[C]] & 1), p.total()
    false, x = dict(true), Signer(net, j, stores[j])
    flip(p, false, [(("p", 0, 0, 2), k) for k in range(200)])
    x.stuck = p.strings[j - 1]
    for e in (true[j], false[j]):
        x.name_pool(**p.ask(j)), x.start(strings=p.strings)
        m = x.take(reply=e)
        gap.append(add(m, part[j].cover(len(m), 2, p.spy.link(1, p.spy.pid, e, 0)[0])))
    seen = dict(zip(p.places(2), p.rows(2, add(*gap))))["p", 0, 0, 3] ^ MUL[part[j].L, part[j].first["r", 0, 0, 2]] & 1
    return (seen == p.judge.first["r", 0, 0, 2] ^ part[0].first["r", 0, 0, 2]).all() and len(p.go()) == 3


def opened(row, S, corrupt, **told):
    """A request under which the adversary holds all set seeds. It reads all coins of a pool that passes."""
    def play(net):
        stores = key(net, row)
        spy = thief(net, stores, corrupt)
        p = Pool(net, stores, S, (16,), corrupt, told=told, readers=[spy])
        return p.run() and not p.false() and (coins(spy.first, 12, 21)[0] == coins(p.judge.first, 12, 21)[0]).all()
    return play


def few(net):
    """Among f honest signers no set of f misses a signer, so all points are zero."""
    p = Pool(net, key(net, "5 of 5"), (3, 4), (8,), ())
    return len(p.run(lambda p, reply: flip(p, reply, [(TOP, 0)]))) == 2 and all(list(x.passed[0]) == [4096] + [0] * 7 for x in p.who.values())


def unmasked(net):
    """The cheaters are the whole active set, so d less their masks is E."""
    stores = key(net, "5 of 5")
    spy = thief(net, stores, C)
    p = Pool(net, stores, FIVE, (16,), told=dict(active=2), readers=[spy])
    return len(p.run()) == 3 and not p.false() and ((p.who[3].passed[0] - coins(spy.first, 12, 21)[1]) % 2**13 == coins(p.judge.first, 12, 21)[0]).all()


def twin(net):
    """Signer 3 holds two pools, and the list has the bytes of the second at a cheater's place. Both pass on one name."""
    p, log = pool(net, 8), []
    x = Signer(net, 3, p.stores[3])
    strings = [x.name_pool(**p.ask(3))] + p.strings[1:]
    p.start(strings)
    if len(p.go(lambda p, reply: log.append(reply[3]))) < 3 or x.start(strings=strings) is None:
        return False
    [x.take(reply=e) for e in log]
    return x.passed and x.pid == p.who[3].pid


def short_chain(net):
    p = pool(net, 40, told=dict(chain=1))
    return len(p.run()) == 3 and (coins(p.judge.first, p.judge.chain, p.judge.far)[0] >> 8 == 21).sum() >= 10


def named(net):
    """The request lists an honest signer twice as active, so its mask cancels in the low bit."""
    stores = key(net, "5 of 5")
    spy = thief(net, stores, C)
    p = Pool(net, stores, FIVE, (40,), told=dict(turns=[(3, 3, 1)]), readers=[spy])
    return len(p.run()) == 3 and (p.who[3].passed[0] & 1 ^ spy.first["b", 2, 0] == coins(p.judge.first, 12, 21)[0] & 1).all()


def split(row, each):
    """One honest signer is told more blocks, which are empty. Gives True if all pass."""
    return lambda net: len(Pool(net, key(net, row), FIVE, (2, 2), each=each).run()) == 3


def wrapped(net):
    """Blocks 0 and 2^16 have one number in two bytes, with empty blocks between. The difference of their coins shows, with no cheater."""
    p = Pool(net, key(net, "5 of 7"), FIVE, (8,) + (0,) * (2**16 - 1) + (8,), ())
    gap = lambda x: (x[:8] - x[8:]) % 2**13
    return len(p.run()) == 5 and not p.false() and (gap(p.who[3].passed[0]) == gap(coins(p.judge.first, 12, 21)[0])).all()


def cut(r, change): return lambda p, reply: p.r == r and reply.update({v: change(m) for v, m in reply.items()})


def mended(net):
    """A malformed reply, then the true one with a false top bit."""
    p = pool(net, 4)
    p.start(), p.go(until=ROUNDS)
    [x.take(reply=b"") for r, x in p.who.items() if r in p.honest]
    return p.go(lambda p, reply: flip(p, reply, [(TOP, 0)]))


def odd_field(net):
    """A message with another field ends the pool."""
    p = pool(net, 4)
    p.start(), p.go(until=5)
    [p.who[v].take(reply=p.total()[v], other=1) for v in p.honest]
    return not p.go() and {x[2] for x in net.refused} == {"fields", "base order"}


def honest(row, form, S, blocks, corrupt=C):
    def run(net):
        p = Pool(net, key(net, row, form), S, blocks, corrupt)
        return p.run() == p.honest and not p.false() and len({p.who[r].passed[1] for r in p.honest}) == 1 and not net.refused
    return run


def borne(move, corrupt=C, other=False):
    """A move on a free field. Gives True if the run reaches Verdict and nobody passes."""
    def run(net):
        p = pool(net, 4, corrupt=corrupt)
        p.start(other={5: [bytes(32)] + p.strings[1:]} if other else {})
        return not p.go(move) and p.last and {x[2] for x in net.refused} == {"verdict"}
    return run


one = lambda at: lambda m: add(m, bytes(at) + b"\1" + bytes(len(m) - at - 1))
START = (("size of S", "T signers; among f all points are zero, and a false d passes", [few]),
         ("size of S", "T signers; among T + 1 at 5 of 7 with five active the coordinator alone reads all coins", [opened("5 of 7", (1, 2, 3, 4, 5, 6), ())]),
         ("distinct", "distinct signers; with cheaters at two places each they read all coins", [opened("5 of 5", (1, 1, 2, 2, 3), C)]),
         ("members", "parties of the key; beside a number above N they read all coins", [opened("5 of 5", (1, 2, 3, 4, 9), C)]),
         ("f from the row", "f from the row; at f = 1 they read all coins", [opened("5 of 7, 3", FIVE, C, f=1)]),
         ("active from the row", "T' from the row; at T' = 2 each E shows", [unmasked]),
         ("chain from the row", "the chain from the row; with one bit the top part of E is K* in ten attempts or more of 40", [short_chain]),
         ("layout in pid", "the layout in the name; all pass with unequal layouts", [split("5 of 5", {3: dict(blocks=(2, 2, 0))}), split("5 of 5", {5: dict(blocks=(2, 2, 0))}), split("5 of 7", {4: dict(blocks=(2, 2, 0, 0, 0))})]),
         ("count of blocks", "at most 2^16 blocks; two blocks share all masks, and the difference of their coins shows", [wrapped]),
         ("turns", "active sets are formed; an honest signer named twice shows the low bit of each E", [named]),
         ("own bytes", "the own bytes in the list; an old list shows 11 fair bits per attempt of a pool that passed", [again("list")]),
         ("one start", "one start; a second delivery of the list shows the same", [again("start")]),
         ("own place", "the own place; two pools of one signer pass on one name", [twin]),
         ("pid in fair, pid in mask", "fair bits and masks read the name; another pool shows 11 fair bits per attempt", [again("name")]),
         ("pid in draw", "the one stream reads the name; the same", [again("name, merged")]),
         ("pid in fair", "fair bits read the name; two pools have equal coins", [two("fair")]),
         ("pid in mask", "masks read the name; the low bytes of E of two pools show summed", [two("mask")]),
         ("pid in chain", "the chain starts at the name; over 8 pools a factor is guessed in more than 65% of cases", [bare(100, 8)]),
         ("fair per attempt", "fair bits for each attempt; all coins of a pool are equal", [reads(16, equal)]))
ROUND = (("mask per attempt", "a mask for each attempt; the low byte of each E shows up to one common string", [reads(40, by_attempt), reads(40, by_attempt, "merged")]),
         ("mask per place", "a mask for each place; sums of the eight low bits of E show", [reads(40, by_place)]),
         ("round in masks", "the round in the label of masks; steps of the first-zero chains show", [reads(40, by_round)]),
         ("positions", "disjoint positions in one stream; a product shows under its own factor", [reads(40, by_position, "merged")]),
         ("pads", "pads on the messages of rounds; a factor is guessed in more than 65% of cases", [bare(400, 1)]),
         ("view in pads", "the digest in the pads; with repeated bytes at signer 4 a hidden bit shows in each attempt", [stuck]),
         ("one reply", "one reply for each round; 80 of 106 fair bits show in a pool that passes", [twice("reply")]),
         ("a restart drops the pool", "a restart drops the pool; the same", [twice("restart")]),
         ("length", "the length of a reply; an empty reply in round 25 or to Verdict passes a false d", [lie(16, cut(ROUNDS, lambda m: b""), ()), lie(4, last(lambda p, v, reply: b""))]))
CHECK = (("open places", "open places stand in the batch", [lie(4, still)]),
         ("weight reads the reply", "the weights read the replies", [lie(4, aimed(False), ())]),
         ("digest in chain", "each call reads the digest before; on a guess of the last reply, in 20 pools of two attempts", [lie(2, aimed(True), (), pools=20)]),
         ("weight per attempt", "a weight for each attempt; top bits flip in 2, 4 and 16 attempts", [lie(16, still, [(TOP, k) for k in range(n)]) for n in (2, 4, 16)]),
         ("weight per place", "a weight for each place; two bits of one d flip", [lie(4, still, [(TOP, 0), (("s", 11), 0)])]),
         ("weight width", "weights of 32 bytes; with one byte a search over replies", [lie(12, ground, ())]),
         ("coin reads the reply", "a coin reads the reply of its level", [lie(4, ahead)]),
         ("gamma reads the reply", "the call at Open reads x; the reply is split", [split_open(False)] * 3),
         ("node", "the stop at a node; with a coin forced to node 0, 64 left factors show", [at_node] * 2),
         ("mask per place of a level", "a mask for each place of a level; the products of 68 places show", [reads(1, by_places)]),
         ("coin width", "coins of 32 bytes; with one byte a search over replies", [lie(1, byte_coin)]),
         ("mask width", "masks of 32 bytes at a level; with one byte the products of a block show", [reads(1, by_level)]),
         ("last mask", "the last mask; all 252 left factors show", [reads(1, by_last)]),
         ("gamma", "the term with gamma; a false x passes, given Y", [lie(4, given)]),
         ("gamma width", "gamma of 32 bytes; with one byte a search over 256 values of x, given Y, in 4 pools", [lie(4, byte_gamma, pools=4)]),
         ("blind", "the blind", [lie(4, last(lambda p, v, reply: add(reply[v], error(p).tobytes())))]),
         ("blind width", "a blind of 32 bytes; one signer passes a false d within 100 pools", [series]),
         ("blind width, a refusal ends the pool", "a blind of 32 bytes, with one test", [tries]),
         ("target in blinds", "one blind for each target", [lie(4, last(lambda p, v, reply: add(reply[v], reply[1], p.spy.st["own"])), form=x) for x in ("apart", "merged")]),
         ("target in pads", "the target in the pads", [lie(4, last(one_pad))]),
         ("target in blinds, target in pads", "the target in either", [lie(4, last(lambda p, v, reply: p.sent[v][1]))]),
         ("verdict pads", "pads on the messages of Verdict", [lie(4, last(no_pad))]),
         ("own message", "the own message of Verdict is kept", [lie(4, last(lambda p, v, reply: p.sent[v].get(v, reply[v])))]),
         ("verdict", "the test of Verdict", [lie(4, still)]),
         ("digest in verdict, gamma width", "the last digest in the labels of Verdict, with gamma of one byte; unequal digests", [split_open(True)] * 2))
IDLE = (("attempts", "an attempt or more", [lambda net: (lambda p: p.run() and p.false())(pool(net, 0))]),
        ("form", "the form of the streams from the key", [lambda net: (lambda p: p.run() and p.false())(pool(net, 4, each={3: dict(form="merged")}))]),
        ("fill", "the test of fill bits", [lie(4, cut(ROUNDS, lambda m: add(m, b"\x80")))]),
        ("a refusal ends the pool", "the end of the pool at a refusal alone", [tries, mended]),
        ("digest in verdict", "the last digest in the labels of Verdict alone, with no search", [split_open(False)]))
HONEST = (honest("5 of 5", "apart", FIVE, (16,)), honest("5 of 5", "merged", FIVE, (3, 0, 1, 4, 2, 2, 1)), honest("5 of 7", "apart", (1, 3, 4, 6, 7), (5, 2), (1,)),
          honest("7 of 10", "merged", (1, 2, 4, 5, 7, 8, 10), (2, 3, 1), (1, 4, 10)), honest("6 of 9", "apart", (1, 2, 3, 5, 8, 9), (4, 4)), honest("5 of 5", "apart", FIVE, (1,), ()),
          borne(cut(5, one(0))), borne(cut(27, one(40))), borne(cut(ROUNDS + 5, one(0))), borne(lambda p, reply: flip(p, reply, [(TOP, 0)], [4])),
          borne(lambda p, reply: flip(p, reply, [(TOP, 0)]), (1,)), borne(still, other=True), odd_field)

if __name__ == "__main__":
    controls(check, START + ROUND + CHECK, IDLE, HONEST)
    sys.exit(1 if bad else 0)
