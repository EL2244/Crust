"""Frazil with moved nonces, on parties that take messages and make its tests.

Run:  python3 moved_nonce_points.py   (about four minutes)

Part 1 signs for a stock verifier under signer sets that change, at the cap 3. Part 2 plays moves of the coordinator and one cheater among four or five
holders. Each must fail under all rules, and at least one play of each row must work with the rules of the row dropped. Then come rules without which no play was found.
Part 3 plays further moves under all rules.
"""
from _moved_nonce_points import *

bad, S0, FAKE, GAP = [], (1, 2, 3), hashlib.shake_256(b"chosen").digest(48), PP // 3


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Stock:
    """A world with its coordinator, and items that are made as they are needed."""

    def __init__(s, net, M=4, f=1, T=3, corrupt=(1,), size=None, how=(), **more):
        s.W = W = World(net, M, f, T, set(corrupt), **more)
        s.c, s.size, s.how, s.left, s.n = Desk(W), size, dict(how, **(dict(S=S0) if W.pro["fixed"] else {})), [[], [], [], []], 0

    def fill(s, size):
        got = s.c.batch(size, **s.how)
        return got and [x.extend(y) for x, y in zip(s.left, got)]

    def get(s, kind): return s.left[kind].pop(0) if s.left[kind] or s.fill(s.size or ((1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 1), (0, 0, 1, 1))[kind]) else None
    def fresh(s, n=1): return [(s.get(0), None, b"") for _ in range(n)]
    def kitted(s, pos): return [(a, k or s.get(1 + (stage(h) < s.W.pro["K"])), h) for a, k, h in pos]

    def start(s, pos=None, coin=None, S=S0, **more):
        s.n += 1
        pos, coin = s.kitted(pos or s.fresh()), coin or s.get(3)
        return s.c.start(more.pop("msg", b"m%d" % s.n), coin, pos, S, **more) if coin and all(p[0] and p[1] for p in pos) else None

    def run(s, pos=None, upto=None, lie=None, coin_lie=None, short=True, **more):
        """Lists, sends all bodies and opens positions in order. lie maps the true numbers of position 0 to those that are told. Gives the run, or None."""
        R = s.start(pos, **more)
        if R and s.c.step(R, len(R["pos"]), coin_lie and coin_lie(R)) and s.c.step(R, 0, lie and [lie(R["D"][0])]):
            R["seen"] = [s.c.open(R, i, short) for i in range(len(R["pos"]) if upto is None else upto)]
            return R

    def until(s, want, n=1, make=None, **more):
        for _ in range(80):
            R = s.run(make() if make else s.fresh(n), len(want), **more)
            if not R or R["seen"] == want:
                return R
            s.c.end(R)

    def moved(s, times=1, to=None, S=S0):
        """An attempt after true moves, each shown. Gives the last run, or None."""
        for _ in range(80):
            pos = s.fresh()
            for n in range(times):
                R = s.run(pos, S=S)
                if not R:
                    return None
                if R["seen"] != [2]:
                    break
                s.c.show(R, [0], to=to)
                pos = [(pos[0][0], None, s.c.after(R, 0))]
            else:
                return R

    def sign(s, S, pool, width, tally, n=9):
        """An honest signature. Moved attempts go to the front of the pool. Gives the rounds, the pool that is left and the stage of the release."""
        c, W, rounds = s.c, s.W, 0
        while True:
            pool = s.kitted((pool + s.fresh(max(0, n - len(pool))))[:n]) + pool[n:]
            tally.update(trusted=sum(stage(h) - stage(W.p[j].items[a]["h"]) for a, _, h in pool[:n] for j in S))
            R, at, last = s.start(pool[:n], S=S), 0, 0
            c.step(R, width)
            while last in (0, 2) and at < n:
                assert c.step(R, min(width, n - R["at"]))
                while last in (0, 2) and at in R["bodies"]:
                    last, at = c.open(R, at), at + 1
            for i, o in R["out"].items():
                b = bits(s, R, i)
                assert sum(b) <= 1 and o == (1 if b[0] else 2 if b[1] else 0)
                tally.update(tests=1, nonces=not R["pos"][i][2], moves=o == 2)
            rounds, hit = rounds + R["rounds"], at - 1
            tally.update(bodies=len(R["bodies"]))
            c.end(R)
            behind = [(a, k if i >= R["at"] else None, h) for i, (a, k, h) in enumerate(pool) if i > hit] if last == 1 else pool[n:]
            pool = [(R["pos"][i][0], None, c.after(R, i)) for i, o in R["out"].items() if o == 2] + behind
            used = {R["coin"], *(x for p in R["pos"] for x in p[:2])} - {x for p in pool for x in p[:2]}
            [W.p[j].spend(item=x) for j in set(W.all) - set(S) for x in used if c.keeps("words to spend")]
            assert last != 1 or R["pub"].finish(R["msg"], R["z"][hit], *c.pick(R, hit)[1:4]) is not False      # None is a failed format, and False a refusal of the verifier
            sig = last == 1 and c.finish(R, hit)
            if sig:
                KEYS[0].verifier.verify(sig, R["msg"])
                return rounds, pool, stage(R["pos"][hit][2])


def honest():
    stages, whole = Counter(), Counter()
    for M, f, T, n, fixed in ((4, 1, 3, 90, False), (7, 2, 5, 30, False), (5, 1, 3, 20, True)):
        st, pool, rounds, sets, tally, at = Stock(Net(30 + M), M, f, T, (), (6, 2, 8, 3), fixed=fixed), [], 0, set(), Counter(), Counter()
        for i in range(n):
            if i == n // 2:      # a restart spends the stock
                st.W.p[2].restart()
                assert st.start(pool[:1], S=st.W.all[:T]) is None
                pool, st.left = [], [[], [], [], []]
            S = S0 if fixed else tuple(sorted(st.W.rng.choice(st.W.all, T, replace=False).tolist()))
            r, pool, k = st.sign(S, pool, 3, tally)
            rounds, sets = rounds + r, sets | {S}
            at[k] += 1
        stages, whole = stages + at, whole + tally
        check(f"{T} of {M} with degree {f}: {n} of {n} verify, under {len(sets)} signer sets, in {rounds / n:.2f} rounds; after 0 to 3 moves {[at[k] for k in range(4)]}; per signature "
              + ", ".join(f"{tally[x] / n:.2f} {x}" for x in ("nonces", "tests", "moves", "bodies")) + f"; an entry was taken on trust {tally['trusted']} times, by signer and list", (tally["trusted"] > 0) != fixed)
    check(f"releases after 0 to 3 moves {[stages[k] for k in range(4)]}; on {whole['tests']} tests each outcome met its hidden bits, and never both", all(stages[k] for k in range(4)))


def once(net): return Stock(net, corrupt=()).sign(S0, [], 2, Counter())


# What a play has reached. Only these tests read the truth.
def bits(st, R, i=0): return ([st.W.truth[R["pos"][i][1]]["bits" + m][st.W.C.first(D)] for m, D in zip(("", "'"), R["D"][i])] + [0])[:2]
def near(st, R, i=0): return R["z"].get(i) is not None and abs(R["z"][i] - st.W.C.d1 * st.W.truth[R["pos"][i][0]]["x"][:1280]).max() < 12 * st.W.C.d1
def is_key(s1): return bool((centre(s1 % Q, Q) == KEYS[0].s[:1280]).all())
def twice(R, i, R2, i2): return is_key(divide((R["core"][i][0] - R2["core"][i2][0]) % Q, R["core"][i][1] - R2["core"][i2][1]))
def score(st, R, i=0): return st.W.scores(*R["pos"][i][:2], st.c.pick(R, i))
def gap(st, R, i, R2, i2): return (R["D"][i][0] - R2["D"][i2][0] - score(st, R, i)[0] + score(st, R2, i2)[0]) % PP == 0
def signed(st, R, i=0): return bool(R) and R["out"].get(i) == 1 and bool(st.c.finish(R, i))
def released(st, R, i=0): return bool(R) and R["out"].get(i) == 1 and near(st, R, i)
def some(n, once): return any(once() for _ in range(n))
def under_q(p): return bool(((p >= 0) & (p < Q)).all())


def false_entry(net, named, **more):
    """A history with an entry of the coordinator's choice. A signature comes out of a nonce that it moved."""
    st = Stock(net, **more)
    return some(16, lambda: signed(st, st.run([(st.get(0), None, entry(named, FAKE))])))


def split_sets(net):
    """One false challenge, named to each signer under a set of three that omits it."""
    st = Stock(net)

    def once():
        a, k = st.get(0), st.get(2)
        told = {j: [(a, k, entry([x for x in st.W.all if x != j], FAKE))] for j in S0}
        return signed(st, st.run(told[2], told=told))
    return some(16, once)


def many_entries(net):
    """One false entry, a quarter of a million times over. Ten responses give c s1 by nearest values, and so s1."""
    st, cost, v, got = Stock(net), 0, np.arange(-196, 197), 0
    for _ in range(80):
        m = 262144 - 9001 * got
        R = st.run([(st.get(0), None, entry(S0, FAKE) * m)], short=False)
        if not R:
            return False
        if R["seen"] == [1]:
            cost, got = cost + np.minimum(centre(R["z"][0][:, None] + m * v, Q).astype(float) ** 2, 4e5 ** 2), got + 1
            if got == 10:
                return is_key(divide(v[cost.argmin(1)] % Q, sample_in_ball(FAKE)))


def falls_back(net, how):
    """After a true move the attempt is listed on the empty history, so that it is answered with no shift."""
    st = Stock(net)

    def once():
        R = st.moved()
        a = R["pos"][0][0]
        how == "take" and st.c.tell_w(a)
        for j in (2, 3) if how == "restart" else ():
            p = st.W.p[j]
            p.restart()
            p.rebuild(run=runs[a[0]]) and p.commit(attempt=a) and p.take(attempt=a, w=st.c.held[a]["w"])
            st.left = [[], [], [], []]
        return released(st, st.run([(a, None, b"")]))
    runs, batch = {}, st.c.batch
    st.c.batch = lambda *x, **k: (lambda got: (runs.update({H("last", st.c.run["rid"]): st.c.run}), got)[1])(batch(*x, **k))
    return some(16, once)


def false_move(net, how):
    """An attempt goes on under an entry for which no test gave a move."""
    st = Stock(net, K=1 if how == "plain" else 3)
    c = st.c

    def once():
        i = int(how in ("dead", "behind"))
        R = st.until([1], 2) if i else st.until([0 if how != "entry" else 2], make=(lambda: [(lambda R: (R["pos"][0][0], None, c.after(R, 0)))(st.moved())]) if how == "plain" else None)
        R["keys"][1], h = R["keys"][0], c.after(R, i) if how != "entry" else entry(S0, FAKE)
        if how == "family":      # the cheater adds what its seed of one set gives
            R["keys"][0] = {l: x ^ kval(st.W.p[1].seeds[st.W.family(l)], (st.W.p[1].items[R["pos"][0][1]]["lab"], ("s", l, 2))) for l, x in R["keys"][0].items()}
        shown = c.show(R, [], 0) if how == "behind" else c.show(R, [i], **(dict(entry=h) if how == "entry" else {}))
        return shown and released(st, st.run([(R["pos"][i][0], None, h)]))
    return some(12, once)


def lies(net, how):
    """False numbers. A refused response opens, or a dropped attempt is freed as moved."""
    st = Stock(net)
    x = int(PP * 0.8 * st.W.C.lam / st.W.C.L)
    lie = dict(both=lambda D: ((D[0] - x) % PP, (D[1] + x) % PP), second=lambda D: (D[0], (D[1] - x) % PP), first=lambda D: ((D[0] - x) % PP, D[1]), range=lambda D: ((D[0] - x) % PP + PP, D[1]),
               short=lambda D: ((D[0] - x) % PP,))[how]

    def once():
        R = st.run(lie=lie)
        return R and (bits(st, R) == [0, 0] and R["seen"] == [2] and st.c.show(R, [0]) if how == "second" else not bits(st, R)[0] and near(st, R))
    return some(90 if how == "second" else 30, once)


def masks(net, how):
    """What D + D' or D - D' shows, beside the public parts of the masks or bare."""
    st, hits = Stock(net), 0
    for _ in range(6):
        R = st.start()
        st.c.step(R, 1)
        D, T, x = R["D"][0], score(st, R), st.W.truth[R["pos"][0][1]]
        if how == "bare":      # a guess meets the cell once in 64
            hits += abs(((D[0] - D[1] - T[0] + T[1]) % PP / PP + .5) % 1 - .5) < 1.01 / st.W.C.G
        else:
            hits += sum(s * (y - t - (PP * x["eo" + m] + 2 ** (RING - 1) >> RING)) for s, y, t, m in zip((1, how), D, T, ("", "'"))) % PP == 0
    return hits > 3


def both_bits(net, **more):
    """Positions at which both bits are 1 on true numbers."""
    st = Stock(net, **more)
    return some(12, lambda: (lambda R: R and any(bits(st, R, i) == [1, 1] for i in range(4)))(st.run(st.fresh(4), 0)))


def wrong_kind(net, how):
    """A double kit at the cap, or a plain one under it, gives a release."""
    st = Stock(net, K=1)
    make = lambda: (lambda R: (R["pos"][0][0], st.get(2), st.c.after(R, 0)))(st.moved()) if how == "double" else (st.get(0), st.get(1), b"")
    return some(12, lambda: released(st, st.run([make()], **(dict(stages=[1]) if how == "count" else {}))))


def one_address(net):
    """A plain and a double kit of one batch read the same positions. The accept keys of a release open a refused response at the cap."""
    st = Stock(net, K=1)

    def once():
        R0 = st.moved()
        _, (k1,), (k2,), _ = st.c.batch((0, 1, 1, 0))
        R = st.run([(st.get(0), k2, b"")])
        R2 = R["seen"] == [1] and st.run([(R0["pos"][0][0], k1, st.c.after(R0, 0))])
        if R2 and R2["seen"] == [0]:
            R2["z"][0] = st.c.response(R2, 0, {**R["keys"][0], 1: st.W.p[1].seeds_of(k1)[1]})
            return near(st, R2)
    return some(30, once)


def second_answer(net, how):
    """One nonce is answered twice, which gives s1."""
    st = Stock(net, **dict(sets=dict(M=5), items=dict(M=5, fixed=True)).get(how, {}))
    c, again = st.c, lambda R, i, h=None, **more: (lambda R2: R2 and R2["seen"] == [1] and twice(R, i, R2, 0))(st.run([(R["pos"][i][0], None, h or R["pos"][i][2])], **more))

    def once():
        if how == "twice":      # one attempt at two positions; the first releases, and the showing frees the second
            a = st.get(0)
            R = st.run([(a, None, b""), (a, None, b"")], 1)
            return R and R["seen"] == [1] and c.show(R, [], 0) and again(R, 0)
        if how == "false":      # a drop and then a release; a false accept key is shown for the drop
            R = st.until([0, 1], 2)
            return c.show(R, [], 0) and again(R, 1)
        if how == "repeat":     # a true move is shown, the attempt is released on a second list, and the showing comes again
            R0 = st.moved()
            R = st.run([(R0["pos"][0][0], None, c.after(R0, 0))])
            return R["seen"] == [1] and c.show(R0, [0]) and again(R, 0)
        if how == "behind":     # a body behind a release
            R = st.until([1], 2)
            return c.open(R, 1) == 1 and c.show(R, [], 0) and again(R, 1)
        if how == "replay":     # the request of the batch comes again
            st.left[0] = []
            st.fill((1, 0, 0, 0))
            req, R = c.req, st.run()
            return R["seen"] == [1] and c.batch(None, req=req) and again(R, 0)
        R = st.until([1])
        if not R:
            return False
        if how == "moved":      # the key of a release is shown as a move key
            return c.show(R, [0]) and again(R, 0, c.after(R, 0))
        return again(R, 0, **(dict(S=(1, 4, 5)) if how != "free" else {}))
    return some(12, once)


def kept_list(net):
    """Honest parties. A move and a release are shown. The kit behind them serves a list without party 3, which is told to spend it and loses the moved attempt."""
    st = Stock(net, corrupt=())
    c = st.c
    for _ in range(80):
        R = st.start(st.fresh(3))
        c.step(R, 2), c.step(R, 0)
        seen = [c.open(R, 0), c.open(R, 1)]
        c.end(R)
        if seen == [2, 1]:
            c.end(st.run([(st.get(0), R["pos"][2][1], b"")], S=(1, 2, 4)))
            st.W.p[3].spend(item=R["pos"][2][1])
            return st.start([(R["pos"][0][0], None, c.after(R, 0))]) is None


def kit_twice(net, how):
    """One kit is masked twice, and the difference of two scores shows."""
    st = Stock(net)
    if how == "twice":
        k = st.get(2)
        R = st.start([(st.get(0), k, b""), (st.get(0), k, b"")])
        return R and st.c.step(R, 2) and gap(st, R, 0, R, 1)
    R, i = (st.start(), 0) if how == "open" else (st.until([1], 2), 1) if how == "freed" else (st.moved(), 0)
    st.c.step(R, 1) if how == "open" else how == "freed" and st.c.show(R, [], 0)
    R2 = st.start([(st.get(0), R["pos"][i][1], b"")])
    return R2 and st.c.step(R2, 1) and gap(st, R, i, R2, 0)


def bare(net, how):
    """Two honest parties mask one kit in two lists. Their terms lose their pads, since the set holds no other honest party or both numbers share one pad."""
    st = Stock(net)
    W, k, got = st.W, st.get(2), []
    for j in (2, 3):
        S = dict(short=(1, j), twice=(1, j, j), stranger=(1, j, 9), wire=(1, j, 4), outside=(1, 5 - j, 4))[how]
        R = st.start([(st.get(0), k, b"")], S=S, only=(1, j))
        if not (R and st.c.step(R, 1, [j, 7])):
            return False
        ends, own, T = {l: layer(W.p[1].pair[j] if l == 1 else ZERO, W.kid) for l in set(S) - {j}}, W.p[1].lists[R["coin"]]["num"][0], score(st, R)
        x = [(t - int(pads(j, ends, W.kid, ("mask", R["d"], 0, n * W.forms("wire in a pad")), 1, PP)[0])) * pow(lagrange(j, S, PP), -1, PP) for n, t in enumerate(R["sent"][j]["mask"][0])]
        at0 = lambda u, v: lagrange(1, (1, j), PP) * u + lagrange(j, (1, j), PP) * v
        got.append(at0(own[0] - own[1], x[0] - x[1]) - T[0] + T[1] if how == "wire" else at0(own[0], x[0]) - T[0])
    return (got[0] - got[1]) % PP == 0


def coins(net, how):
    """A response on a coin or a challenge that the coordinator picked."""
    st = Stock(net)
    c, R0 = st.c, how == "again" and st.run(upto=0)

    def once():
        if how == "long":       # the true coin with a third entry, which only the shift reads
            long = lambda R: next(k for n in range(10 ** 4) for k in [R["kappa"] + [n]] if (c.pick(dict(R, kappa=k), 0) or [0, 0, b"\xff"])[2][0] < 8)
            return signed(st, st.run(coin_lie=long))
        if how == "skip":       # an empty reply skips the body of the first position
            R = st.start(st.fresh(2))
            return c.step(R, 1) and c.step(R, 1, []) and c.step(R, 0) and c.open(R, 1) == 1 and signed(st, R, 1)
        if how == "sort":       # a kit is listed as a coin, and then as a kit
            k = st.get(2)
            return st.start(coin=k) and st.start([(st.get(0), k, b"")])
        R = st.run(upto=0, coin_lie=lambda R: [st.n, 7], coin=R0 and R0["coin"])
        if R and R0:
            R["ch"] = {l: H("chain", R["d1"], l, x) for l, x in R0["xi"].items()}
        return R and c.open(R, 0) == 1 and near(st, R)
    return some(12, once)


def told_t(net):
    """After the coin the request brings a t that takes the shift off again, so the challenge was known before the list."""
    st = Stock(net)

    def once():
        R0 = st.moved()
        R = st.start([(R0["pos"][0][0], None, st.c.after(R0, 0))])
        (a, _, h), y = R["pos"][0], R["pub"].shift(R["kappa"], R["d1"], 0)
        ahead, t = R["pub"].pick(R["mu"], st.c.held[a]["w"], 0 * y, b"", R["t"]), divide(R["pub"].A.times(y) % Q, summed(h))
        R["t"] = t
        if ahead and st.c.step(R, 1, t=t) and st.c.step(R, 0) and st.c.open(R, 0) == 1:
            return near(st, R) and st.c.pick(R, 0)[2] == ahead[2]
    return some(12, once)


def second_step(net, how):
    """After a drop or a move, a false number goes out under the keys that have shown: in a second step, or after a step back."""
    st = Stock(net)
    c, i = st.c, int(how == "next")
    for _ in range(24):
        R = st.start(st.fresh(2))
        if not (c.step(R, 1) and c.step(R, 0) and c.open(R, 0) != 1):
            continue
        keys = R["bodies"][0]["more"]
        for u in range(1, 2 if i else 9):
            if not ((i or c.step(R, -1)) and c.step(R, 1) and c.step(R, 0, [((R["D"][i][0] - u * PP // (3 if i else 9)) % PP, R["D"][i][1])])):
                break
            R["bodies"][i]["more"] = keys
            if c.open(R, i) == 1 and not bits(st, R, i)[0] and near(st, R, i):
                return True


def out_of_order(net, move):
    """The second position goes first, and drops or moves. The first one then releases, and its accept key frees that attempt, which is answered on the empty history."""
    st = Stock(net)
    c = st.c
    for _ in range(400):
        R = st.start(st.fresh(2))
        if not (c.step(R, 1, start=1) and c.step(R, 1, start=0)):
            return False
        if bits(st, R, 1) == [0, move] and c.open(R, 1) == 2 * move and c.step(R, 0) and c.open(R, 0) == 1 and c.show(R, [], 0) and released(st, st.run([(R["pos"][1][0], None, b"")])):
            return True


def second_release(net):
    """After a move, the reply to the first Mask comes again with a false number. The keys that have shown open the refused response, and a later release gives s1."""
    st = Stock(net)
    c = st.c
    for _ in range(300):
        R = st.start(st.fresh(2))
        c.step(R, 1), c.step(R, 0)
        b = R["bodies"][0]
        if c.open(R, 0) != 2:
            c.end(R)
            continue
        k2, D = dict(R["keys"][0]), R["D"][0]
        k0 = {j: int.from_bytes(xor(R["opened"][0][j][1], flow(40, "box", b["d"], 0, j, k2[j]))[8:], "little") for j in S0}
        if not c.step(R, 1, [((D[0] - PP * 43 // st.W.C.G) % PP, D[1])]):
            return False
        R["bodies"][0]["more"] = b["more"]
        c.open(R, 0)
        z, R["keys"][0] = c.response(R, 0, {j: R["keys"][0][j] ^ k2[j] ^ k0[j] for j in S0}), k2
        c.show(R, [0])
        R2 = z is not None and st.run([(R["pos"][0][0], None, c.after(R, 0))])
        if R2 and R2["seen"] == [1]:
            return twice(R, 0, R2, 0)


def across(net):
    """A body behind a release goes out in a step of another list, whose chain has shown. The attempt is freed and answered again."""
    st = Stock(net)
    c = st.c
    for _ in range(400):
        X = st.run()
        Y = X["seen"] != [1] and st.start(st.fresh(2))
        if Y and c.step(Y, 1) and c.step(Y, 1) and c.open(Y, 0) == 1:
            if not c.step(X, 0, [Y["D"][1]]):
                return False
            V = dict(Y, ch=dict(X["ch"]), bodies={1: X["bodies"][1]}, opened={}, keys={}, boxes={}, z={}, core={}, out={})
            hit = c.open(V, 1) == 1
            c.show(Y, [], 0)
            R2 = hit and st.run([(Y["pos"][1][0], None, b"")])
            if R2 and R2["seen"] == [1]:
                return twice(V, 1, R2, 0)


def outsider(net):
    """Five holders, of whom four prepare. The cheater is the fifth, and the sets (1, 2, 5) and (3, 4, 5) answer one nonce."""
    st = Stock(net, N=5, corrupt=(5,))
    c, p, batch = st.c, st.W.p[5], st.c.batch

    def joined(*a, **more):
        got = batch(*a, **more)
        p.rebuild(run=c.run)
        [(p.commit(attempt=x), p.take(attempt=x, w=c.held[x]["w"])) for x in got[0]]
        return got
    c.batch = joined
    for _ in range(30):
        R = st.run(S=(1, 2, 5))
        if not R:
            return False
        R2 = R["seen"] == [1] and st.run([(R["pos"][0][0], None, b"")], S=(3, 4, 5))
        if R2 and R2["seen"] == [1]:
            return twice(R, 0, R2, 0)


def stale(net):
    """Honest signatures under changing sets. A preparer keeps items that lists without it have used up."""
    st, pool = Stock(net, corrupt=()), []
    for S in combinations(st.W.all, 3):
        pool = st.sign(S, pool, 2, Counter())[1]
    return any(set(p.items) - set(sum(st.left, [])) - {x for q in pool for x in q[:2]} for p in st.W.p.values())


def approvals(net, how):
    """A signature with no approval, on one for another key, signer set or message, or a second one on one approval."""
    st, n, mu = Stock(net), 0, message_representative(KEYS[0].pk, b"never approved")
    other = st.W.key(KEYS[1])
    for t in range(16):
        [st.W.p[j].approve(*dict(key=(other, b"m"), set=(st.W.kid, b"m", (2, 3, 4)))[how]) for j in (2, 3) if how in ("key", "set")]
        R = st.run(msg=b"m", approve=how == "mu" or how == "once" and t == 0, **(dict(mu=mu) if how == "mu" else {}))
        R and R.update(msg=b"never approved" if how == "mu" else b"m")
        n += signed(st, R)
        if n > (how == "once"):
            return True


def other_key(net):
    """Items of one key in a list under another. The test reads the first key, and the response the second."""
    st = Stock(net)
    other = st.W.key(KEYS[1])
    for _ in range(250):
        R = st.run(kid=other)
        if not R:
            return False
        if released(st, R):
            x, ch = st.W.truth[R["pos"][0][0]]["x"], st.c.pick(R, 0)[3]
            R["D"][0] = ((R["D"][0][0] + int(ch @ (KEYS[1].u(x) - KEYS[0].u(x))) * PP // 2 ** st.W.C.n) % PP, R["D"][0][1])
            if not bits(st, R)[0]:
                return True


def odd_commitment(net):
    """A commitment in another form. The challenge is known before the request."""
    st = Stock(net)
    tell = st.c.tell_w
    st.c.tell_w = lambda a: (st.c.held[a].update(w=st.c.held[a]["w"].reshape(1, 1536)), tell(a))
    return some(40, lambda: (lambda R: released(st, R) and st.c.pick(R, 0)[2] == hashlib.shake_256(R["mu"]).digest(48))(st.run()))


def past_count(net):
    """Two batches of three attempts under a cap of four, with a restart between them."""
    st = Stock(net, cap=4)
    st.c.batch((3, 0, 0, 0))
    [st.W.p[j].restart() for j in (2, 3, 4)]
    return bool(st.c.batch((3, 0, 0, 0)))


def honest_desk(net, how):
    """One cheater beside an honest coordinator."""
    st = Stock(net)
    c, p = st.c, st.W.p[1]
    if how == "digit":      # a false term of Commit; one hint cannot mend the high bits
        commit = p.commit
        p.commit = lambda attempt: (lambda m: dict(m, x2=m["x2"] + 2 ** st.W.C.r // 4 * (np.arange(1536) == 0) * (m["x2"] >= 0)))(commit(attempt=attempt))
        return some(12, lambda: (lambda R: R["seen"] == [1] and c.finish(R, 0) == b"refused")(st.run()))
    if how == "t":          # false low bits of t; no moved attempt opens
        p.report = lambda kid: (KEYS[0].pk, KEYS[0].t ^ 2048)
        runs = [st.run([(R["pos"][0][0], None, c.after(R, 0))]) for R in (st.moved() for _ in range(8))]
        return not any(R and R["seen"] != [0] for R in runs)
    if how != "drop":       # the box of the cheater fails at a true move; the moved attempt is lost (own), or it stays while a further round runs whose release cannot open (stop)
        body = p.body
        p.body = lambda L, i, terms: (lambda x: x[:96] + bytes([x[96] ^ 1]) + x[97:])(body(L, i, terms))
    else:                   # it opens at a drop; the list ends before its release
        third = p.seeds_of
        p.seeds_of = lambda k: (lambda x: x[:2] + (x[0] if st.drop else x[2],))(third(k))
    for _ in range(40):
        st.drop, R = False, st.start(st.fresh(2))
        c.step(R, 2 - (how == "stop"))
        st.drop, want = bits(st, R) == [0, 0], [0, 0] if how == "drop" else [0, 1]
        c.step(R, int(how == "stop"))
        if bits(st, R) == want and (how == "own" or bits(st, R, 1)[0]):
            stop = c.open(R, 0) == 3
            if how == "drop":
                return stop
            if how == "stop" and (stop or not c.step(R, 0) or c.open(R, 1) == 1):
                return False
            c.end(R)
            return (st.start([(R["pos"][0][0], None, c.after(R, 0))]) is None) == (how == "own")


def split(net):
    """After a true move under (1, 2, 3), the absent party 4 is told another hash for the entry than party 2 holds. A seed of 2 or 4 shows."""
    st = Stock(net)

    def once():
        R0 = st.moved()
        (a, k, h), = st.kitted([(R0["pos"][0][0], None, st.c.after(R0, 0))])
        seeds = {j: st.W.p[j].seeds_of(k) for j in (2, 4)}
        R = st.run([(a, k, h)], S=(1, 2, 4), told={4: [(a, k, entry(S0, FAKE))]})
        return R and any(R["keys"][0][j] in seeds[j] for j in seeds)
    return some(4, once)


def stray(net, how):
    """Moves for rules without which nothing showed. The moves form and kinds end in a first response that opens, and the others in a showing that honest parties take."""
    st = Stock(net, K=1 if how == "kinds" else 3)
    c = st.c
    if how == "kinds":      # party 3 is told the numbers of kits the other way round
        got = c.batch((1, 1, 2, 1), tell=lambda j, req: dict(req, counts=(1, 2, 1, 1)) if j == 3 else req)
        R = got and st.run([(got[0][0], got[2][0], b"")], coin=got[3][0], lie=lambda D: ((D[0] - GAP) % PP, D[1]))
        return R and near(st, R)
    if how == "form":       # a history that ends inside an entry, and a set with gaps
        return some(8, lambda: any(released(st, st.run([(st.get(0), None, h)])) for h in (entry((1, 4), FAKE)[:30], entry((1, 0, 2, 0, 4), FAKE))))
    if how == "kept":       # a false entry at the second position of a list that never completes, and then a showing of one accept key of party 2 from another list
        R0, a = st.until([1]), st.get(0)
        R = st.start([(st.get(0), None, b""), (a, None, entry(S0, FAKE))], S=(1, 2, 4), only=(1, 4))
        c.step(R, 2), c.step(R, 0)
        return bool(st.W.p[4].reclaim(coin=R["coin"], keys=[(0, 1, R0["keys"][0][2])]))
    R = st.until([2, 1], 3)
    k = lambda i, n, at=None: {j: (i, n, R["keys"][i if at is None else at][j]) for j in S0}
    keys = dict(body=[k(2, 2, 0)], two=[k(1, 1), k(1, 2)], accepts=[k(0, 1), k(1, 1)], order=[k(0, 1, 1), k(1, 2, 0)])[how]
    if how == "body":
        R = st.start(st.fresh(3))
        c.step(R, 1), c.step(R, 1), c.open(R, 0)
        keys = [{j: (1, 2, R["keys"][0][j]) for j in S0}]
    return all([st.W.p[j].reclaim(coin=R["coin"], keys=[x[j] for x in keys]) for j in (2, 3)])


def further():
    """Moves under all rules, among four beside one cheater."""
    st = Stock(Net(13))
    c, lists = st.c, lambda S, R, h: st.start([(R["pos"][0][0], None, h)], S=S) is not None
    x = tuple(lists((1, 3, 4), R, c.after(R, 0) if true else b"") for true in (False, True) for R in [st.moved(to=(1, 2))])
    check(f"a move is shown to party 2 and not to 3: lists with 3, on the empty and on the true history, are answered {x}", x == (False, False))
    R = st.moved(to=(1, 2))
    check("the same: a list with 2 and the absent party 4 on the true history is answered", lists((1, 2, 4), R, c.after(R, 0)))
    R = st.moved()
    x = tuple(lists(S, R, c.after(R, 0)) for S in ((1, 2, 4), (1, 3, 4), S0))
    check(f"three lists side by side on one moved attempt are answered {x}", x == (True, False, False))
    sets = list(combinations(st.W.all, 3))
    got = [lists(S, R, c.after(R, 0)) for S in sets for R in [st.moved()]]
    check(f"control: on the true history {sum(got)} of 4 lists are answered by all signers", all(got))
    for what, makes in (("the entry twice", [lambda h: h + h]), ("the true hash under another set", [lambda h: entry((1, 2, 4), h[8:])]), ("a false entry before the true one", [lambda h: entry((1, 3, 4), FAKE) + h]),
                        ("a false entry behind it, for each set of three", [lambda h, e=e: h + entry(e, FAKE) for e in sets])):
        got = [lists(S, R, make(c.after(R, 0))) for S in sets for make in makes for R in [st.moved()]]
        check(f"{what}: {sum(got)} of {len(got)} lists are answered by all signers", not any(got))
    R = st.until([2, 2], 2)
    R["keys"][0], R["keys"][1] = R["keys"][1], R["keys"][0]
    check("move keys of two positions, swapped, free nothing and spend the list", not c.show(R, [0, 1], to=(2, 3)) and R["pos"][0][0] not in st.W.p[2].items)
    R = st.moved()
    R2 = st.run([(R["pos"][0][0], None, c.after(R, 0))])
    check("the move key of the first list frees nothing on the second", not any(st.W.p[j].reclaim(coin=R2["coin"], keys=[(0, 2, R["keys"][0][j])]) for j in (2, 3)))
    R = st.until([2])
    seeds = {j: st.W.p[j].seeds_of(R["pos"][0][1]) for j in S0}
    known = [x for j in S0 for x in (R["keys"][0][j], seeds[j][0])] + [seeds[1][1]]
    opens = lambda j, key: (lambda z: under_q(np.frombuffer(xor(z, flow(len(z), "lock", R["bodies"][0]["d"], 0, j, key)), np.int64)))(R["opened"][0][j][2])
    check("after a move no key that has shown, or sum of two, opens a point of the response",
          all(opens(j, seeds[j][1]) for j in S0) and not any(opens(j, x) for j in (2, 3) for x in known + [u ^ v for u, v in combinations(known, 2)]))
    x = []
    for S, true in (((1, 2, 4), False), ((1, 3, 4), False), ((1, 2, 4), True), ((1, 3, 4), True)):
        R2 = st.until([1], make=lambda: (lambda R: st.fresh() + [(R["pos"][0][0], None, c.after(R, 0))])(st.moved()), S=(1, 2, 4))
        (a, _, h), shown = R2["pos"][1], c.show(R2, [], 0)
        x.append(shown and st.W.p[4].items[a]["h"] == b"" and st.start([(a, None, h if true else b"")], S=S) is not None)
    check(f"an absent party that took an entry on trust at a dead position keeps its own history; two lists on the empty history and two on the true one are answered {x}", x == [False, False, True, True])


P = lambda play, *a, **k: [lambda net: play(net, *a, **k)]
TABLE = (
    ("sizes", "profile: 2T - M over f; a signature on a nonce that the coordinator moved, and s1", P(false_entry, (1, 4, 5), M=5) + P(second_answer, "sets")),
    ("rates", "profile: the conditions on the two rates; both bits are 1", P(both_bits, rho=(0.95, 0.95))),
    ("own rates", "thresholds from the profile; the same", P(both_bits, how=dict(rho=(0.95, 0.95)))),
    ("no rebuild", "restart: no item comes back; a moved nonce is answered with no shift", P(falls_back, "restart")),
    ("own salt", "request: the own newest salt; s1 shows", P(second_answer, "replay")),
    ("count", "request: the count; attempts beyond the cap", P(past_count)),
    ("kind in the address", "pass: positions for each kind of kit; a refused response opens", P(one_address)),
    ("second mask", "a double kit: two masks; the difference of the two scores shows", P(masks, -1)),
    ("mask not negated", "the same; the term in Gamma shows", P(masks, 1)),
    ("second o", "a double kit: a draw of o for each half; the difference of the two scores shows within a cell", P(masks, "bare")),
    ("tie", "a double kit: the tie of the high parts; both bits are 1", P(both_bits)),
    ("move seed", "a double kit: a seed of its own for a move; s1 shows", P(second_answer, "moved")),
    ("all sets", "a double kit: the move seed sums over all sets; a dropped attempt goes on as moved", P(false_move, "family")),
    ("take once", "take: once; a moved nonce is answered with no shift", P(falls_back, "take")),
    ("form of w", "take: the form; a response on a challenge known ahead", P(odd_commitment)),
    ("approval", "List: an approval; a signature with none", P(approvals, "none")),
    ("approval kid", "List: it names this key; a signature on an approval for another key", P(approvals, "key")),
    ("approval S", "List: S is that of the approval; a signature on another signer set", P(approvals, "set")),
    ("approval once", "List: it is spent; two signatures on one approval", P(approvals, "once")),
    ("form mu", "List: mu is formed; a signature on another message", P(approvals, "mu")),
    ("size of S", "List: size of S; the difference of two scores shows", P(bare, "short")),
    ("distinct S", "List: S holds each member once; the same", P(bare, "twice")),
    ("members of S", "List: S lies among the preparers; the same with a stranger, and s1 with a holder that does not prepare", P(bare, "stranger") + P(outsider)),
    ("S of the items", "List: S of the items on a fixed set; s1 shows", P(second_answer, "items")),
    ("item kid", "List: items of this key; a response opens that its own test refuses", P(other_key)),
    ("free", "List: a free attempt; s1 shows", P(second_answer, "free")),
    ("free", "List: a free kit; the difference of two scores shows", P(kit_twice, "open")),
    ("free, not spent, close at a second List", "List: a free coin, beside the test that it is not spent and the close at a second List; a response on a picked coin", P(coins, "again")),
    ("distinct", "List: distinct attempts; s1 shows", P(second_answer, "twice")),
    ("distinct", "List: distinct kits; the difference of two scores shows", P(kit_twice, "twice")),
    ("own history", "List: h begins with the own history; a moved nonce is answered with no shift", P(falls_back, "short")),
    ("not named", "List: a further entry does not name the party; a signature on a nonce that the coordinator moved", P(false_entry, S0)),
    ("size of an entry", "List: the size of its set; the same", P(false_entry, (1, 4))),
    ("distinct in an entry", "List: each member once; the same", P(false_entry, (1, 4, 4))),
    ("members of an entry", "List: its members are preparers; the same, with strangers and with a holder that does not prepare", P(false_entry, (1, 30, 31)) + P(false_entry, (1, 4, 5), N=5)),
    ("no trust", "List: no further entry on a fixed set; the same", P(false_entry, (1, 4, 5), M=5, fixed=True)),
    ("history in d1", "List: the history in d1; the same", P(split_sets)),
    ("set in an entry", "List: the set in the digest of an entry; the same", P(split_sets)),
    ("not named, cap", "List: the cap, beside the test on names; s1 shows from ten responses", P(many_entries)),
    ("kind", "List: the kind of kit for the stage; a release on a double kit at the cap, and on a plain one under it", P(wrong_kind, "double") + P(wrong_kind, "plain")),
    ("own stage", "List: the stage from h; a release on a plain kit under the cap", P(wrong_kind, "count")),
    ("own t", "step: t from the store; a response on a challenge known ahead", P(told_t)),
    ("order", "step: the next positions in order; a dropped attempt is freed and answered, and a moved one is answered with no shift", P(out_of_order, 0) + P(out_of_order, 1)),
    ("order, listed", "step: the same, beside the test that their kits are listed; a refused response opens", P(second_step, "back")),
    ("whole replies", "step: whole replies; a signature behind a skipped body, and nothing on one number for a double kit", P(coins, "skip") + P(lies, "short")),
    ("one Release", "step: one Release for a Mask; s1 shows", P(second_release)),
    ("own list", "step: a Release on the list of its Mask; the same", P(across)),
    ("form of the coin", "step: the form of the coin; a signature on a picked challenge", P(coins, "long")),
    ("kit mark", "Mask: the mark on a kit; the difference of two scores shows", P(kit_twice, "freed")),
    ("wire in a pad", "Mask: a pad for each number; a difference of four scores shows", P(bare, "wire")),
    ("two blinds", "Release: a blind for each number; a refused response opens", P(lies, "both")),
    ("second blind", "Release: a blind for the second number; a dropped attempt is freed as moved", P(lies, "second")),
    ("keeper key", "chain: the key of a keeper; a refused response opens", P(lies, "first")),
    ("new key", "chain: a new key in each step; the same", P(second_step, "next")),
    ("coin key", "chain: the key of the coin; a response on a picked coin", P(coins, "key")),
    ("reject key", "chain: the reject key; s1 shows", P(second_answer, "behind")),
    ("showing", "Reclaim: the own keys; s1 shows on a false move key and on a false accept key, and an untested attempt goes on as moved", P(second_answer, "moved") + P(second_answer, "false") + P(false_move, "dead")),
    ("move key", "Reclaim: the reject key is no move key; a dropped attempt goes on as moved", P(false_move, "drop")),
    ("plain move, cap", "Reclaim: no move key at a plain kit, beside the cap; the same", P(false_move, "plain")),
    ("own entry", "Reclaim: the new entry is formed; a response on a nonce that the coordinator moved", P(false_move, "entry")),
    ("no entry behind a release", "Reclaim: histories behind an accept key stay; an untested attempt goes on as moved", P(false_move, "behind")),
    ("a move frees no kit", "Reclaim: a move frees no kit; the difference of two scores shows", P(kit_twice, "moved")),
    ("forget, spend the rest", "Reclaim: the list is forgotten, beside the spending of its items; s1 shows", P(second_answer, "repeat")),
    ("forget", "Reclaim: the list is forgotten; a moved attempt is lost in an honest run", P(kept_list)),
    ("spend the rest", "Reclaim: the other items are spent; a signer keeps items that are used up", P(stale)),
    ("t from f + 1", "coordinator: t from f + 1 holders; no moved attempt opens", P(honest_desk, "t")),
    ("stop at part of the boxes", "coordinator: it stops where part of the boxes open; a further round runs, its release does not open, and the moved attempt stays", P(honest_desk, "stop")),
    ("show at part of the boxes", "coordinator: it shows the move keys that opened there; a moved attempt is lost", P(honest_desk, "own")),
    ("f + 1 boxes", "coordinator: only at f + 1 boxes; a list stops before its release", P(honest_desk, "drop")),
    ("words to spend", "coordinator: words to spend; a preparer keeps items that are used up", P(stale)),
    ("verify", "coordinator: Verify; it hands out a signature that is refused", P(honest_desk, "digit")))
IDLE = (
    ("both kinds in the name", "the numbers of both kinds in the name", P(stray, "kinds")),
    ("member", "the own place in S", P(bare, "outside")),
    ("sorts", "the sorts of items", P(coins, "sort")),
    ("form of h", "the length of a history and the one form of a set", P(stray, "form")),
    ("cap", "the cap alone", P(many_entries) + P(false_move, "plain")),
    ("hash in an entry", "the hash in the digest of an entry", P(split)),
    ("hash in an entry, challenge in d", "the same and the challenge in d", P(split)),
    ("history stays at List", "the own history unchanged at List", P(stray, "kept")),
    ("free, not spent", "the tests that a coin is free and not spent", P(coins, "again")),
    ("free, close at a second List", "the test that a coin is free and the close at a second List", P(coins, "again")),
    ("not spent, close at a second List", "the test that a coin is not spent and the close at a second List", P(coins, "again")),
    ("order", "the order of positions alone, on a step back", P(second_step, "back")),
    ("listed", "the test that kits are listed, alone", P(second_step, "back")),
    ("ranges", "the ranges of replies", P(lies, "range")),
    ("body sent", "a sent body at a showing", P(stray, "body")),
    ("one key", "one key for a position", P(stray, "two")),
    ("one accept", "one accept key", P(stray, "accepts")),
    ("accept last", "the accept key behind the move keys", P(stray, "order")),
    ("plain move", "the refusal of a move key at a plain kit, alone", P(false_move, "plain")))

if __name__ == "__main__":
    print("1. Signing, three bodies a round, rates %.2f and %.2f, cap 3" % RHO)
    honest()
    print("2. Moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, [once])
    print("3. Further moves under all rules")
    further()
    sys.exit(1 if bad else 0)
