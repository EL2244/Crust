"""Frazil under falls: six moves of section 4 of proofs/frazil-adaptive.md, on the parties of _moulin_tables_points.py.

Run:  python3 frazil_falls_moves.py   (about two minutes)

Four holders (five in some controls), three sign, and nobody is corrupt at the start. One holder falls during a move. It then refuses nothing, and shows its state. Of what it has erased, the moves read its noise
and the keys of its covers. Seeds, points, pads, chains, locks, tables, rows and bundles are real, batches are ideal, and floats stand for exact Gaussians. In three rounds a term of w keeps 12 bits,
where the specification has 11 and its cut alone hides most of the narrow grid. Each move runs under all rules, and with rules dropped.
"""
from types import SimpleNamespace

from _moulin_tables_points import *

bad, KEY = [], Key(np.random.default_rng(77))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Kept(Party):
    """A holder whose fall also shows the noise and the keys of covers that it drew at Commit. Four more rules can be dropped: that each member of a panel adds noise, that no holder knows the coin,
    and that Close spends the items of a list and ends it."""

    def commit(s, name):
        W, it, rng, noise = s.W, s.items[name], s.rng, (np.zeros(1280), np.zeros(1536))
        if s.corrupt or it["state"] != "new":
            return super().commit(name)
        calls = [(part, start, W.panel(name, start, size)) for part, size in enumerate((W.C.T1, W.C.T2)) for start in range(W.M) if s.j in W.panel(name, start, size)]

        def normal(mean, deviation, n):
            (part, start, among), x = calls.pop(0), rng.normal(mean, deviation, n)
            if "noise from each" in W.drop:      # the first member of the panel draws it all
                x *= sqrt(len(among)) * (s.j == among[0])
            noise[part][start::W.M] = x
            return x
        s.corrupt, s.rng = True, SimpleNamespace(normal=normal, integers=rng.integers, bytes=rng.bytes)
        out = super().commit(name)
        s.corrupt, s.rng, s.past[name] = False, rng, dict(mine=it.pop("mine", None), noise=noise)
        del it["x1"], it["x2"]
        return out

    def close(s, coin, keep=()):
        L = s.lists[coin]
        items = {x: s.items[x] for p in L["pos"] for x in p if x}
        super().close(coin, keep)
        s.items.update({x: dict(it, state="free") for x, it in items.items() if "Close spends" in s.W.drop})
        s.lists.update({coin: L} if "Close ends" in s.W.drop else {})

    def step(s, coin, reply, count):
        if coin in s.lists and any("w" not in s.items[a] for a, _ in s.lists[coin]["pos"]):      # a spent attempt is erased
            return None
        return super().step(coin, reply, count)

    def ksrc(s, label, owner=None): return super().ksrc(label, 1 if label[0] == "kappa" and "hidden coin" in s.W.drop else owner)


def world(form, drop, seed, M=4):
    W = World(form, M, 1, 3, (), seed, drop, KEY)
    if form == 3:
        W.C = Consts(3, 1, 2, 3, M, 12)      # the panels of 3 of 4 in the specification; a term of w keeps one bit more than there, so that the cut hides less
    for p in W.p.values():
        p.__class__, p.past = Kept, {}
    return W, Coordinator(W)


def falls(W, j):
    assert sum(p.corrupt for p in W.p.values()) < W.f
    W.p[j].corrupt = True
    return W.p[j]


def approve(W, msg, who): [W.p[j].approved.add(msg) for j in who]
def coin_of(W, R): return R["kappa"] == [W.ksrc(("kappa", R["coin"], i)) for i in (0, 1)]      # the judge


def joined(c, R, j, msg):
    """Holder j sends List late. Gives the run with its term added, or None if it refuses."""
    late = c.start(R["S"], msg, R["pos"], R["coin"], only=(j,))
    return late and dict(late, kappa=[x ^ y for x, y in zip(R["kappa"], late["kappa"])], who=tuple(sorted(R["who"] + (j,))))


def answer(c, R):
    """Sends all steps of a list of one position and opens it."""
    return c.step(R, 1) and (c.W.form == 2 or c.step(R, 0)) and c.open(R, 0)


def signed(c, R): return bool(c.W.K.finish(R["msg"], R["z"][0], *c.pick(R, 0)[1:4]))
def found(c, R, R2): return int((centre(divide((R["z"][0] - c.pick(R, 0)[0] - R2["z"][0] + c.pick(R2, 0)[0]) % Q, c.pick(R, 0)[3] - c.pick(R2, 0)[3]), Q) == KEY.s[:1280]).sum())


def committed(drop, seed, count):
    W, c = world(3, drop, seed)
    approve(W, b"m0", W.all)
    c.held = {a: c.add(a, {j: p.commit(a) for j, p in W.p.items()}) for a in [W.new("attempt") for _ in range(count)]}
    return W, c


def listed(c, a, kit, coin):
    [p.take(a, c.held[a]["w"]) for p in c.W.p.values()]
    return c.start((1, 2, 3), b"m0", [(a, kit)], coin)


def named(drop, seed, count=24):
    """Holder 1 falls after Commit on all attempts. The adversary takes the pieces of the coin that it holds for the coin, and moves one value of w* by a unit until this guess gives a hash with five chosen bits.
    Gives the lists whose true challenge has these bits, and the signatures on them."""
    W, c = committed(drop, seed, count)
    me, mu, hits, sigs = falls(W, 1), message_representative(KEY.pk, b"m0"), 0, 0
    for a, h in c.held.items():
        coin, kit, true = W.new("coin"), W.new("kit"), h["w"]
        for k in range(1536):
            h["w"] = true ^ (np.arange(1536) == k)
            aim = c.pick(dict(mu=mu, pos=[(a, kit)], kappa=[me.own(("kappa", coin, i)) for i in (0, 1)], d1=H("list", (1, 2, 3), mu, coin, [(H(a, h["w"].tolist()), kit)])), 0)
            if aim and aim[2][0] < 8:
                break
        R = listed(c, a, kit, coin)
        hit = c.pick(R, 0)[2][0] < 8
        hits, sigs = hits + hit, sigs + bool(answer(c, R) and signed(c, R) and hit)
    return hits, sigs


def noise(drop, seed, count=20):
    """Holder 1 signs, and falls after the releases. At the places whose panel holds it, the adversary takes its noise off z and off w* - (Az - ct), and reads the rest modulo the step of each table.
    Gives the releases, the length of the mean phase on both grids, and the coefficients of s1 from a fit on the wide part."""
    W, c = committed(drop, seed, count)
    runs = [R for a in c.held for R in [listed(c, a, W.new("kit"), W.new("coin"))] if answer(c, R)]
    me, rows, sums, narrow = falls(W, 1), [[] for _ in range(5)], [[] for _ in range(5)], []
    for R in runs:
        a, (public, _, _, ch, _) = R["pos"][0][0], c.pick(R, 0)
        mine = lambda size, n: np.array([1 in W.panel(a, i % W.M, size) for i in range(n)])
        z = R["z"][0] - public
        rest = z - me.past[a]["noise"][0]
        rest -= W.C.d1 * np.rint(rest / W.C.d1)
        for t in range(5):
            rows[t].append(rotations(ch)[mine(W.C.T1, 256)]), sums[t].append(rest[256 * t:256 * t + 256][mine(W.C.T1, 256)])
        low = centre((Q * c.held[a]["w"] + 2 ** 13 >> 14) - KEY.A.times(z % Q) + times_q(ch, KEY.t1 << 13), Q)      # the narrow draws plus c s2 - c t0 and errors of rounding
        narrow.append((low + times(ch, centre(KEY.t - (KEY.t1 << 13), Q)) - me.past[a]["noise"][1])[mine(W.C.T2, 1536)])      # each holder stores t whole
    fit = np.concatenate([np.linalg.lstsq(np.concatenate(x).astype(float), np.concatenate(y), rcond=None)[0] for x, y in zip(rows, sums)])
    phase = lambda x, step: round(float(abs(np.exp(2j * np.pi * x / step).mean())), 2)
    return len(runs), phase(np.concatenate(sum(sums, [])), W.C.d1), phase(np.concatenate(narrow), W.C.d2), int((np.rint(fit) == KEY.s[:1280]).sum())


def split(form, drop, victim, msg, runs=8):
    """Holders 1 and 2 approve m0, and holder 3 approves m1. Each is sent List on its message. Then the victim falls and sends List on msg, and the coordinator goes on with this list.
    Gives the runs in which the coin shows before the fall, in which it shows after it, and in which msg gets a signature."""
    before = after = got = 0
    for seed in range(runs):
        W, c = world(form, drop, seed)
        approve(W, b"m0", (1, 2)), approve(W, b"m1", (3,))
        pos, coin = c.prepare(1), W.new("coin")
        term = {j: c.start((1, 2, 3), m, pos, coin, only=(j,)) for j, m in ((1, b"m0"), (2, b"m0"), (3, b"m1"))}
        a, b = (j for j in term if j != victim)
        R = dict(term[a], kappa=[x ^ y for x, y in zip(term[a]["kappa"], term[b]["kappa"])], who=(a, b))
        before += coin_of(W, dict(R, kappa=[x ^ y for x, y in zip(R["kappa"], term[victim]["kappa"])]))
        falls(W, victim)
        R = joined(c, R, victim, msg)
        after, got = after + coin_of(W, R), got + bool(answer(c, R) and signed(c, R))
    return before, after, got


def held_back(drop, leave, seed):
    """Holder 3 is held back from a list of two attempts, and from a second list on the first of them. The others of the first list stay, or leave it by Close. Then holder 3 falls.
    Gives how many of 20 first lists close, open at the first position and open at the second one behind a pass, how many second lists are taken, and the coefficients of s1 from two releases."""
    M = 5 if "sizes" in drop else 4
    W, c = world(2, drop, seed, M)
    approve(W, b"m0", W.all), approve(W, b"m1", W.all)
    tries, out = [], [0] * 5
    for _ in range(20):
        pos, other = c.prepare(2), tuple(sorted((3, M - 1 if M == 5 else 2, M)))
        A = c.start((1, 2, 3), b"m0", pos, only=(1, 2))
        for j in (1, 2) * leave:
            W.p[j].close(A["coin"])
        tries.append((A, c.start(other, b"m1", pos[:1], only=tuple(j for j in other if j != 3))))
    falls(W, 3)
    for A, B in tries:
        A = joined(c, A, 3, b"m0")
        x = c.open(A, 0) if c.step(A, 2) else None
        dead = c.open(A, 1) if x else None
        out[:4] = [u + v for u, v in zip(out, (coin_of(W, A), x is not None, dead is not None, B is not None))]
        if B and answer(c, B := joined(c, B, 3, b"m1")) and x:
            out[4] = found(c, A, B)
    return out


def again(M, seed):
    """An attempt is answered among 1, 2 and 3, so the bundles show the accept keys of all holders. It is listed again among 1 and the last two holders, and then holder 1 falls.
    Gives the honest holders that join, whether the coin shows, whether the bodies open, and then the coefficients of s1 from the second response, which the known keys open whatever its verdict is."""
    W, c = world(2, ("sizes",) * (M - 4), seed, M)
    approve(W, b"m0", W.all), approve(W, b"m1", W.all)
    while not answer(c, R := c.start((1, 2, 3), b"m0", c.prepare(1))):
        pass
    S, coin, R2 = (1, M - 1, M), W.new("coin"), None
    for j in (M, M - 1):
        R2 = (joined(c, R2, j, b"m1") if R2 else c.start(S, b"m1", R["pos"], coin, only=(j,))) or R2
    joins = len(R2["who"])
    falls(W, 1)
    R2 = joined(c, R2, 1, b"m1")
    assert c.step(R2, 1)
    if c.open(R2, 0) is None:
        return joins, coin_of(W, R2), False
    R2["z"][0] = c.response(R2, 0, R["keys"][0])
    return joins, coin_of(W, R2), True, found(c, R, R2)


def garbler(drop, late, seed):
    """A garbler falls before Commit, or after a refused opening. It takes its covers off the rows of its own seeds. Gives the verdict bits that it reads beside the opened one, of 15."""
    W, c = world(2, drop, seed)
    approve(W, b"m0", W.all)
    me = None if late else falls(W, 1)
    while True:
        (a, _), = pos = c.prepare(1)
        if 1 in W.garblers(a):
            R = c.start((2, 3, 4), b"m0", pos)
            if answer(c, R) == 0:
                break
    me = me or falls(W, 1)
    k, arc = me.past[a]["mine"] if late else me.items[a]["mine"], W.C.arc(W.C.walk(R["v"][0][0]))
    shown = c.walk(a, *R["v"][0])      # the keys of both garblers for the opened row
    read = [{me.rho(a, 1, 1, b): b for b in (0, 1)}.get(c.held[a]["rows"][i, 1] ^ kval("cover", a, 1, i, 1, k[i]) ^ x)
            for i in range(W.C.G) if i != arc for x in [0] + [kval("cover", a, g, i, 1, y) for g, y in shown.items() if g != 1]]
    true = [b for i, b in enumerate(W.truth[a]["bits"]) if i != arc for _ in (0, 1)]
    return sum(x == y for x, y in zip(read, true))


def absent(drop, seed, freed):
    """An attempt is answered among 1, 2 and 3. It is listed at holder 4 ahead of a second one, on a false coin. Holder 4 is shown its accept key, which the bundles have shown, and frees the second
    attempt, which is listed again among 1, 2 and 4. After two such runs holder 1 falls and adds its terms to the lists of holder 4.
    Gives how often holder 2 joins these lists, and the coefficients of s1 from the bodies of holder 4 on the first attempts, or on the freed ones."""
    W, c = world(2, drop, seed)
    [approve(W, m, W.all) for m in (b"m0", b"m1", b"m2")]
    held, rows, sums, joins = [], [], [], 0
    while len(held) < 2:
        R = c.start((1, 2, 3), b"m0", c.prepare(1))
        if answer(c, R):
            old = c.start((1, 2, 4), b"m1", R["pos"] + c.prepare(1), only=(4,))
            sent = W.p[4].step(old["coin"], old["kappa"], 2)
            assert W.p[4].reclaim(old["coin"], 0, R["keys"][0][4])      # the showing is taken
            new = c.start((1, 2, 4), b"m2", old["pos"][1:])
            held += [(R, old, sent, new)] * bool(answer(c, new))
    me = falls(W, 1)
    for R, old, sent, new in held:
        joins += W.p[2].start(old["S"], b"m1", old["coin"], old["pos"]) is not None
        me.start(old["S"], b"m1", old["coin"], old["pos"])
        d, xi, ref = H(old["d"], old["kappa"], 2), sent["xi"][4] ^ me.step(old["coin"], old["kappa"], 2)["xi"][4], new if freed else R
        ch = H("chain", old["d1"], 4, xi if "coin key" not in drop else 0)
        ch = H(ch, R["keys"][0][4] if "reject key" not in drop else 0) if freed else ch      # of the first attempt only the accept key is known
        z = xor(sent["body"][freed], flow(len(sent["body"][freed]), "body", d, freed, ch))[-8 * 640:]
        point = np.frombuffer(xor(z, flow(len(z), "lock", d, freed, 4, ref["keys"][0][4])), np.int64) % Q
        dc, m, rest = c.pick(old, freed)[3] - c.pick(ref, 0)[3], 0, (point - sum(lagrange(j, ref["S"], Q, 4) * p % Q for j, p in ref["points"].items())) % Q
        for t, at in enumerate(W.lanes):
            l = lagrange(at, W.lanes, Q, 4)
            m = (m + rotations(dc)[t::2] * (l * lagrange(at, (at, 1), Q, 4) % Q)) % Q
            rest = (rest - times_q(dc, me.lanes[t])[t::2] * (l * lagrange(1, (at, 1), Q, 4) % Q)) % Q
        rows.append(m), sums.append(rest.reshape(5, 128).T)
    return joins, int((centre(solve(np.concatenate(rows), np.concatenate(sums)).T.ravel(), Q) == KEY.s[:1280]).sum())


x, y = named((), 1), named(("hidden coin",), 1)
check(f"corrupt a member of the panels, then name w*: {x[0]} of 24 lists have a challenge with five chosen bits (chance gives 0.75), with {x[1]} signatures; control, with a coin that this holder knows, {y[0]} lists and {y[1]} signatures", x[0] < 4 and y[0] == 24 and y[1] > 8)
x, y = ([noise(drop, seed) for seed in (1, 2)] for drop in ((), ("noise from each",)))
check(f"corrupt a signer after the releases, and take off its noise: releases, the length of the mean phase on the wide and on the narrow grid (terms of 12 bits), and coefficients of s1 are {x}; control, with all noise of a place from the first member of its panel {y}",
      all(max(r[1:3]) < 0.04 for r in x) and all(r[1] > 0.9 and r[2] > 0.3 and r[3] == 1280 for r in y))
for form in (3, 2):
    x, y, z = ([split(form, drop, victim, m) for m in (b"m0", b"m1")] for drop, victim in (((), 3), ((), 1), (("digest",), 3)))
    check(f"split the request, {form} rounds, 8 runs each: the coin shows before the fall in {sum(r[0] for r in x + y)}; if the lone member falls, it shows in {x[0][1]} on m0 and {x[1][1]} on m1, with {x[0][2]} and {x[1][2]} signatures; "
          f"if one of the two falls, in {y[0][1]} and {y[1][1]}; control, with no digest in the pads it shows before the fall in {z[0][0]}", x[0][:2] == (0, 8) and x[0][2] > 1 and [x[1]] + y == [(0, 0, 0)] * 3 and z[0][0] == 8)
x = {(drop, leave): held_back(drop, leave, 1) for drop, leave in (((), 1), (("Close spends",), 1), (("Close ends",), 1), (("Close spends", "Close ends"), 1), (("sizes",), 1), ((), 0), (("reject key",), 0), (("sizes",), 0))}
print("hold back one member, then corrupt it. Of 20 lists: those that close, open, and open behind a pass, second lists that are taken, and coefficients of s1")
check(f"  the others leave by Close: {x[(), 1]}; controls, a Close that frees the items {x[('Close spends',), 1]}, that keeps the list {x[('Close ends',), 1]}, or both {x[('Close spends', 'Close ends'), 1]}, and five holders (2T - M = f) {x[('sizes',), 1]}",
      list(x.values())[:5] == [[20, 0, 0, 0, 0], [20, 0, 0, 20, 0], [20, 0, 0, 0, 0], [20, 20, 0, 20, 1280], [20, 0, 0, 20, 0]])
check(f"  the others stay: {x[(), 0]}; controls, no reject key in the chain {x[('reject key',), 0]}, and five holders {x[('sizes',), 0]}", x[(), 0] == [20, 20, 0, 0, 0] and x[("reject key",), 0][2] > 4 and x[("sizes",), 0] == [20, 20, 0, 20, 1280])
x, y = ([garbler(drop, late, seed) for late in (False, True) for seed in (1, 2)] for drop in ((), ("other cover",)))
check(f"a garbler falls before Commit (twice) or after a refused opening (twice): it reads {x} of the 15 other verdict bits; control, with no cover from the other garbler {y}", x == [0] * 4 and y == [15] * 4)
x, y = ([again(M, seed) for seed in (1, 2, 3)] for M in (4, 5))
check(f"list an answered attempt again, then corrupt a common member: honest holders that join, whether the coin shows, whether the bodies open, and then coefficients of s1 are {x}; control, five holders, where the lists meet in this member alone {y}", x == [(1, False, False)] * 3 and y == [(2, True, True, 1280)] * 3)
got = {drop: [[absent(drop, seed, freed) for seed in (1, 2, 3)] for freed in (0, 1)] for drop in ((), ("coin key",), ("reject key",), ("coin key", "reject key"))}
x = {drop: [[r[1] for r in rs] for rs in v] for drop, v in got.items()}
check(f"the absent holder answers such a list on a false coin, is shown its accept key and frees a second attempt, which signs; then a signer falls: the other common member joins {sum(r[0] for v in got.values() for rs in v for r in rs)} old lists; coefficients of s1 from the first attempts and from the freed ones {x[()]}; "
      f"controls, with no key of the coin in the chain {x['coin key',]}, with no reject key {x['reject key',]}, with neither {x['coin key', 'reject key']}",
      not any(r[0] for v in got.values() for rs in v for r in rs) and [[min(r) == 1280 if max(r) > 8 else False for r in v] for v in x.values()] == [[False, False], [True, False], [False, False], [True, True]])
sys.exit(1 if bad else 0)
