"""Frazil with few signers under copied processes (security/randomness-seeds.md), on the toy with real seeds, deposits, pads, chains and locks.

Run:  python3 randomness-frazil-alone.py   (about six minutes)

Five holders, degree 2. A copy is a second process on the state of a signer, which the coordinator resumes on replies of its choice.
Each play runs on the form as printed and must fail in its control. "Tags" is the variant in which each signer adds a tag on the
digest to its term for the key of the coin, and a chain starts at key plus tags (proofs/resets-seeds.md).
Gates and the check of a batch are ideal, floats stand for exact Gaussians, and approvals are given ahead for all messages but the forged one.
The last two parts run on values, with no parties. There one draw of variance V/R stands for the mean of the noise of R copies, and
the counts of opened responses follow from the error at 2^13 or 2^15 of them, which falls with the root of the count.
"""
import copy
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_alone")).items() if not k.startswith("_")})      # the toy of the folder variants

bad, KEY = [], Key(np.random.default_rng(78))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


tag = lambda p, d, j, l: kval(p.pair[l if p.j == j else j], "seal", d, j, l)


class Strict(Member):
    """A false showing closes the list."""

    def reclaim(s, coin, i, key):
        done = super().reclaim(coin, i, key)
        if not done and coin in s.lists and not s.corrupt:
            s.close(coin)
        return done


class Tagged(Strict):
    """Each signer adds a tag on the digest to its term for the key of the coin, and the chain starts at key plus tags."""

    def step(s, coin, reply, count):
        L = s.lists.get(coin)
        first = L is not None and L["first"] and (reply.get("e") if s.W.four else L["last"])
        if first:
            d, x = H(L["d"], reply, count), s.own(("xi", coin, s.j))
            for l in L["S"]:
                x ^= tag(s, d, l, s.j) if l != s.j else 0
            L["ch"] = H("chain", d, s.j, x)
        out = super().step(coin, reply, count)
        for l in L["S"] if first and out else ():
            out["xi"][l] ^= tag(s, d, s.j, l) if l != s.j else 0
        return out


class TaggedDesk(Desk):
    def step(c, R, count, lie=None):
        first, done = R["ch"] is None, super().step(R, count, lie)
        if done and first and R["ch"]:
            R["ch"] = {l: H("chain", R["d"], l, x) for l, x in R["raw"].items()}
        return done


def world(four, S_, corrupt, seed, tagged=False):
    W = Alone(four, 5, 2, S_, corrupt, seed, (), KEY)
    W.tagged = tagged
    for p in W.p.values():
        p.approved |= {b"m%d" % i for i in range(400)}
        p.__class__ = Tagged if tagged else Strict
    return W, (TaggedDesk if tagged else Desk)(W)


def cheaters(good):
    """Signers 1 to 3 of five holders. With None two signers cheat and the third is copied, with 2 this signer is good beside a cheater and a copy, and with 0 nobody cheats and all three are copied."""
    return {None: {1, 2}, 2: {1, 4}, 0: set()}[good]


def twin(p):
    q = copy.copy(p)
    q.items, q.lists = copy.deepcopy(p.items), copy.deepcopy(p.lists)
    return q


def right(s1):
    """The coefficients that are right. All 1,280 count only if they also sign a new message under the stock verifier."""
    s1, rng, mu = centre(s1 % Q, Q), np.random.default_rng(5), message_representative(KEY.pk, b"never approved")
    n = int((s1 == KEY.s[:1280]).sum())
    for _ in range(300 if n == 1280 else 0):
        y = rng.integers(1 - 2 ** 19, 2 ** 19, 1280)
        w1, ct, ch, _ = challenge(mu, rd(KEY.A.times(y % Q)))
        if KEY.finish(b"never approved", y + times(ch, s1), w1, ct, ch):
            return n
    return min(n, 1279)


def passed(W, c, j, early=False):
    """True lists of one position until one passes. Gives the run and a snapshot of signer j after List, or before it."""
    for n in range(40):
        pos, coin = c.prepare(1), W.new("coin")
        snap = twin(W.p[j])
        R = c.start(W.S, b"m%d" % n, pos, coin)
        snap = snap if early else twin(W.p[j])
        if all(c.step(R, int(t == 0)) for t in range(2 + W.four)) and c.open(R, 0):
            return R, snap


def resume(W, c, R, snap, start):
    """One resumption of the snapshot on a false coin, with no other party. Gives the gaps of the points and of the challenges."""
    j, kappa = snap.j, next([t, 7] for t in range(start, start + 99) if W.K.pick(R["mu"], c.held[R["pos"][0][0]]["w"], H([t, 7], R["d1"], 0)))
    steps = [dict(kappa=kappa), dict(D={0: 1}, e={}, ek={}), dict(D={}, e={0: [0] * 6}, ek={0: 0}, e2=0)] if W.four else [dict(kappa=kappa, e2=0), dict(D={0: 1}, e={0: [0] * 6}, ek={})]
    p, d = twin(snap), R["d1"]
    R["coin"] in p.lists or p.start(W.S, R["msg"], R["coin"], R["pos"])
    for t, reply in enumerate(steps):
        out, d = p.step(R["coin"], reply, int(t == 0)), H(d, reply, int(t == 0))
    body, x = out["body"][0], R["raw"][j]
    for l in (l for l in W.S if W.tagged and W.p[l].corrupt):      # cheaters move their own tags to the new digest
        x ^= tag(W.p[l], R["bodies"][0]["d"], l, j) ^ tag(W.p[l], d, l, j)
    data = xor(body, flow(len(body), "body", d, 0, H(H("chain", d if W.tagged else R["d1"], j, x), ints(R["xp"][j]))))[32 * len(c.shape(R, 0)):]
    z = np.frombuffer(xor(data, flow(len(data), "lock", d, 0, j, R["keys"][0][j])), np.int64) % Q
    return (R["points"][j] - z) % Q, c.pick(R, 0)[3] - W.K.pick(R["mu"], c.held[R["pos"][0][0]]["w"], H(kappa, R["d1"], 0))[3]


def join(points, at): return sum(lagrange(j, tuple(points), Q, at) * v % Q for j, v in points.items()) % Q


def after_list(four, tagged, cheaters=(4, 5), early=False):
    W, c = world(four, (1, 2, 3), set(cheaters), 21 + four, tagged)
    R, snap = passed(W, c, 1, early)
    return right(join({1: divide(*resume(W, c, R, snap, 1)), **{l: W.p[l].lanes[0] for l in cheaters}}, W.lanes[0]))


def no_cheater(four, hits):
    W, c = world(four, (1, 2, 3), set(), 23 + four)
    return right(join({j: divide(*resume(W, c, *passed(W, c, j), 1)) for j in hits}, W.lanes[0]))


def two_lanes(four, tagged):
    W, c = world(four, (1, 2, 3, 4), {4, 5}, 25 + four, tagged)
    R, snap = passed(W, c, 1)
    rows, rhs = [], []
    for start in (1, 200):
        dz, dc = resume(W, c, R, snap, start)
        m = 0
        for t, at in enumerate(W.lanes):
            w, among = lagrange(at, W.lanes, Q, 1), (at, 4, 5)
            known = sum(lagrange(i, among, Q, 1) * W.p[i].lanes[t] % Q for i in (4, 5)) % Q
            dz = (dz - w * times_q(dc, known)[t::2]) % Q
            m = (m + w * lagrange(at, among, Q, 1) % Q * (rotations(dc)[t::2] % Q)) % Q
        rows.append(m), rhs.append(dz.reshape(5, 128).T)
    return right(solve(np.concatenate(rows), np.concatenate(rhs)).T.ravel())


class Stale:
    """A good signer answers once, so the coordinator has only its messages on the true view."""

    def __init__(s, p): s.p, s.said, s.at = p, [], None
    def __getattr__(s, x): return getattr(s.p, x)

    def step(s, *a):
        if s.at is None:
            s.said.append(s.p.step(*a))
            return s.said[-1]
        s.at += 1
        return s.said[s.at - 1]


def branch(W, c, R, snaps, R0, lie):
    """Resumes the snapshots taken after Mask on a changed reply, up to the bodies, under the chain keys of the true run."""
    true, R2 = dict(W.p), copy.deepcopy(R0)
    for j, p in snaps.items():
        W.p[j] = twin(p) if not isinstance(p, Stale) else p
        if isinstance(p, Stale):
            p.at = 0
    c.step(R2, 0, lie)
    first = copy.deepcopy(R2["next"])
    if W.four:
        c.step(R2, 0)
    W.p.update(true)
    R2["ch"] = R2["ch"] if W.tagged else {l: H("chain", R["d1"], l, x) for l, x in R["raw"].items()}
    R2["bodies"][0]["more"] = {l: ints(x) for l, x in R["xp"].items()}
    c.open(R2, 0)
    return R2, first


def after_mask(W, c, good, count, n):
    R = c.start(W.S, b"m%d" % n, c.prepare(count))
    if not c.step(R, count):
        return None
    snaps, R0 = {j: twin(W.p[j]) if j != good else Stale(W.p[j]) for j in W.S}, copy.deepcopy(R)
    if good:
        W.p[good] = snaps[good]
    c.step(R, 0)
    opened = copy.deepcopy(R["next"])
    if W.four:
        c.step(R, 0)
    if good:
        W.p[good] = snaps[good].p
    return R, snaps, R0, opened


def both_seeds(four, good, tagged=False, seed=0):
    """A list of six positions, and a snapshot after Mask. The copy gives the seed of the first position that the true run did not show, which the coordinator tells by the length of the response.
    Under the reject seed a later position answers, and the accept seed frees its attempt at the true process, which answers again in a second list. In four rounds this list is told a number that passes more often, under the blind that has shown.
    Gives the right coefficients, the resumptions and the approved lists."""
    W, c = world(four, (1, 2, 3), cheaters(good), 27 + four + 100 * seed, tagged)
    used = lists = 0
    for n in range(0, 12, 2):
        got, lists = after_mask(W, c, good, 6, n), lists + 1
        if got is None:
            continue
        R, snaps, R0, opened = got
        chain = {j: H(x, R["bodies"][0]["more"][j]) for j, x in R["ch"].items()}
        passes = c.open(R, 0)
        for cells in (14, 15, 13) if passes else (9, 10, 8):
            used += 1
            R2, other = branch(W, c, R, snaps, R0, lambda reply: reply["D"].update({0: (reply["D"][0] - cells * (PP // 32)) % PP}))
            if (R2["z"][0] is None) == bool(passes):
                break
        else:
            continue
        (reject, _), (_, accept) = (R2["sums"][0], R["sums"][0]) if passes else (R["sums"][0], R2["sums"][0])
        R["ch"] = {j: H(x, reject[j]) for j, x in chain.items()}
        at = next((i for i in range(1, 6) if c.open(R, i)), None)
        if at is None or not all(W.p[j].reclaim(R["coin"], 0, accept[j]) for j in W.S):
            continue
        R3, lists, gap = c.start(W.S, b"m%d" % (n + 1), [(R["pos"][at][0], W.new("kit"))]), lists + 1, 10 * (PP // 32)
        if four:
            lam = (np.array(other["e"][0], object) - np.array(opened["e"][0], object)) * pow(cells * (PP // 32), -1, PP) % PP
            done = c.step(R3, 1) and c.step(R3, 0, lower(gap)) and c.step(R3, 0, mend(lam * gap))
        else:
            done = c.step(R3, 1) and c.step(R3, 0)
        if done and c.open(R3, 0):
            p, p3 = c.pick(R, at), c.pick(R3, 0)
            return right(divide((R["z"][at] - p[0] - R3["z"][0] + p3[0]) % Q, p[3] - p3[3])), used, lists
    return 0, used, lists


def lower(gap): return lambda reply: reply["D"].update({0: (reply["D"][0] - gap) % PP})


def mend(shift, bit=0):
    """The reply to the opening, moved so that it fits a false number, and the reply for the bit, moved by the blind of bits."""
    def lie(reply):
        reply["e"][0] = ints((np.array(reply["e"][0], object) - shift) % PP)
        reply["ek"].update({0: reply["ek"][0] ^ bit} if reply["ek"] else {})
    return lie


def false_showing(four):
    """After a pass a false key closes the list, so that the true key frees nothing. Gives the answers to the true key, after a false one and with none."""
    W, c = world(four, (1, 2, 3), set(), 30 + four)
    R, _ = passed(W, c, 1)
    return W.p[1].reclaim(R["coin"], 0, 5) or W.p[1].reclaim(R["coin"], 0, R["keys"][0][1]), W.p[2].reclaim(R["coin"], 0, R["keys"][0][2])


def blind(good):
    """One resumption at Open shows the blind. Later lists have no copy. Counts refused responses that open on a false number."""
    W, c = world(1, (1, 2, 3), cheaters(good), 31)
    R, snaps, R0, opened = after_mask(W, c, good, 1, 0)
    _, first = branch(W, c, R, snaps, R0, lambda reply: reply["D"].update({0: (reply["D"][0] - 1) % PP}))
    lam, hit, total, gap = (np.array(first["e"][0], object) - np.array(opened["e"][0], object)) % PP, 0, 0, 9 * (PP // 32)
    for n in range(1, 25):
        R = c.start(W.S, b"m%d" % n, c.prepare(1))
        if not c.step(R, 1):
            continue
        D = R["next"]["D"][0]
        c.step(R, 0, lambda reply: reply["D"].update({0: (D - gap) % PP}))
        c.step(R, 0, lambda reply: reply["e"].update({0: ints((np.array(reply["e"][0], object) - lam * gap) % PP)}))
        if not W.truth[R["pos"][0][1]]["bits"][W.C.first(D)]:
            total += 1
            hit += bool(c.open(R, 0)) and bool(abs(R["z"][0] - W.C.d1 * W.truth[R["pos"][0][0]]["x"][:1280]).max() < 12 * W.C.d1)
    return hit, total


def both_blinds(W, c, good):
    """Four rounds, a snapshot after Mask. One Open on another number shows the blind, and the blind of bits if the verdict differs there."""
    lk, used = 0, 0
    while not lk:
        R, snaps, R0, opened = after_mask(W, c, good, 1, used)
        gap = (14 if c.open(R, 0) else 9) * (PP // 32)      # past the edge of the circle after a pass, and short of it after a refusal
        first = branch(W, c, R, snaps, R0, lower(gap))[1]
        lk, used = first["ek"][0] ^ opened["ek"][0], used + 1
    return (np.array(first["e"][0], object) - np.array(opened["e"][0], object)) * pow(gap, -1, PP) % PP, lk, used


def true_response(W, R): return bool(abs(R["z"][0] - W.C.d1 * W.truth[R["pos"][0][0]]["x"][:1280]).max() < 12 * W.C.d1)


def swap(good):
    """Four rounds. Later lists have no copy, and the reply for the bit is moved by the blind of bits. Counts refused and passed responses that open."""
    W, c = world(1, (1, 2, 3), cheaters(good), 32)
    (_, lk, used), count = both_blinds(W, c, good), [[0, 0], [0, 0]]
    for n in range(100, 124):
        R = c.start(W.S, b"m%d" % n, c.prepare(1))
        if c.step(R, 1) and c.step(R, 0) and c.step(R, 0, mend(0, lk)):
            b = W.truth[R["pos"][0][1]]["bits"][W.C.first(R["D"][0])]
            count[b][1] += 1
            count[b][0] += bool(c.open(R, 0)) and true_response(W, R)
    return used, *count


def edge(four, good, cells, flip=0):
    """Later lists have no copy. The number is told some cells lower under the blind that has shown, and with flip the reply for the bit is moved too.
    Counts positions, responses that open, and positions that do what the verdict at the told cell says, as the last part of this script takes it."""
    W, c = world(four, (1, 2, 3), cheaters(good), 50 + four)
    (lam, lk), gap, tried, opened, agree = both_blinds(W, c, good)[:2] if four else (second_coin(W, c, good), 0), cells * (PP // 32), 0, 0, 0
    for n in range(100, 116):
        R = c.start(W.S, b"m%d" % n, c.prepare(1))
        if c.step(R, 1) and (c.step(R, 0, lower(gap)) and c.step(R, 0, mend(lam * gap, lk * flip)) if four else c.step(R, 0, lambda reply: (lower(gap)(reply), mend(lam * gap)(reply)))):
            got = bool(c.open(R, 0)) and true_response(W, R)
            tried, opened, agree = tried + 1, opened + got, agree + (got == W.truth[R["pos"][0][1]]["bits"][W.C.first(R["D"][0])] ^ flip)
    return tried, opened, agree


def before_answer(good):
    """Four rounds, a snapshot after Open. One Answer on a changed reply shows the factors, the blind of bits and the other seed."""
    W, c = world(1, (1, 2, 3), cheaters(good), 33)
    hit = total = 0
    for n in range(12):
        R = c.start(W.S, b"m%d" % n, c.prepare(1))
        if not (c.step(R, 1) and c.step(R, 0)):
            continue
        snaps, R2, true = {j: twin(W.p[j]) if j != good else Stale(W.p[j]) for j in W.S}, copy.deepcopy(R), dict(W.p)
        W.p.update({good: snaps[good]} if good else {})
        c.step(R, 0)
        if c.open(R, 0):
            W.p.update(true)
            continue
        W.p.update(snaps)
        if good:
            snaps[good].at = 0
        c.step(R2, 0, lambda reply: reply["ek"].update({0: reply["ek"][0] ^ 1}))
        W.p.update(true)
        c.open(R2, 0)
        k, one, two = R["pos"][0][1], R["sums"][0][1], R2["sums"][0][1]
        lk = kmul(one[1] ^ W.p[1].keys(k)[1], kinv(one[1] ^ two[1] or 1))      # the cheater knows its own seed
        total, hit = total + 1, hit + ((one[3] ^ kmul(one[3] ^ two[3], lk)) == W.p[3].keys(k)[1] and lk == W.ksrc(("lamk", W.blind)))
    return hit, total


def second_coin(W, c, good):
    """Three rounds, a snapshot after List. Mask on a second coin shows the blind."""
    R = c.start(W.S, b"m0", c.prepare(1))
    snaps, R2, true = {j: twin(W.p[j]) if j != good else Stale(W.p[j]) for j in W.S}, copy.deepcopy(R), dict(W.p)
    W.p.update({good: snaps[good]} if good else {})
    c.step(R, 1)
    W.p.update(snaps)
    if good:
        snaps[good].at = 0
    c.step(R2, 1, lambda reply: reply.update(kappa=[3, 7]))
    W.p.update(true)
    a, b = R["next"], R2["next"]
    return (np.array(a["e"][0], object) - np.array(b["e"][0], object)) * pow((a["D"][0] - b["D"][0]) % PP, -1, PP) % PP


def blind_three(good):
    W, c = world(0, (1, 2, 3), cheaters(good), 35)
    return sum(x == y for x, y in zip(ints(second_coin(W, c, good)), ints(W.src(("lam", W.blind), 6, PP))))


def coin_blind(four, good):
    """Resumptions after List show the blind of coins. Counts responses of later lists, with no copy, on a coin that the coordinator picks."""
    W, c = world(four, (1, 2, 3), cheaters(good), 36 + four)
    R = c.start(W.S, b"m0", c.prepare(1))
    snaps, R0, true = {j: twin(W.p[j]) if j != good else Stale(W.p[j]) for j in W.S}, copy.deepcopy(R), dict(W.p)
    W.p.update({good: snaps[good]} if good else {})
    c.step(R, 1), c.step(R, 0)

    def again(gap, e2):      # the opening for the coin in four rounds, and in three the sum for a key that the true run has shown
        R2 = copy.deepcopy(R0)
        W.p.update({j: twin(p) if j != good else p for j, p in snaps.items()})
        if good:
            snaps[good].at = 0
        c.step(R2, 1, lambda reply: reply.update(kappa=[x ^ y for x, y in zip(reply["kappa"], gap)], **({} if four else dict(e2=reply["e2"] ^ e2))))
        c.step(R2, 0)
        W.p.update(true)
        return R2["next"]["e2"] ^ R["next"]["e2"] if four else R2["raw"][1] ^ R["raw"][1]
    unit = 1 if four else kinv(again((0, 0), 1))
    lam = [kmul(again(gap, 0), unit) for gap in ((1, 0), (0, 1))]
    W.p.update(true)
    hit = total = 0
    for n in range(1, 13):
        R, mend = c.start(W.S, b"m%d" % n, c.prepare(1)), lambda reply: reply.update(e2=reply["e2"] ^ kmul(lam[0], n) ^ kmul(lam[1], 7))
        def pick(reply):
            reply["kappa"] = [reply["kappa"][0] ^ n, reply["kappa"][1] ^ 7]
            four or mend(reply)
        if c.step(R, 1, pick) and c.step(R, 0) and (not four or c.step(R, 0, mend)):
            total += 1
            hit += bool(c.open(R, 0)) and bool(W.K.finish(R["msg"], R["z"][0], *c.pick(R, 0)[1:4]))
    return hit, total


def helper_commit(copies):
    """Two signers cheat, and a helper on their panel of three sends Commit again on new bytes. Gives the deviation of the response from the grid of the table, over the step."""
    W, c = world(1, (1, 2, 3), {1, 2}, 37)
    W.C = Consts(3, 2, 3, 5, comb(5, 2))
    for n in range(40):
        a = W.new("attempt")
        snap, sent = twin(W.p[5]), {}
        for j, p in W.p.items():
            p.rng = np.random.default_rng(n) if j != 5 and not p.corrupt else p.rng
            if p.corrupt:      # cheaters add no noise
                p.rng = type("Quiet", (), dict(normal=lambda s, m, v, k: np.zeros(k)))()
            sent[j] = p.commit(a)
        c.held[a] = c.add(a, sent)
        for p in W.p.values():
            p.take(a, c.held[a]["w"])
        R = c.start(W.S, b"m%d" % n, [(a, W.new("kit"))])
        if all(c.step(R, int(t == 0)) for t in range(3)) and c.open(R, 0):
            at = next(t for t in range(5) if W.panel(a, t, 3) == (1, 2, 5))
            more = [centre((twin(snap).commit(a)["x1"] - sent[5]["x1"])[at::5] % Q, Q) for _ in range(copies - 1)]
            z = (R["z"][0] - c.pick(R, 0)[0])[at::5] + sum(more) / copies
            return float(np.std(z / W.C.d1 - np.rint(z / W.C.d1)))


def deposits(four):
    """A copy of a helper deposits again. Counts the products of an attempt, a kit, a coin and the blind whose bytes differ from the first deposit, and for the first three those that differ from the deposit on another item."""
    W, c = world(four, (1, 2, 3), {1, 2}, 38)
    (a, k), (a2, k2) = c.prepare(2)
    apart = lambda x, y: np.array([sum(ser([x[name]]) != ser([y[name]]) for name in x), len(x)])
    again = other = 0
    for x, y in ((a, a2), (k, k2), (W.new("coin"), W.new("coin")), (W.blind, None)):
        q = twin(W.p[4])
        q.memo = {}
        one = W.p[4].deposit(x, W.S)
        again, other = again + apart(one, q.deposit(x, W.S)), other + (apart(one, W.p[4].deposit(y, W.S)) if y else 0)
    return again, other


ft, back = lambda x: np.fft.fft(x * TW), lambda x: (np.fft.ifft(x) * TW.conj()).real


def challenges(rng, n):
    """Admitted challenges among n, in the form of ft."""
    c = np.zeros((n, 256))
    np.put_along_axis(c, np.argsort(rng.random((n, 256)), 1)[:, :49], rng.choice((-1, 1), (n, 49)), 1)
    return c[(back(abs(ft(c)) ** 2)[:, 1:128] ** 2).sum(1) < FILTER + .5]


def averaged(C, M, part, copies, releases, seed):
    """On values. In each release one piece of M, by turns, has its panel filled by the cheaters and the copy, and the mean of the copies' noise stands for the noise. Least squares on these places, read modulo the step of the table."""
    rng, s = np.random.default_rng(seed), KEY.s[:1280] if part == 0 else KEY.s[1280:]
    step, var = ((C.d1, C.hid[0] * C.d1 ** 2 + 32 * 1183 ** 2), (C.d2, C.hid[1] * C.d2 ** 2 + 1200 ** 2 + (Q / 2 ** C.r) ** 2 / 12))[part]
    gram, side = np.zeros((len(s) // 256, 256, 256)), np.zeros((len(s) // 256, 256))
    for a, c in enumerate(challenges(rng, 2 * releases)[:releases].astype(np.int64)):
        at = np.arange(len(s) * (a % M) // M, len(s) * (a % M + 1) // M)
        z = step * C.tab[part].draw(rng, len(at)) + times(c, s)[at] + rng.normal(0, (var / copies) ** .5, len(at))
        for l in set(at // 256):
            rows = rotations(c)[at[at // 256 == l] % 256].astype(float)
            gram[l], side[l] = gram[l] + rows.T @ rows, side[l] + rows.T @ ((z[at // 256 == l] / step + .5) % 1 - .5) * step
    return np.clip(np.linalg.solve(gram, side[..., None]).ravel(), -4, 4)


def mended(est):
    """s1 from an estimate. Up to four of the 20 least sure coefficients move to their second nearest integer, until t - A s1 is short."""
    s1 = np.rint(est).astype(np.int64)
    at = np.argsort(-abs(est - s1))[:20]
    step = {i: 1 if est[i] > s1[i] else -1 for i in at}
    rest, column = (KEY.t - KEY.A.times(s1))[:64], {i: KEY.A.times(step[i] * (np.arange(1280) == i))[:64] for i in at}
    for some in (x for n in range(5) for x in combinations(at, n)):
        if abs(centre((rest - sum(column[i] for i in some)) % Q, Q)).max() <= 4:
            s1[list(some)] += [step[i] for i in some] or 0
            break
    return s1


def from_s2(est):
    """s1 from t and the 1,280 surest coefficients of an estimate of s2."""
    at = np.argsort(abs(est - np.rint(est)))[:1280]
    return solve((KEY.A.low.astype(np.int64) + (KEY.A.high.astype(np.int64) << 11))[at] % Q, (KEY.t[at] - np.rint(est[at]).astype(np.int64)) % Q).ravel()


def leaning(C, cells, want, count, seed):
    """On values, with the tables, the coin and the cells of the toy. The number is told less some cells, and a response opens if the verdict is want.
    Gives the share of positions that open, the slope of least squares on the true s2, and log2 of the responses at which its error falls to 0.14."""
    rng, spectrum, num, den, got, lists = np.random.default_rng(seed), ft(KEY.s.reshape(11, 256)), 0, 0, 0, 0
    noise = (C.hid[1] * C.d2 ** 2 + 1200 ** 2 + (C.T2 - C.f) * (Q / 2 ** C.r) ** 2 / 12) ** .5
    while got < count:
        F = ft(challenges(rng, 512))
        nu = np.rint(back(F[:, None] * spectrum)).reshape(len(F), -1)
        x, keep = np.concatenate([C.tab[0].draw(rng, (len(F), 1280)), C.tab[1].draw(rng, (len(F), 1536))], 1), []
        for a, b in zip(x, nu):
            o, (lo, hi) = int(rng.integers(2 ** RING)), C.coin(rng)
            keep.append(C.bits_of(o, hi)[C.first(int((-C.theta(a, b) / C.L + (o - lo) / 2 ** RING - cells / C.G) % 1 * PP))] == want)
        keep = np.flatnonzero(keep)
        lists, got, z = lists + len(F), got + len(keep), C.d2 * x[keep, 1280:] + nu[keep, 1280:] + rng.normal(0, noise, (len(keep), 1536))
        num, den = num + (F[keep, None].conj() * ft(z.reshape(-1, 6, 256))).sum(0), den + (abs(F[keep]) ** 2).sum(0)
    est, s2 = back(num / den).ravel(), KEY.s[1280:]
    slope = est @ s2 / (s2 @ s2)
    return got / lists, slope, log2(got * (np.std(est - slope * s2) / slope / 0.14) ** 2)


print("Coefficients of s1 that are right, of 1,280: the play | its control")
for four, name in ((1, "four rounds"), (0, "three rounds")):
    a, b = after_list(four, False), after_list(four, True)
    check(f"{name}, 3 of 5, both helpers cheat, one signer copied after List, two good; one resumption | tags: {a} | {b}", a == 1280 and b < 20)
    a, b = after_list(four, False, early=True), after_list(four, True, early=True)
    check(f"{name}, the same with a copy from before List | tags: {a} | {b}", a == 1280 and b < 20)
    a = after_list(four, True, (2, 3))
    check(f"{name}, the same under tags if the other two signers cheat, where tags do not help: {a}", a == 1280)
    a, b = two_lanes(four, False), two_lanes(four, True)
    check(f"{name}, 4 of 5, two cheat, one signer copied, two good; two resumptions | tags: {a} | {b}", a == 1280 and b < 20)
    a, b = no_cheater(four, (1, 2, 3)), no_cheater(four, (1, 2))
    check(f"{name}, 3 of 5, no cheater, three signers copied on three lists | two signers: {a} | {b}", a == 1280 and b < 20)
    a, b = [both_seeds(four, None, seed=x) for x in range(4)], both_seeds(four, 2)
    check(f"{name}, 3 of 5, two signers cheat, the third copied after Mask; both seeds show; coefficients, resumptions and approved lists in four runs | beside a good signer: {a} | {b}", all(x[0] == 1280 for x in a) and b[0] == 0 < b[1])
    a = both_seeds(four, 0)
    check(f"{name}, the same with no cheater and all three signers copied: {a}", a[0] == 1280)
    a = both_seeds(four, None, True)
    check(f"{name}, the same under tags, which do not help here: {a}", a[0] == 1280)
    a = false_showing(four)
    check(f"{name}, the true key frees after a false showing | with none: {a[0]} | {a[1]}", a == (False, True))
    W, c = world(four, (1, 2, 3), set(), 39, True)
    pool, good = [], 0
    for n in range(6):
        sig, _, pool = c.sign(W.S, b"m%d" % n, pool, 3)[:3]
        good += KEY.verifier.verify(sig, b"m%d" % n) is None
    check(f"{name}, tags: {good} of 6 signatures verify", good == 6)
print("Blinds and helpers: the play | its control")
a, b = before_answer(None), before_answer(2)
check(f"four rounds, a copy after Open; refusals whose accept seed and blind of bits show | beside a good signer: {a[0]} of {a[1]} | {b[0]} of {b[1]}", a[0] == a[1] > 0 and b[0] == 0 and b[1] > 0)
a, b = blind_three(None), blind_three(2)
check(f"three rounds, a copy after List; residues of the blind, of 6 | beside a good signer: {a} | {b}", a == 6 and b == 0)
for four, name in ((1, "four rounds, two"), (0, "three rounds, three")):
    a, b = coin_blind(four, None), coin_blind(four, 2)
    check(f"{name} resumptions after List; later signatures on a coin that the coordinator picked | beside a good signer: {a[0]} of {a[1]} | {b[0]} of {b[1]}", a[0] > 0 and b[0] == 0 and b[1] > 0)
a, b = helper_commit(256), helper_commit(1)
check(f"a helper sends Commit 256 times; distance of the response from the grid, in steps | once: {a:.2f} | {b:.2f}", a < 0.15 and b > 0.25)
a, b = blind(None), blind(2)
check(f"four rounds, the blind after one resumption; refused responses that open in later lists | beside a good signer: {a[0]} of {a[1]} | {b[0]} of {b[1]}", a[0] > 0 and b[0] == 0 and b[1] > 0)
a, b = swap(None), swap(2)
check(f"four rounds, the blind of bits after {a[0]} resumption(s); refused and passed responses that open in later lists | beside a good signer: {a[1][0]} of {a[1][1]} and {a[2][0]} of {a[2][1]} | {b[1][0]} of {b[1][1]} and {b[2][0]} of {b[2][1]}",
      a[1][0] == a[1][1] > 0 == a[2][0] < a[2][1] and b[1][0] == b[2][0] == 0 < b[1][1])
a, b, d, e = blind_three(0), [coin_blind(four, 0) for four in (1, 0)], blind(0), swap(0)
check(f"no cheater, all three signers copied: residues {a} of 6; picked coins {b[0][0]} of {b[0][1]} and {b[1][0]} of {b[1][1]}; refused responses {d[0]} of {d[1]}, and {e[1][0]} of {e[1][1]} by the blind of bits",
      a == 6 and b[0][0] > 0 < b[1][0] and d[0] > 0 and e[1][0] == e[1][1] > 0)
for four, cells, flip, name in ((1, 13, 0, "four rounds"), (0, 13, 0, "three rounds"), (1, 12, 1, "four rounds, with the blind of bits too")):
    a, b = edge(four, None, cells, flip), edge(four, 2, cells, flip)
    check(f"{name}, later lists on a number told {cells} cells lower; responses that open, and positions that follow the verdict at the told cell | beside a good signer: {a[1]} and {a[2]} of {a[0]} | {b[1]} of {b[0]}", a[2] == a[0] > a[1] > 0 == b[1] < b[0])
for four, name in ((1, "four rounds"), (0, "three rounds")):
    a, b = deposits(four)
    check(f"{name}, a copy of a helper deposits again; products whose bytes differ | on another item: {a[0]} of {a[1]} | {b[0]} of {b[1]}", a[0] == 0 < a[1] and b[0] == b[1] > 0)
print("Counts by least squares on row 3s, for an error of 0.14 in each coefficient (log2)")
C = Alone(1, 5, 2, (1, 2, 3), set(), 1, (), KEY).C
wide, narrow, unit = C.hid[0] * C.d1 ** 2 + 32 * 1183 ** 2, C.hid[1] * C.d2 ** 2 + 1200 ** 2, 49 * 0.14 ** 2
print(f"   responses with no test {log2((C.vars[1] * C.d2 ** 2 + narrow) / unit):.0f}, refused ones {log2((C.vars[1] * C.d2 ** 2 + narrow) * 0.446 ** 2 / unit):.0f}")
print(f"   copies of Commit times releases, panels of f + 1: wide part among 3, 5 and 7 {log2(3 * wide / unit):.0f}, {log2(5 * wide / unit):.0f}, {log2(7 * wide / unit):.0f}; narrow part among 3 {log2(3 * narrow / unit):.0f}")
x, turns = (np.arange(4096) + .5) / 4096 - .5, np.arange(-40, 41)[:, None]
for name, v in (("wide", wide / C.d1 ** 2), ("narrow", narrow / C.d2 ** 2)):      # noise that is read modulo the step tells less, by its Fisher information
    more = [-log2(((((x + turns) * p).sum(0) ** 2 / p.sum(0)).sum() / p.sum()) * R / v) for R in (128, 64, 32, 16, 8) for p in [np.exp(-(x + turns) ** 2 * R / (2 * v))]]
    print(f"   bits more on the {name} part at 128, 64, 32, 16 and 8 copies of each Commit: " + ", ".join("%.1f" % y for y in more))
print("The same counts on values, with 2^10 releases: coefficients of s1 that are right | at a sixteenth of the copies")
for M, part, count in ((3, 0, 33), (5, 0, 34), (7, 0, 35), (3, 1, 27)):
    a, b = (right((from_s2 if part else mended)(averaged(C, M, part, 2 ** (x - 10), 2 ** 10, x))) for x in (count, count - 4))
    check(f"{('wide', 'narrow')[part]} part among {M}, copies times releases 2^{count}: {a} | {b}", a == 1280 and b < 1100)
print("Opened responses on values: share of positions that open, size of the slope on s2, log2 of the responses at which the error falls to 0.14")
for text, cells, want, size, holds in (("refused ones, by the blind of bits", 0, 0, 15, lambda s, n: 25.3 < n < 26.3), ("control: passed ones", 0, 1, 15, lambda s, n: abs(s) < 0.5),
                                       ("on a number told 9 cells lower, where nine in ten open and the lean cancels", 9, 1, 15, lambda s, n: abs(s) < 0.5),
                                       ("on a number told 13 cells lower, at the edge of the circle", 13, 1, 13, lambda s, n: n < 22), ("12 cells lower, and moved by the blind of bits", 12, 0, 13, lambda s, n: n < 21)):
    a = leaning(C, cells, want, 2 ** size, 40)
    check(f"{text}, from 2^{size}: {a[0]:.2f}, {abs(a[1]):.1f}" + (f", {a[2]:.1f}" if abs(a[1]) > 0.5 else ""), holds(*a[1:]))
sys.exit(1 if bad else 0)
