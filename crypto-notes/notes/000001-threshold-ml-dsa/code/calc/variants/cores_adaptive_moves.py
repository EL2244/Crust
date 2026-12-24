"""The eight moves of the first table of section 7 of proofs/cores-adaptive.md, played against Nunatak on cores, each beside a control.

Run:  python3 cores_adaptive_moves.py   (about a minute)

Three of five holders sign, f = 2, in three stages and with no round of approval, as in Theorem 1. The plain form does not run.
Moves 1 to 3 and 5 to 8 run at full size on the parties of _nunatak_cores_parties.py, whose head says what is real and what is ideal. OpenSSL verifies each signature and each forgery.
Move 4 runs on the small cores of _circulant_cores.py, with real lists and adders, where the sums of the link run on values in an ideal box.
A fall shows the store and all that the party ever held, erased values too, and the adversary then runs its steps again on any view. The toy keeps these values in place of computing them again.
Where a control gains, the move under all rules runs the same solver. So a line shows that this solver finds nothing, and not that no solver does. What a reduction shows at a fall is counted in engine_adaptive_swap.py.
Plays read messages, public values and what falls or a spoil show. Two plays plant luck in place of many runs, and say so. Judges read true values.
"""
import copy
import sys

import _circulant_plays as small
import nunatak_cores_inputs as base
from _circulant_parts import World as SmallNet
from nunatak_cores_inputs import *

S, M1, M2 = [0, 1, 2], b"one", b"two"
apply = lambda A, v: intt(mat(A, ntt(v % Q)))
fewer = lambda seeds: {U: k for U, k in seeds.items() if 4 in U}


class Falls(Engine):
    def join(n, rid, j, w):
        for x, it in w["new"].items():
            if it["at"][0] == "block" and "blocks over all sets" in n.drop: n.items.setdefault(x, dict(at=it["at"], xi=value(fewer(n.seeds[w["su"]]), it["pts"].shape, "item", x), u={}))
        super().join(rid, j, w)
    def key(n, name, p, *more):
        tags, points, *shared = super().key(name, p, *more)
        return (tags[:1] * p["N"], points, *(x[:1] * p["N"] for x in shared)) if "own tag keys" in n.drop else (tags, points, *shared)


class Member(Holder):
    """A holder that can fall. past holds what it has erased."""
    def __init__(s, *a): super().__init__(*a); s.past, s.unlucky = dict(entry={}, ready={}, live={}, items={}), False
    def fall(s): s.corrupt = True; assert s.net.most is None or sum(x.corrupt for x in s.net.party.values()) <= s.net.most
    def again(s, g, k, kid, msg):
        """The adversary puts a fallen signer back at the start of an attempt, on a message of its choice."""
        assert s.corrupt; a = s.atts[g, k] = copy.deepcopy(s.past["ready"][g, k]); s.approve(kid, msg)
        for x in a["todo"]: s.items[x] = dict(copy.deepcopy(s.past["items"][x]), state=("bound", (g, k)))
    def point(s, su, shape, *label):
        if label[0] != "item" or label[1][2] >= s.p["stages"] or s.forms("blocks over all sets"): return super().point(su, shape, *label)
        phi = lambda U: int(np.prod([(i - s.name) * inv(i + 1) % Q for i in U], dtype=object)) % Q
        return sum(draw(Q, shape, k, *label) * phi(U) % Q for U, k in fewer(s.setups[su]["seeds"]).items()) % Q + np.zeros(shape, np.int64)
    @step("g")
    def enter(s, g):
        """The step of the base, with two rules that can be dropped: masks from a seed of this attempt, and the cut to cells."""
        want = {x: it for x, it in s.work["new"].items() if it["at"][0] == "nonce"} if s.work else {}
        w = s.in_batch(0, lambda: s.net.on(s.work["rid"]) and g.keys() == want.keys() and all(g[x].shape == it["pts"].shape and ((0 <= g[x]) & (g[x] < 8)).all() for x, it in want.items()))
        for x, it in want.items(): it["g"] = g[x]
        w["g"], key, out = g, s.keys[w["kid"]], []
        w["pts"] = [(s.whole(w, a["nonce"], "pts", L) % Q, s.whole(w, a["blocks"], "pts", K) % Q) for a in w["atts"]]
        if s.name not in w["S"]: return []
        pairs, w["m"], u2, own = s.runs[s.setups[w["su"]]["run"]], [], [], weight(s.name, w["S"])
        for k, a in enumerate(w["atts"]):
            (xi, xi2), u = w["pts"][k], s.whole(w, a["nonce"], "u", L)
            fixed = apply(key["A"], (xi * own - u + (s.whole(w, a["nonce"], "g", L) - 8 * G if s.name == w["S"][0] else 0)) % Q * inv(8)) - xi2 * own % Q * inv(16)
            fixed = (fixed + sum(draw(Q, (K, 256), pairs[l], "cells", w["rid"], k, sorted((s.name, l))) * (1 if s.name < l else -1) for l in w["S"] if l != s.name)) % Q
            while True:
                m = draw(9, (L + K, 256), H("masks", s.fresh(48), key["own"], s.name, w["rid"], k) if s.forms("masks of this attempt") else H("masks", key["own"], s.name)) - 4
                dither, d = draw(16, (K, 256), s.fresh()), (fixed - apply(key["A"], m[:L]) + m[L:]) % Q
                fit = (Q - 1 - d) * 16 % Q
                if s.unlucky and (fit < 16).any(): dither = np.where(fit < 16, fit, dither)      # luck: a dither that makes the term void
                if not s.unlucky or (fit < 16).any(): break
            d = (d + dither * inv(16)) % Q; w["m"].append(m[:L]); u2.append(dither)
            s.past["entry"][w["rid"], k] = dict(m=m[:L], m2=m[L:], u=u, dither=dither, d=d)
            out.append(None if (d == Q - 1).any() else d // CELL if s.forms("cells") else d)
        s.net.batch(w["rid"])["u2"][s.name], w["void"] = u2, [x is None for x in out]
        return out
    def verdict(s, word):
        g = super().verdict(word=word)
        for at, a in s.atts.items():
            if at[0] == g: s.past["ready"][at], s.past["live"][at] = copy.deepcopy(a), a; s.past["items"].update({x: copy.deepcopy(s.items[x]) for x in a["todo"]})
        return g
    @step("g", "k")
    def start(s, g, k):
        s.base((g, k) in s.atts and s.named in s.approvals and s.named[0] == s.atts[g, k]["kid"]); a, key = s.at(g, k, "ready")
        a.update(at="sent", last="top", msg=s.named[1], d=H("view", g, k, s.named[1] if s.forms("message in the digest") else b"")); return a["top"] ^ s.pad(a, 16, (K, 256), "top")


base.Holder = Member


class Game(World):
    def __init__(w, seed, drop=(), corrupt=(), most=2):
        net = Falls(seed, drop); net.most = most; super().__init__(net, profile(5, 2, 3, 5, 3, "whole"), corrupt); w.sent = {}
    def fall(w, *who): [w.x[j].fall() for j in who]
    def begin(w, atts):
        """A batch up to the messages of the signers, which the coordinator keeps."""
        salts = [x.draw_salt(kid=w.kid) for x in w.x]; rids = [x.join(prep=list(range(5)), S=S, atts=atts, salts=salts) for x in w.x]
        if None in rids: return None
        rid, arcs = rids[0], w.net.arcs(rids[0]); w.tape.update(arcs); w.sent[rid] = {x.name: x.enter(g=arcs) for x in w.x}; return rid
    def cells(w, rid, k, among=S):
        cut = lambda d: d // CELL if d.max() >= 1 << R else d      # the coordinator cuts a whole term itself
        return (sum(cut(w.sent[rid][j][k]) for j in among) + (1 << (R - 5)) + len(S) // 2 + 2 >> (R - R2)) % (1 << R2)
    def passed(w, rid, J, voids, g):
        if None in g: return None
        w.info[g[0]] = dict(rid=rid, S=S, su=w.su, J=[j << (R - R2) for j in J], atts=w.net.batch(rid)["w"]["atts"], ready=[k for k, v in enumerate(voids) if not v]); return g[0]
    def finish(w, rid):
        count = len(w.sent[rid][0]); voids = [any(w.sent[rid][j][k] is None for j in S) for k in range(count)]
        J = [np.zeros((K, 256), np.int64) if v else w.cells(rid, k) for k, v in enumerate(voids)]
        [x.terms(J=J, voids=voids) for x in w.x]; return w.passed(rid, J, voids, [x.verdict(word="pass") for x in w.x])
    def made(w, atts): return w.finish(w.begin(atts))
    def attempt(w, g, k, tops={}, **how):
        """tops holds messages for Top that were sent before."""
        for j, m in tops.items(): w.x[j].start = lambda g, k, m=m: m
        try: return super().attempt(g, k, **how)
        finally: [delattr(w.x[j], "start") for j in tops]
    def drive(w, j, g, k, replies):
        """One signer sends Top, and after each of these replies its next term."""
        x = w.x[j]; out = [x.start(g=g, k=k)]
        for r in replies: x.reply(g=g, k=k, value=r); out.append(x.go(g=g, k=k))
        return out
    def challenge(w, g, k, top, msg): return sample_in_ball(challenge(message_rep(w.pk, msg), (top + (w.info[g]["J"][k] >> (R - 4))) % 16))

    # The adversary's sums, once all signers but 0 have fallen.
    def shown(w, g, k): assert all(w.x[j].corrupt for j in S[1:]); return [w.x[j].past["entry"][w.info[g]["rid"], k] for j in S[1:]]
    def rest(w, g, k):
        """16 times the sum of the terms less all known parts: 2 A xi - xi' + 16 (m' - A m - e) - 2 A u + u', with the values of signer 0."""
        mine, e = w.sent[w.info[g]["rid"]][0][k], w.shown(g, k)
        total = (mine if mine.max() >= 1 << R else mine * CELL) + sum(x["d"] - x["m2"] for x in e)
        return (16 * total - sum(x["dither"] for x in e) + 2 * apply(w.A, sum(8 * x["m"] + x["u"] for x in e) - w.arc(g, k) + 8 * G)) % Q
    def dither(w, g, k, top, low):
        """The dither of signer 0, from the true top and the true low part."""
        J = w.info[g]["J"][k]; return (top + (low + 16 * CELL * J) % Q + (J >> (R - 4)) - sum(x["dither"] for x in w.shown(g, k))) % 16
    def sample(w, g, k, block, v):
        """The nonce of this attempt has opened in the run v. Gives rest plus block less all that psi, g and t give: 16 c s2 + 16 (m' - A m - e) + u', if block is xi'."""
        u = (v["p1"] + w.arc(g, k) - sum(x["u"] for x in w.shown(g, k))) % 8
        return (w.rest(g, k) + block - 2 * apply(w.A, v["p1"] - u) + 16 * times(v["c"], ntt(w.net.t))) % Q
    def left(w, v):
        """The release less the values of the fallen, and what cells, openings and release give together."""
        mine = v["end"] - sum(8 * x["m"] + x["u"] for x in w.shown(v["g"], v["k"]))
        return mine, centre(w.rest(v["g"], v["k"]) - 2 * apply(w.A, v["p1"] - mine) + 16 * times(v["c"], ntt(w.net.t)) + v["p2"])
    def forges(w, cs2, c):
        """From a claimed product c s2 to s2, to s1 and to a signature on a message that nobody approved."""
        hat = quotient(cs2 % Q, c); s2 = None if hat is None else centre(intt(hat))
        if s2 is None or np.abs(s2).max() > 4: return False
        r = ntt(w.net.t - s2); s1 = centre(intt(np.array([solve([np.concatenate([w.A[:, :, i], r[:, i:i + 1]], 1)]) for i in range(256)]).T))
        return w.signs(s1, s2)
    def signs(w, s1, s2):
        if max(np.abs(s1).max(), np.abs(s2).max()) > 4: return False
        t0, mu = ntt(power2round(w.net.t)[1]), message_rep(w.pk, b"forged")
        while True:
            y = w.net.rng.integers(-G1 + 1, G1 + 1, (L, 256)); v = apply(w.A, y); w1 = high_bits(v); ct = challenge(mu, w1); c = sample_in_ball(ct)
            z, u = y + centre(times(c, ntt(s1))), (v - times(c, ntt(s2))) % Q; h = (high_bits((u + times(c, t0)) % Q) != w1).astype(int)
            if np.abs(z).max() < G1 - BETA and np.abs(centre(u - G * w1)).max() < G2 - BETA and h.sum() <= OMEGA: return verifies(w.pk, sig_encode(ct, z, h), b"forged")

    # Judges.
    def top(w, g, k): return w.net.batch(w.info[g]["rid"])["out"][k]["W"]
    def near(w, V, c):
        """The share of places at which V is 16 c s2 up to the low parts, noise and dithers of two attempts."""
        return float((np.abs(centre(V - 16 * times(c % Q, ntt(w.net.s2)))) < 16 * (CELL + 9)).mean())
    def own(w, g, k): return w.x[0].past["entry"][w.info[g]["rid"], k]
    def small(w, g, k): x = w.own(g, k); return 16 * x["m2"] + x["dither"] - 16 * (x["d"] % CELL)
    def unmasked(w, g, k, V): return (V + 16 * apply(w.A, w.own(g, k)["m"])) % Q
    def first(w, g, ready, tops=lambda k: {}):
        """True if one of these attempts gives a valid signature."""
        return any(w.signature(w.attempt(g, k, tops(k))) is not None for k in ready)


def split(seed, side, drop=()):
    """Signer 0 takes M1, and signers 1 and 2 take M2, on 20 attempts. Then one side falls. Gives the count of attempts, the share of places where the sum of the messages is the top before the fall, the counts of attempts whose top shows after it on the message of the side that stays and on the other one, whether the first of these messages gets a signature, and the count of releases in eight attempts in which the fallen side takes the digest of the first message and the challenge of the other."""
    w = Game(seed, drop); g = w.made(w.fresh(20)); ready, xor_ = w.info[g]["ready"], np.bitwise_xor.reduce
    w.approve([0], M1); w.approve([1, 2], M2); tops = {k: {j: w.x[j].start(g=g, k=k) for j in S} for k in ready}
    before = np.mean([xor_(list(tops[k].values())) == w.top(g, k) for k in ready])
    w.fall(*side); stay = [j for j in S if j not in side]; kept, other = (M1, M2) if 0 in stay else (M2, M1)
    def closes(msg, k):
        for j in side: w.x[j].again(g, k, w.kid, msg)
        return (xor_([tops[k][j] for j in stay] + [w.x[j].start(g=g, k=k) for j in side]) == w.top(g, k)).all()
    counts = [sum(closes(m, k) for k in ready) for m in (kept, other)]
    def go(k): [w.x[j].again(g, k, w.kid, kept) for j in side]; return {j: tops[k][j] for j in stay}
    def mixed(k):
        sent = go(k)
        for j in side: sent[j] = w.x[j].start(g=g, k=k); w.x[j].atts[g, k]["msg"] = other
        return w.attempt(g, k, sent)["end"] is not None
    return len(ready), float(before), int(counts[0]), int(counts[1]), w.first(g, ready[:-8], go), sum(mixed(k) for k in ready[-8:])


def after_cells(seed, drop=()):
    """Signers 1 and 2 fall after their cells. The adversary takes their values off the sum of the terms, and also the pieces of the blocks that their seeds give.
    Gives the share of places where no part of a block is left in this sum, a forgery from the first opening, and a signature on the approved message."""
    w = Game(seed, drop); rid = w.begin(w.fresh(12)); w.fall(1, 2); g = w.finish(rid); w.approve(S, M1)
    seeds = {U: k for j in (1, 2) for U, k in w.x[j].setups[w.su]["seeds"].items()}; seeds = fewer(seeds) if "blocks over all sets" in drop else seeds      # the family of sets is public
    k = w.info[g]["ready"][0]; names = w.info[g]["atts"][k]["blocks"]; guess = np.concatenate([value(seeds, (K // 3, 256), "item", x) for x in names])
    bare = w.unmasked(g, k, w.rest(g, k) + guess) == (2 * apply(w.A, w.net.whole(w.info[g]["atts"][k]["nonce"], L) - w.own(g, k)["u"]) + w.small(g, k)) % Q
    v = w.attempt(g, k, lie=passing, stop=lambda at, v: at not in names); w.x[0].close(g=g, k=k)
    return float(bare.mean()), w.forges((guess - v["p2"]) % Q * inv(16), v["c"]), w.first(g, w.info[g]["ready"][1:])


def after_release(seed, corrupt=()):
    """After a signature signers 1 and 2 fall, or they were corrupt from the start. Gives whether the sum less their values is 8 m + u of signer 0, whether the equation that joins cells, openings and release leaves only its noise, dither and low part, and a forgery after one more fall."""
    w = Game(seed, (), corrupt, None); w.approve(S, M1); w.fall(*corrupt)
    v = next(v for _ in range(9) for g in [w.made(w.fresh(8))] for k in w.info[g]["ready"] for v in [w.attempt(g, k)] if w.signature(v))
    w.fall(1, 2); (mine, left), true = w.left(v), w.own(v["g"], v["k"])
    points = lambda who: centre(intt(read({j: w.x[j].keys[w.kid]["s"] for j in who})))
    two = points((1, 2)); w.fall(3); three_ = points((1, 2, 3))
    return (mine == 8 * true["m"] + true["u"]).all(), (left == w.small(v["g"], v["k"])).all(), w.signs(two[:L], two[L:]), w.signs(three_[:L], three_[L:])


def changed(seed, flip, drop=(), fall=True, luck=False, short=0):
    """Holder 5 is corrupt. The others are told a list of dealer 3, a helper, with some bits of both numbers turned, and dealer 3 its own list. Gives whether the batch passes, and what its attempt shows.
    short is taken off the upper range of all parties."""
    n = SmallNet(seed, drop); g = small.Group(n, small.profile(), (5,))
    for x in g.p.values(): x.ranges = [[(up - short, down) for up, down in r] for r in x.ranges]
    rid = g.name([None]); G_ = g.G = n.box.joined[rid][1]
    for col in (2, 7) if luck else ():      # luck: the larger preimage of each number is an odd multiple of 2^18, the start of a cell of the adder, and the smaller one ends the cell below
        at = G_["groups"][0]["source"][col]; piece = next(iter(n.one(n.seeds[1, 2], *at).c))
        n.num[piece] = (n.num[piece] + 1023 * 256 * (2 * int(n.rng.integers(16)) + 1) - n.val(g.p[3].known(at))) % Q
    first = g.all("lists", rid=rid); mine = sorted(first[3]["lists"])
    given = {at: v for m in first.values() for at, v in m["lists"].items()}
    lists = lambda turned: [[given[a, col] ^ (flip if (a, col) in turned else 0) for col in range(len(x["mask"]))] for a, x in enumerate(G_["groups"])]
    terms = {j: n.show(x.terms(rid=rid, lists=lists(() if j == 3 else mine), sums={})) for j, x in g.p.items()}
    g.J = {p: (sum(n.val(terms[j][a, i]) // small.CELL for j in G_["S"]) + (1 << small.R - 5) + 1) % (1 << small.R) for a, lanes in enumerate(G_["wires"]) for i, (p, _, _) in enumerate(lanes)}
    g.all("close", rid=rid, J=g.J)
    if fall: x = g.p[3]; x.corrupt = True; n.honest.remove(3); n.tell(*x.seeds.values(), *x.pairs.values()); n.show(x.s2)
    ok = bool(g.all("verdict", rid=rid))
    if ok: g.sign(rid)
    return ok, n.seen | ({"key"} if n.fixes() else set())


def took_false(seed, drop=()):
    """All signers are told false low parts that pass. Signer 0 takes false and falls. Gives whether the sums toward it fit the true values and the told ones, and whether its key carries false values past the two others."""
    w = Game(seed, drop); w.approve(S, M1); g = w.made(w.fresh(1)); v = w.attempt(g, 0, lie=passing, stop=lambda at, v: at == "sums")
    took = w.x[0].sums(g=g, k=0, one=v["sums"][0][0], two=v["sums"][0][1]); w.close(g); w.fall(0)
    a, key = w.x[0].past["live"][g, 0], w.x[0].keys[w.kid]; got = (v["sums"][0][0] + a["mine"][0] + a["th"]) % Q
    told = lambda v: np.concatenate([v["told"][x] for x in w.info[v["g"]]["atts"][v["k"]]["nonce"] + w.info[v["g"]]["atts"][v["k"]]["blocks"]])
    fits = [bool((got == inner(key["K"], ntt(x))).all()) for x in (np.concatenate([v["p1"], v["p2"]]), told(v))]
    def shifted(at, true, v):
        if at != "sums": return passing(at, true, v)
        move = inner(key["K"], ntt(told(v) - np.concatenate([v["p1"], v["p2"]]))); return {j: ((one + move) % Q, two) for j, (one, two) in true.items()}
    won = sum(bool(w.false_release(w.attempt(w.made(w.fresh(1)), 0, lie=shifted))) for _ in range(6))
    return took is None and fits[0], fits[1], won


def late(seed, drop=()):
    """Signer 2 is not asked for Top. The others take a guess as the top and spend all blocks on it. A second batch carries the nonce, which opens there. Then signers 2 and 1 fall.
    Gives whether top and blocks close, whether signer 0 sends anything more for the first attempt, the share of near places and a forgery from the difference of both attempts, and the share from the first attempt and psi, also after a judge has taken off A m."""
    w = Game(seed, drop); w.approve(S, M1); g = w.made(w.fresh(1)); a, J = w.info[g]["atts"][0], w.info[g]["J"][0]
    guess = w.net.rng.integers(0, 16, (K, 256)); replies = [guess] + [(8 * G - 16 * CELL * J[2 * i:2 * i + 2]) % Q for i in range(2)]
    sent = {j: w.drive(j, g, 0, replies) for j in (0, 1)}
    h = w.made([dict(blocks=[None] * 3, nonce=a["nonce"])]); v = w.attempt(h, 0, lie=passing, stop=lambda at, v: at == "sums")
    w.fall(2, 1); w.x[2].again(g, 0, w.kid, M1); sent[2] = w.drive(2, g, 0, replies)
    top, low = np.bitwise_xor.reduce([sent[j][0] for j in S]), np.concatenate([sum(sent[j][i] for j in S) % Q for i in (1, 2, 3)])
    more = [w.x[0].reply(g=g, k=0, value=(8 * G - 16 * CELL * J[4:]) % Q), w.x[0].go(g=g, k=0), w.x[0].release(g=g, k=0)]
    old = w.challenge(g, 0, guess, M1); c, one, V = v["c"] - old, w.sample(g, 0, low, v), (w.rest(g, 0) + low - w.rest(h, 0) - v["p2"]) % Q
    shut = (top == w.top(g, 0)).all() and (low == (w.net.whole(a["blocks"], K) - 16 * times(old, ntt(w.net.s2))) % Q).all() and a["nonce"][0] in v["true"]
    cs2 = centre(V - w.dither(g, 0, top, low) + w.dither(h, 0, v["true"]["top"], v["p2"])) + 8 >> 4
    return bool(shut), more != [None] * 3, w.near(V, c), w.forges(cs2, c), w.near(one, c), w.near(w.unmasked(g, 0, one), c)


def kept_void(seed, when):
    """Luck: the term of signer 2 is void in each of ten attempts. The others are told no void. Signer 2 falls after the replies, before them, or never. Gives the count of honest parties that pass, of releases, of valid signatures, and of releases that leave only the noise, dither and low part of signer 0 once signer 1 has fallen too."""
    w = Game(seed); w.approve(S, M1); w.x[2].unlucky = True; rid = w.begin(w.fresh(10)); assert all(m is None for m in w.sent[rid][2])
    if when == "before": w.fall(2); w.sent[rid][2] = [np.minimum(w.x[2].past["entry"][rid, k]["d"], Q - 2) // CELL for k in range(10)]
    J = [w.cells(rid, k, S if when == "before" else [0, 1]) for k in range(10)]
    for x in w.x: x.terms(J=J, voids=[x.name == 2 and not x.corrupt] * 10) if x.name != 2 or not x.corrupt else (x.work.update(void=[False] * 10), x.terms(J=J, voids=[False] * 10))
    if when == "after": w.fall(2); w.x[2].work["voids"] = [False] * 10; w.net.batch(rid)["views"][2] = w.net.batch(rid)["views"][0]
    got = [x.verdict(word="pass") for x in w.x]; g, passes = w.passed(rid, J, [False] * 10, got), sum(y is not None and not x.corrupt for x, y in zip(w.x, got))
    runs = [v for v in (w.attempt(g, k) for k in range(10 if g else 0)) if v["end"] is not None]; w.fall(1)
    return passes, len(runs), sum(w.signature(v) is not None for v in runs), sum((w.left(v)[1] == w.small(g, v["k"])).all() for v in runs)


def failed(seed, drop=()):
    """A second batch carries the blocks of a ready attempt beside a new nonce and is spoiled. Signers 1 and 2 fall. A third batch carries the nonce of this attempt, which opens there.
    Gives whether it opens, and the shares and the forgery as in late."""
    w = Game(seed, drop); w.approve(S, M1); g = w.made(w.fresh(1)); a = w.info[g]["atts"][0]
    shown = w.batch(S, [dict(blocks=a["blocks"], nonce=[None])], spoil=True); block = np.concatenate([shown[x] for x in a["blocks"]])
    w.fall(1, 2); h = w.made([dict(blocks=[None] * 3, nonce=a["nonce"])]); v = w.attempt(h, 0, lie=passing, stop=lambda at, v: at == "sums")
    one, V = w.sample(g, 0, block, v), (w.rest(g, 0) + block - w.rest(h, 0) - v["p2"]) % Q
    return a["nonce"][0] in v["true"], w.near(V, v["c"]), w.forges(centre(V + w.dither(h, 0, v["true"]["top"], v["p2"])) >> 4, v["c"]), w.near(one, v["c"]), w.near(w.unmasked(g, 0, one), v["c"])


bad = []
def check(text, ok): print("ok  " if ok else "FAIL", text, flush=True); bad.extend([text] * (not ok))
yes = lambda runs, i: sum(bool(r[i]) for r in runs)
span = lambda runs, i: "%.3f to %.3f" % (min(r[i] for r in runs), max(r[i] for r in runs))

a, b = ([split(i, side, drop) for i, side in enumerate(((1, 2), (0,)))] for drop in ((), ("message in the digest",)))
check("1, split M', look, then corrupt one side (two signers, or one): before the fall the sum meets the top at a share %s of the places, where chance gives 0.062; after it the sum closes in %d of %d attempts on the message of the side that stays and in %d on the other; this message gets a signature in %d of 2 runs, and %d of 16 attempts release in which the fallen take the challenge of the other one"
      % (span(a, 1), *(sum(r[i] for r in a) for i in (2, 0, 3)), yes(a, 4), sum(r[5] for r in a)), all(r[1] < 0.07 and r[3] == 0 and r[2] == r[0] and r[4] and not r[5] for r in a))
check("  control, the digest leaves out M': the sum meets the top before the fall at a share %s, and closes on the other message in %d of %d" % (span(b, 1), *(sum(r[i] for r in b) for i in (3, 0))), all(r[1] == 1 for r in b))
a, b = ([after_cells(i, drop) for i in range(2)] for drop in ((), ("blocks over all sets",)))
check("2, corrupt two signers after their cells: their terms, masks and seeds take the block out of the sum of the terms at a share %s of the places, and the first opening gives a forgery in %d of 2 runs; a later attempt signs in %d" % (span(a, 0), yes(a, 1), yes(a, 2)), all(r[0] < 0.01 and not r[1] and r[2] for r in a))
check("  control, blocks sum over the sets that hold holder 4 only: %s, and a forgery in %d of 2" % (span(b, 0), yes(b, 1)), all(r[0] == 1 and r[1] for r in b))
a, b = ([after_release(i, c) for i in range(2)] for c in ((), (1, 2)))
check("3, corrupt all signers but one after a release: the sum less their values is 8 m + u of the survivor in %d of 2 runs, and in %d of 2 if they are corrupt from the start; cells, openings and release together leave 16 m' + u' - 16 e of the survivor in %d of 4; the two stores alone give a forgery in %d of 4"
      % (yes(a, 0), yes(b, 0), yes(a + b, 1), yes(a + b, 2)), all(r[0] and r[1] and not r[2] for r in a + b))
check("  control, outside the model: a third store gives a forgery in %d of 4" % yes(a + b, 3), all(r[3] for r in a + b))
a, b, c = ([changed(i, 1 << 22, drop, fall) for i in range(40)] for drop, fall in (((), True), (("tie weights",), True), (("tie weights",), False)))
check("4, change the list of an honest dealer, then corrupt it: with the top bit of both its numbers turned the ties are false, and %d of 40 batches pass" % yes(a, 0), not yes(a, 0))
count = lambda runs, what: sum(what in r[1] for r in runs)
check("  control, one weight for both ties: %d of 40 pass after the fall, %d of them release a false lift, and %d pass with no fall" % (yes(b, 0), count(b, "false lift"), yes(c, 0)), count(b, "false lift") > 0 == yes(c, 0))
a, b, c, d = ([changed(i, flip, (), fall, True, short) for i in range(runs)] for runs, flip, fall, short in ((300, 2 ** 19 - 1, True, 0), (20, 2 ** 19 - 1, False, 0), (300, 2 ** 19 - 1, True, Q >> 5), (300, 0, True, Q >> 5)))
check("  with luck, a turn to the other preimages, which keeps the ties true and moves both indices: %d of 300 pass after the fall, with %d releases, %d false lifts and %d sums on the key, and %d of 20 pass with no fall"
      % (yes(a, 0), count(a, "released"), count(a, "false lift"), count(a, "key"), yes(b, 0)), yes(a, 0) == 300 and count(a, "released") > 0 == count(a, "false lift") + count(a, "key") + yes(b, 0))
check("  control, the upper range one cell short: %d false lifts in 300, and %d with no turn" % (count(c, "false lift"), count(d, "false lift")), count(c, "false lift") > count(d, "false lift"))
a, b = ([took_false(i, drop) for i in range(2)] for drop in ((), ("own tag keys",)))
check("5, corrupt v after it took false: the sum toward it fits the true values in %d of 2 runs and the told ones in %d; with its key %d of 12 later attempts release on values that fail Test" % (yes(a, 0), yes(a, 1), sum(r[2] for r in a)), all(r[0] and not r[1] and not r[2] for r in a))
check("  control, one tag key for all signers: %d of 12" % sum(r[2] for r in b), all(r[2] for r in b))
MASKS = ((), ("masks of this attempt",), ("masks of this attempt", "cells"), ("cells",))
a, b, c, d = ([late(i, drop) for i in range(3)] for drop in MASKS)
check("6, hold back one Top, carry the nonce, open it, then corrupt the last signer and one more: the top closes late in %d of 3 runs, with all blocks that were spent on the guess; the survivor sends more in %d; terms, blocks and psi leave a value that lies near 16 (c' - c) s2 at a share %s of the places, where chance gives 0.016, and at %s once a judge takes off A m of the survivor; the difference of both attempts lies near at %s, and gives a forgery in %d"
      % (yes(a, 0), yes(a, 1), span(a, 4), span(a, 5), span(a, 2), yes(a, 3)), all(r[0] and not r[1] and max(r[2], r[4]) < 0.03 and r[5] == 1 and not r[3] for r in a))
check("  control, one seed for the masks of all attempts: the difference lies near at %s, a forgery in %d of 3; also with whole terms in place of cells: a forgery in %d of 3; whole terms alone: %s, %d of 3"
      % (span(b, 2), yes(b, 3), yes(c, 3), span(d, 2), yes(d, 3)), all(r[2] == 1 for r in b) and yes(c, 3) > 0 == yes(d, 3))
a, b, c = (kept_void(0, when) for when in ("after", "before", "never"))
check("7, with luck for the voids, keep the void of an honest signer from the others, then corrupt it: after the fall %d of 4 honest parties pass, and %d of 10 attempts release, with %d valid signatures, since J lacks its cells; with the fall before the reply %d release, with %d; after one more fall %d of these %d releases leave only 16 m' + u' - 16 e of the survivor"
      % (*a[:3], *b[1:3], a[3] + b[3], a[1] + b[1]), a[0] == b[0] == 4 and a[1] > 0 == a[2] and b[2] > 0 and a[3] + b[3] == a[1] + b[1])
check("  control, no fall: %d of 5 pass" % c[0], c[0] == 0)
a, b, c, d = ([failed(i, drop) for i in range(3)] for drop in MASKS)
check("8, carry the blocks, fail the batch, then corrupt two signers of the old attempt: its nonce opens later in %d of 3 runs; terms, shown blocks, the masks of the two and psi leave a value that lies near 16 c s2 at a share %s of the places, and at %s once a judge takes off A m of the survivor; the difference of both attempts lies near at %s, and gives a forgery in %d"
      % (yes(a, 0), span(a, 3), span(a, 4), span(a, 1), yes(a, 2)), all(r[0] and max(r[1], r[3]) < 0.03 and r[4] == 1 and not r[2] for r in a))
check("  control, one seed for the masks of all attempts: the difference lies near at %s, a forgery in %d of 3; also with whole terms in place of cells: a forgery in %d of 3; whole terms alone: %s, %d of 3"
      % (span(b, 1), yes(b, 2), yes(c, 2), span(d, 1), yes(d, 2)), all(r[1] == 1 for r in b) and yes(c, 2) > 0 == yes(d, 2))
sys.exit(bool(bad))
