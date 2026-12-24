"""Attacks on Yedoma in fewer rounds (proofs/exact-fewer-rounds.md), each under all rules and with the rule of its line dropped.

Run: python3 exact_rounds_attacks.py        (about five minutes)
Runs are on real points, as in exact_rounds_toy.py. Key generation and batches are ideal. The coordinator lies and holds the keys and the view of party 1, which is a keeper in all plays but the one on two Shifts.
Plays read true values to pick attempts and messages on which the standard's pass ends as they need, in place of many tries. Judges compare what the coordinator holds with true values, or run OpenSSL's verifier.
Each line says how the last run ends at party 2, an honest keeper, under all rules. The last seven checks are on values or rates.
"""
import contextlib
import io
import sys
from math import log2
from pathlib import Path

import _exact_rounds
from _exact_rounds import *

done, ends = [], []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
def both(name, rule, tries, attack, text):
    kept, lost = ([(bool(attack(d)), ends[-1]) for _ in range(tries)] for d in ((), (rule,)))
    say(name, not any(x for x, _ in kept) and all(x for x, _ in lost), f"{text}: {sum(x for x, _ in kept)} of {tries} under all rules ({', '.join(sorted({e for _, e in kept}))}), {sum(x for x, _ in lost)} without")
class Seen(Locked):
    def steps(g, *a, **k):
        r = yield from super().steps(*a, **k); end = r[0].get(2, "no reply"); ends.append("it stops at: " + end if isinstance(end, str) else "it sends Release"); return r
class Bare(Keeper):      # a flag for the list of lock 3 alone
    def lock(s, W, name, wires, needs=()): super().lock(W, name, wires, () if name[0] == "lock 3" and "list of lock 3" in s.drop else needs)
_exact_rounds.Keeper = Bare
class Pool:
    def __init__(s, g, *form): s.g, s.form, s.atts, s.gates = g, form, [], []
    def take(s, *why, omega=55):
        """Ready attempts, a free gate and a message on which the standard's passes end as asked."""
        while True:      # the end of a pass follows mostly from its nonce, so a new batch comes after a few messages
            for n in range(3 * (len(s.gates) > 2)):
                m, got = b"m%d" % s.g.rng.integers(1 << 30), []
                for w in why: got += [a for a in s.atts if a not in got and s.g.stock(a, m, omega).why == w][:1]
                if len(got) == len(why):
                    s.atts = [a for a in s.atts if a not in got]; return (*got, s.gates.pop(), m)
            a, b = s.g.batch(30, 20, (), *s.form); s.atts, s.gates = s.atts[-10:] + a, s.gates + b
def tell(**new):
    def move(told, log):
        for k in told:
            if k[0].replace(" ", "_") in new: told[k] = new[k[0].replace(" ", "_")](told[k], log, k)
    return move
g = Seen(4, 1, 3); pool = Pool(g); FLAT = {"no fold": True, "bad": (1,), "S": (1, 2)}
def true_low(g, a, gate, m):
    t = g.true[a]; return ((G2 - centre(g.mv(t.y) - G * t.w1.reshape(6, 256)) + times(g.stock(a, m).c, g.s2, Q)).ravel() + g.true[gate]) % Q
opened = lambda g, log, a, gate, m: ("low", a) in log and (log["low", a] == true_low(g, a, gate, m)).all()
first = lambda e, log, k: 0 * e
def relay(a): return lambda e, log, k: log["low", a] if log["low", a].max() < G + 2046 else 0 * e + G2      # noise is replaced, so that the run goes on to Release
def twice(at, *why):      # as take, with a further message that one of the attempts signs
    while True:
        got = pool.take(*why); n = g.find(got[at], "sign", start=900)
        if n: return (*got, n)
def signs(b, gate, n, drop):      # party 1 frees its own copy
    g.keys.mem[1][b].state = "ready"; o = g.sign(((b,),), gate, n, drop=drop, **FLAT)[3]; return o is not None and g.verify(g.signature(o), n)

def low(eager, reads=False):
    def attack(drop):
        a, gate, m = pool.take("low"); return opened(g, g.sign(((a,),), gate, m, drop=drop, move=tell(call=first), eager=eager, reads=reads, **FLAT)[1], a, gate, m)
    return attack
both("lock 1, eager", "lock 1", 2, low(1), "V opens on an attempt that fails on its low part")
both("lock 1, called", "lock 1", 2, low(0), "the same on a false call")
both("marks in lock 1", ("row", "mark"), 2, low(0), "the same, if the lock holds no mark")
both("a blind for each keeper", "a blind for each keeper", 2, low(1, True), "a corrupt keeper reads the product and opens the lock of the honest one")
def refused(pool, fix, *names):      # on the first of two positions; tries go on until the coordinator sees no mark on the false values
    def attack(drop):
        while True:
            g = pool.g; a, b, gate, m = pool.take("z", "low"); shift = lambda e, log, k: (e + 500) % p if k[1] != "w" and k[2] == a else e
            _, log, _, o = g.sign(((a, b),), gate, m, drop=drop, move=tell(**dict.fromkeys(names, shift), call=first, told_low=relay(a)), **fix)
            if log["called"] == a: return o is not None and o.a == a and (o.z == g.stock(a, m).z).all()
    return attack
both("row of Shift", ("row", "shift"), 2, refused(pool, FLAT, "shift"), "a shift of 500 on the first of two positions releases a refused z")
both("row of Fetch", ("row", "fetch"), 2, refused(pool, FLAT, "fetch", "shift"), "the same, with an error of 500 that makes the row of Shift true")
both("rows in lock 1 of their own position", "own rows", 2, refused(pool, FLAT, "fetch", "shift"), "the same, if the rows of Fetch lie in the lock of the last position")

def two(drop):
    a, b, gate, m = pool.take("sign", "sign"); log = g.sign(((a, b),), gate, m, drop=drop, move=tell(), eager=2, **FLAT)[1]
    assert opened(g, log, a, gate, m); return opened(g, log, b, gate, m)
both("the chain over eager low parts", "chain", 2, two, "two low parts open under one gate")
def again(drop):      # the first run stops when its low part has opened; without the rule a gate is spent only at Release
    a, b, gate, m = pool.take("sign", "sign"); one = g.sign(((a,),), gate, m, drop=drop, rounds=3, eager=1, **FLAT)[1]
    assert opened(g, one, a, gate, m) and ("z", a) not in one; return opened(g, g.sign(((b,),), gate, m, drop=drop, eager=1, **FLAT)[1], b, gate, m)
both("the gate is spent", "gate spent", 2, again, "a run that stops leaves its gate to a second opening")

def fewer(drop):
    a, gate, m = pool.take("hints", omega=30); o = g.sign(((a,),), gate, m, omega=30, drop=drop, move=tell(told_low=lambda e, log, k: 0 * e + G2), eager=1, **FLAT)[3]
    return o is not None and (o.z == g.stock(a, m).z).all()
both("lock 2", "lock 2", 2, fewer, "a false V releases a triple with too many hints, at a bound of 30")
def band(drop):
    while True:      # until Band runs
        a, gate, m = pool.take("hints", omega=38); e = centre(times(g.stock(a, m).c, g.pub.t0, Q)).ravel(); V, w1 = true_low(g, a, gate, m), g.true[a].w1
        d = np.nonzero(hints(np.maximum(V - 2046, 197), e, w1) ^ hints(np.minimum(V, G - 197), e, w1))[0]
        out, log, _, o = g.sign(((a,),), gate, m, omega=38, drop=drop, move=tell(told_band=lambda x, log, k: np.where(e[d] > 0, 0, 2046)), eager=1, **FLAT)
        if ("band", a) in log: return o is not None and (o.z == g.stock(a, m).z).all()
both("lock 3", "lock 3", 2, band, "false masks on the band release a triple with too many hints, at a bound of 38")

def true_marks(a, m):
    t, c = g.true[a], g.stock(a, m).c; z = np.abs(t.y + centre(times(c, g.s1, Q))).ravel() >= G1 - BETA
    return int(z.sum())
def marks(why, lie):      # the marks of K show, and K serves again; with a move the coordinator tries each sum of a lock as its key
    def attack(drop):
        while True:
            a, gate, m = pool.take(why)
            if true_marks(a, m): break
        log = g.sign(((a,),), gate, m, drop=drop, move=tell(call=lambda e, log, k: 0 * e + 1) if lie else tell(), **FLAT)[1]
        g.keys.mem[1][g.true[a].K].state = "free"      # party 1 frees its own copy
        shown, again = ("mark y", a) in log and log["mark y", a].sum() == true_marks(a, m), g.batch(1, 0, (g.true[a].K,)) is not None
        assert shown if lie else again; return shown and again
    return attack
both("the wrap", "wrap", 2, marks("low", False), "the marks of K show on an attempt that fails on its low part, and K serves again")
both("the wire of the wrap", "wire of wrap", 2, marks("low", False), "the same, if the lock holds no wire")
both("the proof for K", "proof", 2, marks("z", True), "the marks of K show, the run ends with no pick, and K serves again")
def masks(drop):
    a, gate, m = pool.take("low"); one = g.sign(((a,),), gate, m, drop=drop, **FLAT)[1]; Kn = g.true[a].K
    (b,), (gate,) = g.batch(1, 1, (Kn,)); two = g.sign(((b,),), gate, b"other", drop=drop, rounds=3, **FLAT)[1]
    d = times(g.stock(a, m).c - g.stock(b, b"other").c, g.s1[:3], p).ravel()
    return ((one["shift", "K", a] - two["shift", "K", b]) % p == d[g.true[Kn].slots.place]).all()
both("a mask for each use of K", "a mask for each use", 2, masks, "two values of Shift differ by a coefficient of (c - c')s1 in all 17 slots")
def early(rule):
    def attack(drop):
        a, b, gate, m, n = twice(1, "sign" if rule == "chain" else "low", "sign"); other = pool.gates.pop()
        log = g.sign(((a,), (b,)), gate, m, drop=drop, chain=True, ride=True, rounds=99 if rule == "chain" else 3, **FLAT)[1]
        seen = ("top", b) in log and (log["top", b] == bits(g.true[b].w1, 4).ravel()).all()
        again = signs(b, other, n, drop); assert again if rule == "chain" else seen; return again and seen
    return attack
both("the chain over Top", "chain", 3, early("chain"), "w1 opens on one message, and the same attempt signs another")
both("the proof for Top", "proof", 3, early("proof"), "the same, after a true refusal and a stop")

RIDE = dict(FLAT, chain=True, ride=True, eager=1)
top = lambda g, log, b: ("top", b) in log and (log["top", b] == bits(g.true[b].w1, 4).ravel()).all()
def panel(drop):      # keepers 1 and 2, and a panel of 1 and 3 for the Top that rides, so both clauses on senders in (R10) are dropped
    a, b, gate, m, n = twice(1, "sign", "sign")
    log = g.sign(((a,), (b,)), gate, m, drop=drop, panel=(1, 3), **RIDE)[1]
    assert signs(b, pool.gates.pop(), n, drop); return top(g, log, b)
both("all send a Top that rides", "all send", 3, panel, "w1 opens past the honest keeper, and the same attempt signs another message")
def replay(drop, waits=True):      # b rides and is freed, rides again and opens, and the key of the first run is shown again
    a0, a, b, a2, gate, m, n = twice(2, "z", "sign", "sign", "low")
    one = g.sign(((a0, a)[not waits:], (b,)), gate, m, drop=drop, **RIDE)[1]      # the K of a0 waits for good, so the keepers keep the keys of this run
    two = g.sign(((a2,), (b,)), pool.gates.pop(), m, drop=drop, rounds=3, old=tuple(one["held"].items()), **RIDE)[1]
    g.prove(2, one["party"][2], one["held"], drop)      # also as a proof for the first run
    for j in g.all: g.keys.mem[j]["proof"] = []      # so that no key of this play serves the next one
    assert top(g, two, b); return signs(b, pool.gates.pop(), n, drop)
both("a proof names its run", "proof names its run", 3, replay, "while an item waits for the first run, its key frees an attempt whose Top has opened, and it signs another message")
say("  control", not any(replay(("proof names its run",), False) for _ in range(2)), "if no item waits, the keepers have erased the keys, and the move fails without the rule too")
def named(drop):      # lock 1 goes out eager and on a pick, under one key and one blind, on two wires that the coordinator knows
    while True:
        a, gate, m = pool.take("low")
        if not true_marks(a, m): break
    st = None
    for st in g.steps(((a, a),), gate, m, drop=drop, eager=1, rounds=4, **FLAT):
        if ("call", 0) in st.told: st.told["call", 0] = np.array([1])
    if st is None: return False
    log, me, name = st.log, st.party[1], ("lock 1", a, "K"); S1, S2 = (r.total for r in log["sums"] if r.x.name == (name, 2) and r.whole)
    mw = log["mark w", a][:, None].astype(np.uint64); o = [v for n, v in me.log["left", "K"] if n == ("mark", "w")][::3]
    D1, D2 = K.total(o[0] * mw), K.total(o[1] * mw) ^ K.total(o[2] * mw); xi = K.mul(K.mul(S1, D2) ^ K.mul(S2, D1), K.inv(D1 ^ D2))
    r = next(r for r in log["sums"] if r.x.name == ("low", a)); V = r.total; other = next(t.total for t in log["sums"] if t.x.name == (r.x.needs[1], 2))
    for j, keys in ((1, [me.own[n] for n in r.x.needs]), (2, [xi, other])): V = plus(P, V, stream(P, r.x.n, r.x.g, r.x.name, j, keys), None, -1)
    return (V == true_low(g, a, gate, m)).all()
both("an attempt is named once", "named once", 2, named, "two sums of one lock give the key of the honest keeper, and V opens on an attempt that fails on its low part only")
def guess(drop, off=0):      # a false V with 55 sure places and one in doubt; the true value of the gate there stands for a right guess, which has chance 1/1024 at most
    a, gate, m = pool.take("sign"); e = centre(times(g.stock(a, m).c, g.pub.t0, Q)).ravel(); at = np.nonzero(e > 3000)[0]
    V = np.full(1536, G2); V[at[:55]] = 197; d = at[60]; x = g.true[gate][[d]] + off; V[d] = e[d] + x[0]
    log = g.sign(((a,),), gate, m, drop=drop, move=tell(told_low=lambda *_: V.copy(), told_band=lambda *_: x), eager=1, **FLAT)[1]
    return (log[("lock 3", a), 1] == log["party"][1].own["lock 3", a]).all()
both("the list of lock 3", "list of lock 3", 2, lambda drop: not guess(drop, 1) and guess(drop), "lock 3 confirms a right guess of the gate at a place that the coordinator picks, and no wrong one")
u = Seen(3, 1, 14); pu = Pool(u, "wKF", True)
both("own rows on a full turn", "own rows", 2, refused(pu, dict(S=(1, 2), bad=(1,), turned=True), "shift"), "among three, a shift of 500 on the first of two positions releases a refused z")
def double(drop):      # both honest parties are keepers; a proof comes while the run is open, a second run starts, and the first goes on; the flag also drops the tests on attempts and K at a block
    a, b, gate, m = pu.take("sign", "low"); fix = dict(S=(2, 3), bad=(1,), turned=True, eager=1, chain=True, ride=True, drop=drop, show=False)
    one = u.steps(((a,), (b,)), gate, m, **fix)
    st = next(x for x in one if ("call", 0) in x.told)
    for j in (2, 3):      # Table C admits as a proof each lock 1 that a keeper has sent; the toy notes it only at a pick, so it is noted here
        u.keys.mem[j]["proof"].append((st.party[j].g0, st.party[j].own["lock 1", a, "K"], [], [b])); u.prove(j, st.party[j], st.held, drop)
    u.keys.mem[1][b].state = "ready"; two = u.steps(((b,),), pu.gates.pop(), b"other", **fix)
    s2 = next((x for x in two if ("shift", "w", b) in x.log), None); st.told["call", 0] = np.array([1]); w1 = word(st.told["told top", b].reshape(4, -1))
    s1 = s2 and next((x for x in one if ("shift", "w", b) in x.log), None); one.close(); two.close()
    ends.append("it joins the second run" if hasattr(s2.party[2], "closed") else "it stops at: request")
    if not s1: return False
    d = times(sample_in_ball(challenge(message_rep(u.pub.pk, m), w1)) - u.stock(b, b"other").c, u.s2, p).ravel()
    return ((s1.log["shift", "w", b] - s2.log["shift", "w", b]) % p == d[u.true[b].w.place])[:int(u.true[b].w.a.any(1).sum())].all()
both("one Shift for an attempt", "one Shift", 2, double, "two values of Shift differ by a coefficient of (c - c')s2 in the slots of w")

h = Seen(3, 1, 4); ph = Pool(h, "w")
def places(drop):      # the opened vector of an attempt that is released: 25 unknowns modulo p in 26 equations for each entry
    a, gate, m = ph.take("sign"); out, log, _, o = h.sign(((a,),), gate, m, drop=drop, bad=(1,)); L = log["party"][1].log
    b, n, z = L["coin", "P"]; w = np.concatenate([x for _, x in L["left", "P"]]); w = np.concatenate([w, W_.zero(b * n - len(w))]).reshape(b, n, DEG)
    ell = basis(W_, b + 1, z.tobytes())
    def read(at):
        i = at % n; c = [W_.mul(w[t, i:i + 1], ell[t])[0] for t in range(b)]; use = [t for t in range(b) if c[t].any()]
        return int((np.array(XG.solve(np.array([c[t] for t in use]).T[:len(use)].tolist(), p)) @ log["open", "P", a][i][:len(use)] % p)[use.index(at // n)])
    assert o is not None; return [read(624 * i) for i in range(64)] == h.true[a].w.b[0].tolist()
both("the block of masks", "block of masks", 1, places, "the opened vector gives the one-hot vector of a slot of an attempt that is released")

rng = np.random.default_rng(5); s = rng.integers(-4, 5, 256); ext = np.concatenate([-s, s]); score, events, tried = np.zeros(256), 0, 0
while events < 2000:      # a place of K fails under c and passes under c'; its place and side are taken as known
    n = 20000; c = np.zeros((2, n, 256), np.int8)
    for x in c: np.put_along_axis(x, np.argsort(rng.random((n, 256)), 1)[:, :49], rng.choice(np.array([-1, 1], np.int8), (n, 49)), 1)
    e = c @ ext[256 - np.arange(256)]; a = rng.integers(-511, 513, n); hit = (abs(a + e[0]) <= 196) & (abs(a + e[1]) > 196)
    score += (np.sign(a + e[1])[hit, None] * (c[1] - c[0])[hit]).sum(0); events, tried = events + hit.sum(), tried + n
r = np.corrcoef(score, ext[256 - np.arange(256)])[0, 1]; rate = 256 * 1024 / 2**20 * events / tried
say("marks of a K that serves again, on values", r > 0.9, f"{events} places that fail under c and pass under c' give a polynomial of s1 at a correlation of {r:.2f}, if place and side are known; a polynomial has one in {1 / rate:.0f} pairs of challenges")
@njit
def reuse(s, kept, low, fresh, shown):
    """Honest runs on values, in blocks of one. K serves until a low part passes. Coins stand for the tests on w and F, and only places within 512 of an end are drawn, since no other fails or comes within 316.
    The coordinator reads the challenges, whether a mark of K showed, and the released z, where it takes the place of K that lies nearest to an end."""
    np.random.seed(1); score, at, c, uses, signed, pairs = np.zeros((3, 256)), np.arange(256), np.zeros((64, 49, 2), np.int64), 0, 0, 0
    for _ in range(kept):
        n = np.random.binomial(768, 1024 / 2**20); place, a = np.random.randint(0, 768, n), np.random.randint(-511, 513, n)
        k = min(np.random.geometric(low), 64); uses += k; z, mark = np.zeros(n, np.int64), np.zeros(k, np.bool_)
        for u in range(k if n else 0):
            for i in range(49):
                j = np.random.randint(i, 256); at[i], at[j] = at[j], at[i]; c[u, i, 0], c[u, i, 1] = at[i], 2 * np.random.randint(0, 2) - 1
            for t in range(n):
                z[t] = a[t]
                for i in range(49):
                    d = place[t] % 256 - c[u, i, 0]; z[t] += c[u, i, 1] * (s[place[t] // 256, d] if d >= 0 else -s[place[t] // 256, d + 256])
                mark[u] |= abs(z[t]) <= 196
        if mark[k - 1] or np.random.random() > fresh: continue
        signed += 1
        if n == 0 or np.abs(z).min() > 316: continue
        t = np.abs(z).argmin()
        for u in range(k - 1):
            if shown and not mark[u]: continue
            pairs += 1
            for v, sign in ((k - 1, 1), (u, -1)):
                for i in range(49):
                    d = place[t] % 256 - c[v, i, 0]; score[place[t] // 256, d % 256] += sign * np.sign(z[t]) * c[v, i, 1] * (1 if d >= 0 else -1)
    return score, uses, signed, pairs
s = rng.integers(-4, 5, (3, 256))
def wrong(shown):      # the scale of the scores is the one that brings them nearest to integers
    score, uses, signed, pairs = reuse(s, 20000000, (16 * 523383 / Q) ** 1536, (1048183 / 2**20) ** 512, shown); x = score / score.std() * (20 / 3) ** 0.5
    x *= max(np.arange(0.9, 1.1, 0.002), key=lambda k: np.cos(2 * np.pi * k * x).sum())
    return int((np.rint(x) != s).sum()), np.corrcoef(x.ravel(), s.ravel())[0, 1], uses, signed, pairs
bad, r, uses, signed, pairs = wrong(True)
say("  with no wrap, from marks and releases alone", bad == 0, f"{signed / 1e6:.1f} million signatures give three polynomials of s1 with {bad} wrong coefficients; a polynomial shows a pair in one use of {3 * uses / pairs:.0f}")
bad, r, *_ = wrong(False)
say("  control", bad > 600 and abs(r) < 0.15, f"if the marks stay shut, the same score over all earlier uses has a correlation of {r:.2f}, and {bad} of 768 coefficients are wrong")

W = 1024; U = np.arange(16 * W); steps = np.zeros(Q + 16 * W, np.int32); steps[16 * np.arange(G)] += 1; steps[16 * np.arange(G) + 16 * W] -= 1
steps = np.cumsum(steps); n = steps[:Q].copy(); n[:16 * W] += steps[Q:]      # how often x - w1 + U meets each residue in one cell of w1, off the lone point x = q - 1
def cell(a, digit):      # the same with the lone point, which lies in the cell digit[U]
    out = n.copy(); out[(Q - 1 - a + U[digit == a]) % Q] += 1; return out
far = lambda digit: 1536 * sum(np.abs(c - np.roll(c, 16 * 14)).sum() / 2 for c in (cell(a, digit) for a in range(16))) / (16 * W * Q)
light, last, d = np.nonzero(n != W)[0], cell(15, 0 * U + 15), far(0 * U + 15); heavy = np.nonzero(last != W)[0]
say("the low part before the test", light.tolist() == [*range(15, 16 * W - 16, 16), Q - 1] and (n[light] == W - 1).all() and len(heavy) == 15 * W and (last[heavy] == W + 1).all() and round(log2(d), 1) == -17.7 and far(0 * U) == d,
    f"under a mask on 16 W values, with w1 = 15 at the lone point, T has {len(light)} points of mass (W - 1) / W in each of the cells 0 to 14 and {len(heavy)} of mass (W + 1) / W in cell 15, which move with e; at |e| = 14 on 1,536 places the distance from e = 0 is 2^{log2(d):.1f} an attempt, and the same with w1 = 0 there")
d, ruled = far(0 * U + 16), far(U % 16)
say("  control", round(log2(d), 1) != -17.7 and ruled == 0, f"a count that leaves out the lone point gives 2^{log2(d):.1f}, and with the low four bits of U for w1 there the distance is {ruled:.0f}")
costs = {"__file__": str(Path(__file__).with_name("exact_seeds_costs.py")), "__name__": "costs"}
with contextlib.redirect_stdout(io.StringIO()): exec(Path(costs["__file__"]).read_text().split('if __name__ == "__main__":')[0], costs)
passes, least = costs["low"] * costs["zed"], lambda passes, miss: tuple(next(k for k in range(1, 99) if (1 - (1 - passes) ** k) * (1 - miss) >= x) for x in (0.9, 0.99))
pair = least(passes, costs["MISS"])
say("blocks", pair == (11, 24), f"at the rates of exact_seeds_costs.py, {passes:.4f} for a pass and {costs['MISS']:.4f} for a miss at the count, which closes the run, a first block signs with chance 0.9 from {pair[0]} attempts and 0.99 from {pair[1]}")
say("  control", least(passes, 0) != (11, 24), "with no miss at the count the pair is %d and %d" % least(passes, 0))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
