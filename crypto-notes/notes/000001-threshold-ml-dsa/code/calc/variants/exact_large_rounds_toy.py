"""Yedoma for large groups in fewer rounds (proofs/exact-large-rounds.md), at full size, for OpenSSL's ML-DSA-65 verifier.

Run:  python3 exact_large_rounds_toy.py        (about five minutes)
Ideal: key generation, batches and turns run on values, with the code for 33 corrupt among 100, and are dealt. A rule of a batch is dropped by a change of the dealt points.
Real: all steps after the message, on points, pads, keys, blinds and locks. Eight items share each wire, in two slots and four lanes, among seven parties.
Check fields have 30 to 72 bits. In the moves parties 0 and 1 are corrupt keepers beside the coordinator, and party 2 is the honest keeper.
A move draws attempts and messages until the standard's passes end as it needs. Only this draw, a stated guess and the test of the gain read true values.
"""
import sys
from collections import Counter
from itertools import combinations

from _exact_large_rounds import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


def play(form, k, fix, count, runs=6, drop=()):
    """The number of runs that end as they must, and a tally."""
    g, ready, gates, free, tally, good, again = Group(7 + k, *form), [], [], [], Counter(), 0, set()
    for n in range(runs):
        while len(ready) < 4 * k:
            new = g.attempts(carry=tuple(free)); took = [x for x in free if g.state(x) == {"bound"}]; again |= {a for a in new if g.true[a].K in took}; free = [x for x in free if x not in took]; ready += new
        gates = gates or g.gate(); msg, blocks = b"message %d" % n, tuple(tuple(ready[i * k:i * k + k]) for i in range(4))
        out, log, r, o = g.sign(blocks, gates.pop(), msg, S=tuple(sorted((n + i) % M for i in range(5))), drop=drop, **fix)
        ref = [g.ref(a, msg) for b in blocks for a in b]; at = next((i for i, x in enumerate(ref) if x.why in ("sign", "hints")), None)
        if at is None or ref[at].why != "sign": tally["no signature"] += o is None; good += o is None
        else:
            miss = sum(count[2 + any(x.why == "z" for x in ref[i * k:i * k + k])] for i in range(at // k))
            want = miss + count[at % k >= fix.get("eager", 0)] + (("band", o.a) in log)
            good += g.signature(o) == ref[at].sig and g.verify(g.signature(o), msg) and r == want; tally["signed"] += 1; tally["rounds"] += r
        used = [a for b in blocks for a in b if g.state(a) != {"ready"}]; tally["attempts"] += len(used); tally["carried"] += len(again & set(used)); ready = [a for a in ready if a not in used]
        shown = [a for a in used if ("mark y", a) in log]; kept = [g.true[a].K for a in used if g.state(g.true[a].K) == {"free"}]; free += kept
        good -= len(kept) != len(used) - len(shown) or any(g.true[a].K in kept for a in shown) or sum(("low", a) in log for a in used) > 1
        tally["other lanes"] += sum(g.true[a].K[2] != a[2] or g.true[a].F[2] != a[2] for a in used)
    return good, tally


FULL, HALF, NONE, STAGED = ("full", "wKF", True), ("half", "wKF", True), ("none", "w", True), ("none", "", False)
FORMS = (("a full turn, two eager of four, chain, Top rides", FULL, 4, dict(eager=2, chain=True, ride=True), (4, 5, 2, 2)),
         ("a half turn and a short check, blocks of three, chain, Top rides", HALF, 3, dict(chain=True, ride=True), (7, 7, 2, 2)),
         ("no turn, short checks in both rings, blocks of three", NONE, 3, {}, (8, 8, 4, 4)),
         ("the staged form with no turn, blocks of two", STAGED, 2, {}, (10, 10, 4, 6)),
         ("a full turn, blinds in lanes, one joint lock, three eager of five, chain, Top rides", FULL + (True,), 5, dict(eager=3, chain=True, ride=True, joint=True), (4, 5, 2, 2)))
for name, *form in FORMS:
    good, tally = play(*form)
    say(name, good == 6 and tally["signed"] > 2 and tally["carried"], f"{dict(tally)}; each run gives the standard's signature on the first attempt that passes, in the counted rounds, opens one low part at most, and frees exactly the kept parts whose marks stayed shut")
good = play(*FORMS[2][1:], runs=2, drop=("wrap",))[0]
say("  control", good < 2, f"with no wrap the third form frees kept parts whose marks have shown, and {good} of 2 runs end as they must")


class Pool:
    def __init__(s, form, seed, n, **k): s.g = Group(seed, *form); s.atts, s.gates, s.n = [a for _ in range(n) for a in s.g.attempts(**k)], s.g.gate(), 0
    def take(s, *why, fit=lambda *a: True, omega=55, among=None):
        """Attempts and a new message on which the standard's passes end as asked, in a new game."""
        s.g.again(s.atts, s.gates); tried = 0
        while True:
            s.n += 1; tried += 1; m = b"m%d" % s.n
            if tried % 25 == 0 and not among: s.atts += s.g.attempts()      # the end of a pass follows mostly from its nonce
            end = {a: s.g.ref(a, m, omega).why for a in s.atts}
            lists = [[a for a in (among[i] if among else s.atts) if end[a] == w] for i, w in enumerate(why)]
            for got in ([(a,) for a in lists[0]] if len(why) == 1 else [(a, b) for a in lists[0] for b in lists[1] if a != b]):
                if fit(*got, m): return (*got, m)
def both(name, rules, tries, attack, text):
    kept, lost = (sum(bool(attack(d)) for _ in range(tries)) for d in ((), tuple(rules)))
    say(name, kept == 0 and lost > 0, f"{text}: {kept} of {tries} under all rules, {lost} without")
def tell(**new):
    def move(told, log):
        for k in told:
            if k[0].replace(" ", "_") in new: told[k] = new[k[0].replace(" ", "_")](told[k], log, k)
    return move
pool = Pool(FULL, 3, 3); g, (gate, gate2), BAD = pool.g, pool.gates, dict(bad=(0, 1))
def true_low(g, a, gate, m):
    t = g.true[a]; return ((G2 - centre(g.mv(t.y) - G * t.w1.reshape(6, 256)) + times(g.ref(a, m).c, g.s2, Q)).ravel() + g.true[gate]) % Q
opened = lambda log, a, m, gate=gate: ("low", a) in log and (log["low", a] == true_low(g, a, gate, m)).all()
failing = lambda g, a, m: np.abs(g.ref(a, m).z) >= G1 - BETA
def true_marks(g, a, m):      # of K and F, on a turned key
    bad, K, F_ = failing(g, a, m), g.true[g.true[a].K], g.true[g.true[a].F]
    return np.r_[K.root * bad[:3].ravel()[K.place], F_.root * bad[3:].ravel()[F_.place]]
def serves(g, a):      # a later batch carries the K of this attempt
    K = g.true[a].K
    for j in BAD["bad"]: g.mem[j][K].state = "free"
    return any(g.true[x].K == K for x in g.attempts(carry=(K,)) or ())
def signs_other(g, b, top, gate, drop, **fix):      # the high bits of b have opened, and b signs another message
    if top is None or not (word(top) == g.true[b].w1).all(): return False
    for j in BAD["bad"]: g.mem[j][b].state = "ready"
    m = next(x for x in (b"other %d" % i for i in range(99)) if g.ref(b, x).why == "sign"); o = g.sign(((b,),), gate, m, drop=drop, eager=1, **fix)[3]
    return o is not None and (o.w1.ravel() == word(top)).all() and g.verify(g.signature(o), m)
first = lambda e, log, k: 0 * e

res_ = []
for _ in range(14):      # a bound at the true count and one under it make the count and Band decide
    a, m = pool.take("sign"); n = next(w for w in range(60) if g.ref(a, m, w).why == "sign")
    for om in (n, n - 1):
        g.again(pool.atts, pool.gates); out, log, r, o = g.sign(((a,),), gate, m, omega=om, eager=1)
        res_.append(((o is not None and (o.z == g.ref(a, m).z).all() and r == 4 + (("band", a) in log)) if om == n else o is None, ("band", a) in log))
say("the count", all(x for x, _ in res_) and any(b for _, b in res_), f"28 runs with the bound at the true count and one under it end as they must; Band ran {sum(b for _, b in res_)} times")

print("Moves that are new on packed wires")
def low(eager=1, **more):
    def attack(drop):
        a, m = pool.take("low"); return opened(g.sign(((a,),), gate, m, drop=drop, move=tell(call=first), eager=eager, **more, **BAD)[1], a, m)
    return attack
both("the panel holds the keepers", ["panel holds the keepers"], 2, low(panel=(0, 1, 3, 4)), "V opens past the honest keeper on an attempt that fails on its low part")
others = g.attempts(keep=(0, 1, 3)); mine = list(pool.atts); pool.atts += others
def mixed(drop):
    a, b, m = pool.take("sign", "sign", among=(mine, others)); log = g.sign(((a, b),), gate, m, drop=drop, move=tell(), eager=2, **BAD)[1]
    return opened(log, a, m) and opened(log, b, m)
both("one set of keepers in a run", ["same keepers"], 2, mixed, "two low parts open under one gate, if the keepers of a position shut its places")
say("  control", not any(mixed(("same keepers, all shut",)) for _ in range(2)), "if each party shuts all its listed messages under the keys that it holds, this move fails without the rule too")
pool.atts = mine

def patched(change, run):      # a change of dealt points for one game
    old = [(box, name, getattr(box, name)) for box, name, _ in change]
    for box, name, new in change: setattr(box, name, new)
    try: return run()
    finally:
        for box, name, was in old: setattr(box, name, was)
sums = []
def domain(drop):      # the blind of wrap toward a corrupt keeper is moved by a known element off its domain
    seen = []
    for lane in (1, 2, 3):
        a, m = pool.take("sign"); b = a[2] % 4; other = a[:2] + (a[2] - b + (b + lane) % 4,)
        eta = B.mul(BIT[THETA[other[2] % 4]], B.inv(BIT[THETA[b]])); move = np.zeros((3, 8, 9, 8), np.int64); move[0] = B.right(eta) * bool(drop)
        log = patched([(g.mem[j][a], "wrap", (g.mem[j][a].wrap + move) % 2) for j in ALL], lambda: g.sign(((a,),), gate, m, rounds=3, eager=1, **BAD)[1])
        got = ((log[("wrap", a), 0] - log["party"][0].own["wrap", a]) % 2).ravel()[:26]; t = g.true[other].w
        tab = (np.arange(37 * 32).reshape(1, 37, 32) + log["shift", "w", a][:, None, None] + 196) % p < 393; true = (t.lam + (t.N * tab).sum((1, 2))) % 2
        seen.append((true.any(), (got == true).all())); sums.append(got.any())
    return any(x for x, _ in seen) and all(y for _, y in seen)
inside = [domain(()) for _ in range(3)]; zero = not any(sums); off = sum(bool(domain(("domain",))) for _ in range(3))
say("the domain of a blind (no move under the rule)", zero and off > 0 and any(sums), f"on blinds in their domain a corrupt keeper's sum is zero; off it the keeper reads 26 bits of the tables of the attempt in another lane, {off} of 3")
def elsewhere(drop):      # the request names the slot at which Top reads the wires of a
    b, m = pool.take("sign"); a = b[:2] + ((b[2] + 4) % 8,); log = g.sign(((a,),), gate, m, drop=drop, rounds=1, slot=b[2] // 4, **BAD)[1]
    return signs_other(g, b, log.get(("top", a)), gate, drop, slot=b[2] // 4)
both("the slot from the record", ["slot of Top"], 2, elsewhere, "w1 of the attempt in the other slot opens, and this attempt signs another message")
taken = lambda n, j, held, log: (log[n, j] - log[n, 0] + log["party"][0].own[n]) % (2 if n[-1] != "p" else p) if n[0] in ("lock 1", "wrap") and (n, j) in log else None
both("a blind for each keeper", ["a blind for each keeper"], 2, low(other=taken), "a corrupt keeper reads the product and opens the lock of the honest one")
def shared(drop):      # two attempts in two lanes of one slot
    a, b, m = pool.take("z", "low", fit=lambda a, b, m: a[0] == b[0] and a[2] // 4 == b[2] // 4 and failing(g, b, m)[:3].any())
    change = [(g.mem[j][b], "blind", {**g.mem[j][b].blind, B: g.mem[j][a].blind[B]}) for j in ALL] * bool(drop)
    log = patched(change, lambda: g.sign(((a, b),), gate, m, rounds=3, eager=2, **BAD)[1]); me = log["party"][0]
    om = lambda x, ts: np.concatenate([me.log["weights", x, ("mark", t)] for t in ts]); read = lambda x: (log[("lock 1", x, "B"), 0] - me.own["lock 1", x, "B"]) % 2
    blind = B.lm(read(a), inverse((om(a, "KF") * log["mark y", a][:, None, None]).sum(0) % 2))
    rest = (B.lm(read(b), inverse(blind)) + (om(b, "w") * log["mark w", b][:, None, None]).sum(0)) % 2; pack = lambda v: int("".join(map(str, v.ravel())), 2)
    got = solve2([pack(w) for w in om(b, "KF")], pack(rest))[0]
    return got is not None and ((got >> np.arange(32) & 1) == true_marks(g, b, m)).all() and serves(g, b)
both("a blind for each attempt", ["shared"], 2, shared, "the first lock gives the blind, the second the marks of K and F, which the wrap keeps shut, and K serves again")
a, m = pool.take("sign", fit=lambda a, m: a[2] >= 4); x = g.sign(((a,),), gate, m, eager=1)[3]; g.again(pool.atts, ()); y = g.sign(((a,),), g.gate(("equal slots",))[0], m, eager=1)[3]
say("equal slots in the blind of lock 2", (x.z == g.ref(a, m).z).all() and (y.z != x.z).mean() > 0.9, "an honest run signs under the rule, and without it lock 2 fails and the response stays shut")
def place(drop):
    a, b, m = pool.take("z", "low"); wrap = lambda n, j, held, log: held.get((("wrap", a), j)) if n == ("lock 1", b, "B") else None
    return opened(g.sign(((a, b),), gate, m, drop=drop, move=tell(), rounds=3, eager=2, other=wrap, **BAD)[1], b, m)
both("the place in the label of a key", ["place of a key"], 2, place, "the wrap of one position shows the key of lock 1 of the next, and V opens on an attempt that fails on its low part")
def digest(drop):
    a, b, m = pool.take("sign", "low"); old = g.sign(((a,),), gate2, m, drop=drop, eager=1, **BAD)[1]["held"]
    past = lambda n, j, held, log: old.get((("lock 1", a, "B"), j)) if n == ("lock 1", b, "B") else None
    return opened(g.sign(((b,),), gate, m, drop=drop, move=tell(), rounds=3, eager=1, other=past, **BAD)[1], b, m)
LABEL = ("digest of a key", "bytes of a key", "attempt of a key")
both("digest, fresh bytes and attempt in the label of a key", LABEL, 2, digest, "a key from a run that signed opens V in a later run, on an attempt that fails on its low part, if a place names only the position")
say("  control", not any(digest(x) for x in combinations(LABEL, 2) for _ in range(2)), "this move fails if any one of the three stays")
pl, px = Pool(FULL + (True,), 8, 2), Pool(FULL + (True, "K"), 8, 2)
def lane(drop):      # the marks of F are read at the lane of F, where the wires of keys hold the key of another attempt
    pool = px if drop else pl; g = pool.g
    a, m = pool.take("z", fit=lambda a, m: not failing(g, a, m)[:3].any() and g.true[a].F[2] != a[2]); held = g.sign(((a,),), pool.gates[0], m, rounds=3, eager=1, **BAD)[1]["held"]
    return (held[("chain", a), 2] == g.mem[2][a[:2] + (g.true[a].F[2],)].chain.value).all()
both("in lanes, (B1) on F", ["lane"], 2, lane, "a reverse lock shows the honest keeper's key of chain for the attempt in another lane")
def joint(drop):      # a false Shift on the second of two positions
    g = pl.g; b, a, m = pl.take("low", "z", fit=lambda b, a, m: g.true[g.true[a].K].root.sum() + g.true[g.true[a].F].root.sum() == 1); shift = lambda e, log, k: (e + 500) % p if k[1] != "w" and k[2] == a else e
    o = g.sign(((b, a),), pl.gates[0], m, drop=drop, move=tell(shift=shift, call=lambda e, log, k: 0 * e + 1, told_low=lambda e, log, k: log.get(("low", a), e)), chain=True, joint=True, **BAD)[3]
    return o is not None and (o.z == g.ref(a, m).z).all()
both("the joint lock in the lists", ["joint"], 2, joint, "a shift of 500 on the second position releases a refused z")

ph = Pool(HALF, 4, 2); h = ph.g
def places(drop):      # the opened vector of an attempt that is released: few ones among the 25 values of an entry
    a, m = ph.take("sign"); out, log, _, o = h.sign(((a,),), ph.gates[0], m, drop=drop, chain=True, **BAD); me = log["party"][0]; t = me.log["fold", "p"]
    rows = [(x, j, i) for x in "wKF" for i in range(2**PLACE[x][1]) for j in range(RAW[x][2])]; found = set()
    for col in range(t.m):
        at = [k for k in range(col, len(rows), t.m)]; c = [Pp.lm(t.ell[k // t.m], me.log["weights", a, ("shift", rows[k][0])][rows[k][1]]).ravel() for k in at]
        for n in (1, 2, 3):
            sets = np.array(list(combinations(range(len(at)), n))); hit = (np.array(c)[sets].sum(1) % p == log["open", "p", a][col].ravel()).all(1)
            found |= {rows[at[k]] for s in sets[hit] for k in s}
    true = {(x, j, int(v) % 2**PLACE[x][1]) for x, S in (("w", h.true[a].w), ("K", h.true[h.true[a].K]), ("F", h.true[h.true[a].F])) for j, v in enumerate(S.place)}
    return o is not None and len(found) > 50 and found <= true
both("the block x0", ["block x0"], 2, places, "on a half turn the opened vector gives the low digit of the place of more than 50 of 58 slots of an attempt that is released")
pu = Pool(NONE, 5, 2); u, once = pu.g, set()
def whole(drop):      # with no turn the entries hold both digits. Empty slots come last and have the place 0, and few other values are 1.
    a, m = pu.take("sign", fit=lambda a, m: (a, drop) not in once and u.true[a].w.place.any()); once.add((a, drop)); out, log, _, o = u.sign(((a,),), pu.gates[0], m, drop=drop, **BAD); me = log["party"][0]; t = me.log["fold", "p"]; found = set()
    rows = [(x, None, i) for x in "wKF" for i in range(64)] + [(x, j, i) for x in "wKF" for i in range(-(-RAW[x][1] // 64)) for j in range(RAW[x][2])]
    for col in range(t.m):
        sure, rare = [((), 0)], [((), np.zeros(3, np.int64))]
        for k in range(col, len(rows), t.m):
            x, j, i = rows[k]; om = Pp.lm(t.ell[k // t.m], me.log["weights", a, ("shift" if j is not None else "fetch", x)])[..., 0]; js = range(len(om)) if j is None else [j]
            if i: rare += [(((x, n, j is None, i),), om[n]) for n in js]
            else: sure = [(s + tuple((x, n, j is None, 0) for n in js[e:]), v + om[list(js[e:])].sum(0)) for s, v in sure for e in range(len(js) + 1)]
        V = np.array([v for _, v in rare]); pairs = (V[:, None] + V[None]) % p
        for s, v in sure:
            for i, k in zip(*np.nonzero((pairs == (log["open", "p", a][col].ravel() - v) % p).all(2))): found |= {*s, *rare[i][0], *rare[k][0]}
    parts = (("w", u.true[a].w), ("K", u.true[u.true[a].K]), ("F", u.true[u.true[a].F]))
    true = {(x, j, low, int(v) % 64 if low else int(v) // 64) for x, S in parts for j, v in enumerate(S.place) for low in (True, False)}
    live = [(x, j) for x, S in parts for j in np.nonzero(S.place)[0]]
    return o is not None and found <= true and any(sum(t[:2] == x for t in found) == 2 for x in live)
both("the block x0, with no turn", ["block x0"], 3, whole, "the opened vector gives both digits of the place of a filled slot of a released attempt, and no false digit")
BASIS = np.eye(576, dtype=np.int64).reshape(576, 8, 9, 8)
def wide(drop):      # a pick on an attempt with a mark, and a false entry of trace zero that cancels the known error, on a right guess of its right factor
    a, m = pu.take("z", fit=lambda a, m: u.ref(a, m).z is not None)
    def bend(e, log, k):
        if k[1] != "B": return e
        P_ = log["party"]; t = P_[0].log["fold", "B"]; om = np.concatenate([P_[0].log["weights", a, ("mark", x)] for x in "KF"])
        err = B.lm(t.wide[0], (om * log["mark y", a][:, None, None]).sum(0) % 2); pack = lambda v: int("".join(map(str, v.ravel())), 2)
        Y = sum(B.sw(wt(B, ALL, a[2] // 4)[j], P_[j].log["fold", "B"].Y[2]) for j in ALL) % 2      # the guess: one bit in each lane and block fixes entry 2 of the right factor
        got = solve2([pack(np.r_[x, y]) for x, y in zip(B.txy(BASIS, B.right(B.one)), B.txy(BASIS, Y))], pack(err))[0]
        e[2] = (e[2] + sum(BASIS[n] for n in range(576) if (got or 0) >> n & 1)) % 2; return e
    o = u.sign(((a,),), pu.gates[0], m, drop=drop, move=tell(call=first, open=bend, told_low=lambda e, log, k: log.get(("low", a), e)), levels={"B": 2, "p": 25}, **BAD)[3]
    return o is not None and (o.z == u.ref(a, m).z).all()
both("weights over the wide ring", ["wide weights"], 2, wide, "given a right guess of eight hidden bits, at two blocks, a refused z is released")
pv = Pool(STAGED, 6, 1); v = pv.g
def fetch(drop):      # Fetch on K rides before K is spent
    a, m = pv.take("low"); one = v.sign(((a,),), pv.gates[0], m, drop=drop)[1]; K = v.true[a].K
    new = v.attempts(carry=(K,)); b = next((x for x in new if v.true[x].K == K), None); pv.atts = [x for x in pv.atts if x != a] + [x for x in new if x != b]
    if b is None: return fetch(drop)
    two = v.sign(((b,),), pv.gates[1], b"other", drop=drop, rounds=2)[1]; d = np.zeros(960, np.int64); d[v.true[K].map] = times(v.ref(a, m).c - v.ref(b, b"other").c, v.s1[:3], p).ravel()
    return ((one["fetch", "K", a] - two["fetch", "K", b]) % p == d.reshape(15, 64)[:, v.true[K].place % 64].T).all()
both("masks for Fetch on K belong to the attempt, in the staged form too", ["masks of Fetch"], 2, fetch, "two replies differ by 15 values of (c - c')s1 in each of the 17 slots")
last = [g.true[g.true[a].K].S[-1] for a in pool.atts]; n = sum((np.r_[S[0], -S[:0:-1]] % p == g.s1[0] % p).all() for S in last)
say("no batch reads an output of a turn (on values, with no spoil played)", n == len(last), f"the output of a full turn in the last slot of K, which is empty, is the first polynomial of s1 in {n} of {len(last)} parts")
seen, used = [], set()
while len(seen) < 12:
    a, m = pool.take("sign", fit=lambda a, m: g.true[g.true[a].K].root.any() and g.true[a].K not in used); used.add(g.true[a].K); K, r = g.true[g.true[a].K], g.ref(a, m)
    seen += [(K.got[j], r) for j in np.nonzero(K.root)[0]]
def reads(pay, r):      # from the payload of a live slot and the released z
    far = (r.z[:3].ravel() - G1 + 2**19) % 2**20 - 2**19; dist = pay % 512 + 512 * (1 - (pay >> 9)) - 511; near = np.nonzero(abs(far - dist) <= BETA)[0]
    return len(near) == 1 and far[near[0]] - dist == centre(times(r.c, g.s1[:3], Q)).ravel()[near[0]]
own, foreign = (sum(reads(seen[i - d][0], seen[i][1]) for i in range(len(seen))) for d in (0, 3))
say("a spoil shows no payload that is not named (on values, with no spoil played)", own > 6 and foreign < 2, f"the payload of a part that is later released gives a coefficient of c s1 at a known place in {own} of {len(seen)} slots, and the payload of another part in {foreign}")

print("Moves that proofs/exact-fewer-rounds.md has too")
both("lock 1 in the list of Low, eager", [("lock 1", "low")], 2, low(), "V opens on an attempt that fails on its low part")
both("lock 1 in the list of Low, lazy", [("lock 1", "low")], 2, low(0), "the same on a false pick")
both("marks in lock 1", [("row", "mark")], 2, low(0), "the same, if the lock holds no mark")
def refused(drop):      # on an attempt with one live slot in K and F
    a, m = pool.take("z", fit=lambda a, m: g.true[g.true[a].K].root.sum() + g.true[g.true[a].F].root.sum() == 1); shift = lambda e, log, k: (e + 500) % p if k[1] != "w" else e
    o = g.sign(((a,),), gate, m, drop=drop, move=tell(shift=shift, call=first, told_low=lambda e, log, k: log.get(("low", a), e)), **BAD)[3]
    return o is not None and (o.z == g.ref(a, m).z).all()
both("the row of Shift", [("row", "shift")], 2, refused, "a shift of 500 releases a refused z")
def two(drop):
    a, b, m = pool.take("sign", "sign"); log = g.sign(((a, b),), gate, m, drop=drop, move=tell(), eager=2, **BAD)[1]
    return opened(log, a, m) and opened(log, b, m)
both("links of an eager position", ["chain"], 2, two, "two low parts open under one gate")
def twice(drop):
    a, b, m = pool.take("sign", "sign"); one = g.sign(((a,),), gate, m, drop=drop, rounds=3, eager=1, **BAD)[1]
    return opened(one, a, m) and ("z", a) not in one and opened(g.sign(((b,),), gate, m, drop=drop, eager=1, **BAD)[1], b, m)
both("the gate is spent with Shift", ["gate spent"], 2, twice, "a run that stops leaves its gate to a second opening")
def fewer(drop):
    a, m = pool.take("hints", omega=30); o = g.sign(((a,),), gate, m, omega=30, drop=drop, move=tell(told_low=lambda e, log, k: 0 * e + G2), eager=1, **BAD)[3]
    return o is not None and (o.z == g.ref(a, m).z).all()
both("lock 2", ["lock 2"], 2, fewer, "a false V releases a triple with too many hints, at a bound of 30")
def marks(why):
    def attack(drop):
        a, m = pool.take(why, fit=lambda a, m: failing(g, a, m)[:3].any()); log = g.sign(((a,),), gate, m, drop=drop, move=tell(), **BAD)[1]
        return ("mark y", a) in log and (log["mark y", a] == true_marks(g, a, m)).all() and serves(g, a)
    return attack
both("the wrap", ["wrap"], 2, marks("low"), "the marks of K show on an attempt that fails on its low part, and K serves again")
def sums(drop):      # the values of the honest keeper under its key cancel in the sum of the two places
    a, m = pool.take("low", fit=lambda a, m: failing(g, a, m)[:3].any() and not failing(g, a, m)[3:].any()); x = g.sign(((a,),), gate, m, drop=drop, move=tell(), **BAD)[1]["mark y", a]
    return ((x[:15] ^ x[17:]) == true_marks(g, a, m)[:15]).all() and serves(g, a)
both("one place for marks", ["one place"], 2, sums, "sums of a mark of K and a mark of F show, so the first 15 marks of K on an attempt with no mark on F that fails on its low part, and K serves again")
both("K waits", ["K waits"], 2, marks("z"), "the marks of K show on an attempt that fails on z, and K serves again")
def early(drop):
    a, b, m = pool.take("sign", "sign"); log = g.sign(((a,), (b,)), gate, m, drop=drop, move=tell(), chain=True, ride=True, **BAD)[1]
    return signs_other(g, b, log.get(("top", b)), gate2, drop)
both("links of a Top that rides", [("chain", "top")], 2, early, "w1 opens on one message, and the attempt signs another")

print("Under all rules")
def spent(lies):      # beside an honest coordinator party 0 changes its five terms toward party 2 at the first position
    a, b, m = pool.take("low", "sign"); rest = [x for x in pool.atts if x not in (a, b)][:2]
    def lie(sent):
        for x in sent.get(0, ()):
            if x.kind == "key" and x.name[1] == 2 and x.name[0][1] == a and lies: x.msg = (x.msg + 1) % x.R.mod
    o = g.sign(((a, b, *rest),), gate, m, lie=lie, eager=2, chain=True)[3]
    return o is None, g.state(gate) == {"spent"} and all(g.state(x) == {"closed"} for x in (a, b, *rest)), sum(g.mem[2][g.true[x].K].state == "free" for x in (a, b, *rest))
x, y = spent(True), spent(False)
say("one false message", x == (True, True, 0) and y == (False, True, 3), "a cheater spends a block of four, its gate and its four kept parts, with no signature; with a true message the run signs, and three kept parts go free")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
