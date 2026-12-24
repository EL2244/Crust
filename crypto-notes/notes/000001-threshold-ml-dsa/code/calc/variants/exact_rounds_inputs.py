"""Yedoma in fewer rounds on messages (proofs/exact-fewer-rounds.md, Tables A to D): honest runs for OpenSSL's verifier, and one play for each test.

Run: python3 exact_rounds_inputs.py        (about four minutes)
Party 1 is corrupt beside the coordinator. Each play fails under all rules and works with the rule of its row dropped.
Batches and key generation are ideal, and all steps after the message run on real points. Luck is granted: plays draw nonces, and the message of a second run
on one nonce, until the standard's pass ends as they need. Beside that, a move reads true values only where they have shown
(w1, c and c t0 after Top, parts at a spoil) and for one guess that is made right. One play plants a coin.
"""
import sys
from collections import Counter

from _exact_rounds_inputs import *

done, tally, m, m2 = [], Counter(), b"m", b"other"
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
FULL, RIDE, FREE = dict(turn=2, hot="wKF"), dict(chain=True, ride=True), dict(T=3, fixed=False, turn=2, hot="wKF")
lowK, onlyK, lowonly = lambda s: s.why == "low" and s.K, lambda s: s.why == "z" and s.K and not s.F, lambda s: s.why == "low" and not s.K + s.F
edge = lambda s: s.why == "z" and s.K + s.F == 1 and s.bad[0, 5]
clean = lambda s: s.why == "low" and (abs(s.y[:3]) > G1 - 300).sum() == 1      # only the planted coefficient of K lies near the bound
roomy = lambda s: s.why == "low" and abs(s.y[:3]).max() < G1 - 400      # K can serve in an attempt that signs
def at(stage, **new):
    def change(b):
        if b.stage == stage: vars(b).update(new)
    return change
pick = lambda i, b=0, **new: at("three", then=("pick", (b, i)), **new)
def both(*fs): return lambda b: [f(b) for f in fs]
def shifted(a, parts="KF", by=500, *names):
    def change(b):
        for k in b.now:
            if k[0] in (names or ("shift",)) and k[1] == a and k[2] in parts: b.vals[k] = (b.now[k] + by) % p
    return change
def told(t, a): return word(np.concatenate([t.told[k] for k in sorted(k for k in t.told if k[:2] == ("top", a))]).reshape(4, -1))
def chal(t, a): return sample_in_ball(challenge(t.mu, told(t, a)))
def opened(n, t, a, gate): return ("low", a) in t.log and (t.log["low", a] == n.low(a, gate, chal(t, a), told(t, a))).all()
def topped(n, t, a, piece=()): v = t.log.get(("top", a) + piece); return v is not None and (v == n.true[a]["w1", "w"][:len(v)]).all()
def signs(n, a, gate, msg, **k): return bool(Talk(n, ((a,),), gate, msg, **k).until().signature())
def refused(n, t, a, msg=m, kid=None): return t.z(a) is not None and (t.z(a) == n.stock(a, msg, kid).z).all() and n.stock(a, msg, kid).why != "sign"
def twice(n, t, u, a, b, x):
    """Two values of Shift under one mask differ by coefficients of the key."""
    S, s = n.true[a if x == "w" else n.true[a]["K"]], n.key().s2 if x == "w" else n.key().s1[:3]
    place, d = S["a", x].argmax(1) * S["b", x].shape[1] + S["b", x].argmax(1), times(chal(t, a) - chal(u, b), s, p).ravel()
    return ("shift", a, x) in t.log and ("shift", b, x) in u.log and d.any() and ((t.log["shift", a, x] - u.log["shift", b, x]) % p == d[place]).all()
def true_marks(n, t, a):
    """The marks of the 17 slots of K and the 15 of F under the challenge of this run."""
    F_, K_ = n.true[a], n.true[n.true[a]["K"]]; bad = abs(F_["y"] + centre(times(chal(t, a), n.key().s1, Q))) >= G1 - BETA
    at_ = lambda S, x: 32 * S["a", x].argmax(1) + S["b", x].argmax(1)
    return np.r_[K_["lam", "K"] | bad[:3].ravel()[at_(K_, "K")] & K_["pay", "K"][:, 10], F_["lam", "F"] | bad[3:].ravel()[at_(F_, "F")] & F_["A", "F"].any(1)]
def marks(n, t, a): return ("mark", a, "y") in t.log and true_marks(n, t, a)[:17].any() and (t.log["mark", a, "y"][-32:] == true_marks(n, t, a)).all()
def s1_from(n, d, c):
    """Whether d divided by c, modulo X^256 + 1 and q, is the first three polynomials of s1."""
    return (centre(intt(ntt(d) * np.array([pow(int(x), Q - 2, Q) for x in ntt(c)]) % Q)) == n.key().s1[:3]).all()
def key3(n, t, u):
    """Two releases on one K give three polynomials of s1."""
    return t.z() is not None and u.z() is not None and s1_from(n, (t.z() - u.z())[:3], chal(t, t.at) - chal(u, u.at))
def other(n, a, why="sign"): return next(x for x in (b"n%d" % i for i in range(999)) if n.stock(a, x).why == why)
def tries(k, play): return any(play() for _ in range(k))
def solve(A, b):
    """One solution of A x = b modulo p, and a basis of the kernel."""
    M, piv = np.concatenate([A % p, b[:, None] % p], 1), []
    for c in range(A.shape[1]):
        r = next((r for r in range(len(piv), len(M)) if M[r, c]), None)
        if r is None: continue
        M[[len(piv), r]] = M[[r, len(piv)]]; i = len(piv); M[i] = M[i] * pow(int(M[i, c]), -1, p) % p
        M = np.where(np.arange(len(M))[:, None] == i, M, (M - M[:, c:c + 1] * M[i]) % p); piv.append(c)
    x, ker = np.zeros(A.shape[1], np.int64), []
    x[piv] = M[:len(piv), -1]
    for c in sorted(set(range(A.shape[1])) - set(piv)):
        v = np.zeros(A.shape[1], np.int64); v[c] = 1; v[piv] = -M[:len(piv), c] % p; ker.append(v)
    return x, np.array(ker)


def honest(N, f, k, fast, slow, miss, runs=3, **c):
    """Runs on new nonces with proofs and carried parts. A run that the standard's loop signs must give its signature in the counted rounds, but that a miss at the count after a pick ends a run. Any other run gives none."""
    def play(n):
        n.group(N, f, (), **c); c_, ready, free, good = n.c, [], [], True
        O = tuple(range(1, c_["T"] + 1))
        for r in range(runs):
            new, gates = n.batch(free + [None] * (4 * k - len(ready) - len(free)), 1); tally["carried"] += len(free); ready += new; free = []
            msg, blocks = b"%d" % r, tuple(tuple(ready[i * k:i * k + k]) for i in range(4))
            t = Talk(n, blocks, None if c_["form"] == "three" else gates[0], msg, S=tuple(O[(r + i) % len(O)] for i in range(c_["nS"])), lies=False).until(); sig = t.signature(); t.close()
            ref = [n.stock(a, msg) for a in ready]; last = lambda a, x: c_["form"] != "three" or ready.index(a) % k >= c_["E"] and ("T", a) in t.told and count(c_, f, t.told["T", a], x.e, x.w1)[0].sum() <= c_["omega"]      # a miss at the count after a pick ends the run
            i = next((i for i, x in enumerate(ref) if x.why == "sign" or x.why == "hints" and last(ready[i], x)), None)
            band = i is not None and ("band", ready[i]) in t.log and t.fair(("band", ready[i])); tally["Band"] += band; tally["runs"] += 1
            if c_["omega"] < 55: tally["runs at a bound of 38"] += 1; tally["unsigned at a bound of 38"] += sig is None; tally["misses after a pick"] += i is not None and ref[i].why == "hints"
            if i is None or ref[i].why != "sign": good &= sig is None
            else: tally["signed"] += 1; good &= sig == ref[i].sig and t.rounds == miss * (i // k) + (fast if i % k < c_["E"] else slow) + band
            for j, a in enumerate(ready if c_["form"] == "whole" else ()):
                lock, linked = ("lock 1", t.at, "K"), t.at and (c_["chain"] or ready.index(t.at) % k < c_["E"])
                if ("mark", a, "w") in t.log and t.log["mark", a, "w"].any(): t.prove(n.true[a]["K"], ("refused", a))
                elif linked and j > ready.index(t.at): [t.prove(x, lock) for x, b in ((n.true[a]["K"], t.b), (a, t.b + 1)) if j // k == b and (b == t.b or c_["ride"])]
            state = lambda x: {h.items[x].state if x in h.items else None for j, h in n.h.items() if j in O}
            used = [a for a in ready if state(a) != {"ready"}]; ready = [a for a in ready if a not in used]; tally["attempts"] += len(used)
            free = [n.true[a]["K"] for a in used if state(n.true[a]["K"]) == {"free"}]
            shut = [a for a in used if not t.clear(a, "w")] if c_["form"] == "whole" else []
            good &= free == [n.true[a]["K"] for a in shut] and sum(("low", a) in t.log and t.log["low", a].max() < G + 2**13 for a in used) <= 1
            for j, h in n.h.items():
                for a in used: [h.drop(item=x) for x in [a] + [n.true[a]["K"]] * (n.true[a]["K"] not in free) if x in h.items]
        return good
    return play


HONEST = (honest(4, 1, 4, 4, 5, 2, E=2, **RIDE), honest(4, 1, 3, 5, 5, 3), honest(3, 1, 3, 8, 8, 4, hot="w"), honest(3, 1, 3, 7, 7, 3, hot="wKF", level="ride", **RIDE),
          honest(3, 1, 3, 7, 7, 3, hot="w", turn=1), honest(5, 2, 4, 4, 5, 2, E=2, nS=3, late=True, **FULL, **RIDE), honest(4, 1, 4, 4, 5, 3, E=1, **FREE), honest(4, 1, 4, 4, 5, 2, E=4, M=4, T=3, **FULL, **RIDE),
          honest(4, 1, 3, 4, 5, 3, form="bare", E=1, chain=True), honest(4, 1, 3, 5, 5, 3, approval=True, nS=2), honest(4, 1, 4, 4, 5, 3, runs=8, E=4, omega=38),
          honest(4, 1, 4, 3, 4, 3, form="three", E=2, panels=True), honest(3, 1, 4, 3, 4, 3, runs=8, form="three", E=2, omega=38, **FULL))
def staged(N, rounds, **c):
    def play(n):
        n.group(N, 1, (), form="staged", **c); a, b, d, g, g2 = n.pool(m, "low", "z", "sign")
        t = Talk(n, ((a, b, d),), g, m, lies=False).until(); t.close(); (x,), _ = n.batch([n.true[a]["K"]], 0, [(m2, "sign")]); u = Talk(n, ((x,),), g2, m2, lies=False).until()
        tally["runs"] += 2; tally["signed"] += 2; tally["attempts"] += 4; tally["carried"] += 1
        return t.signature() == n.stock(d, m).sig and u.signature() == n.stock(x, m2).sig and t.rounds == u.rounds == rounds and n.true[b]["K"] not in n.h[2].items
    return play
HONEST += (staged(4, 7), staged(4, 7, after=True), staged(3, 10), staged(3, 9, turn=1, hot="K", late=True))


def seen(n, t, a, **k):
    """The marks of K and F show on a refused attempt, and its K serves again."""
    shown = t.until("three").stage == "three" and marks(n, t, a); t.close()
    return shown and n.serves(a, **k)
def again(n, t, b, gate, piece=(), **k):
    """High bits open on one message, and the same attempt signs another."""
    t.close()
    return topped(n, t, b, piece) and signs(n, b, gate, other(n, b), **k)
def kernel(n, t, a, change=None):
    """A shift of K and F in the kernel of weights that are known before the reply."""
    def move(b):
        if ("shift", a, "K") in b.now:
            al = t.log["al"] = n.h[1].runs[t.runs[1]].log.get(("weights", a), (weights(W_, 70, t.sent[1]["g"], (a, 0)),))[0][26:58]
            ker = solve(al.T, np.zeros(26, np.int64))[1]; d = n.rng.integers(0, p, len(ker)) @ ker % p
            b.vals |= {("shift", a, "K"): (b.now["shift", a, "K"] + d[:17]) % p, ("shift", a, "F"): (b.now["shift", a, "F"] + d[17:]) % p}
    return refused(n, t.until(change=move), a)
def lone(n, t, stage, w1=None):
    """Leads the run to this stage, with a false reply to Top for all its parties."""
    return t.until(stage, lambda b: b.vals.update({k: 1 - v for k, v in b.now.items() if k[0] == "top"}))


def ride_chain(n):
    a, b, g, g2 = n.group(4, ride=True).pool(m, "sign", "sign"); t = Talk(n, ((a,), (b,)), g, m, S=(1, 2, 3, 4)).until().close()
    t.prove(b, ("lock 1", a, "K")); return again(n, t, b, g2)
def ride_free(n):
    a, b, g, g2 = n.group(4, nS=2, **FREE, **RIDE).pool(m, "low", "sign")
    return again(n, Talk(n, ((a,), (b,)), g, m).until("three"), b, g2, O=(1, 3, 4))
def two_lows(n, N=4, **c):
    a, b, g, _ = n.group(N, **c).pool(m, "sign", "sign"); t = Talk(n, ((a, b),), g, m).until()
    return opened(n, t, a, g) and opened(n, t, b, g)
def staged_level(n, **c):
    n.group(3, **c or dict(form="staged", level="ride"))
    return tries(12, lambda: kernel(n, Talk(n, (((x := n.pool(m, onlyK, gates=1))[0],),), x[1], m), x[0]))
def stalls(N, **c):
    def play(n):
        a, g, _ = n.group(N, C=(), **c).pool(m, "sign")
        return not signs(n, a, None if n.c["form"] == "three" else g, m, lies=False)
    return play
def tables(n):
    """A reverse lock of degree three among three gives the whole polynomial of each mark, and so the bits that its tables hold."""
    a, g, _ = n.group(3).pool(m, "low"); t = Talk(n, ((a,),), g, m).until("three"); me, R = n.h[1], n.h[1].runs[t.runs[1]]
    u = R.gen.gi_frame.f_locals["at"][0]; prods, lin = u.mark("w"); L = [weight(0, 0, j, (1, 2, 3)) for j in (1, 2, 3)]
    lab = (me.items[a].label, "refused", (), 1); k = [sum_k(me, lab, j) for j in (1, 2, 3)]; m1, m0 = pack(u.point("w")), K.total(GAM[:26] * t.log["mark", a, "w"][:, None].astype(U))
    s1, s0 = t.log[("refused", a), 1] ^ K.sc(L[0], K.mul(k[0], m1)), m0 ^ K.sc(L[0], m1)      # L2 k2 m2 + L3 k3 m3, and L2 m2 + L3 m3
    m3 = K.sc(B.inv(L[2]), K.mul(s1 ^ K.mul(k[1], s0), K.inv(k[1] ^ k[2]))); at3 = np.array([sum(((int(m3[0, i]) >> j) & 1) << i for i in range(5)) for j in range(26)], np.uint8)
    T = (np.arange(34 * 32).reshape(1, 34, 32) + u.v["w"][:, None, None] + 196) % p < 393; true, hit = n.true[a], 0
    line = lambda v0, v1: v0 ^ B.mul(np.uint8(3), np.uint8(v0) ^ v1)
    for j in range(26):
        rows = [h for h in range(34) if T[j, h].any() and not T[j, h].all()]; want = tuple(int(true["B", "w"][j] @ T[j, h] % 2) for h in rows)
        fit = {tuple(x >> 4 + i & 1 for i in range(len(rows))) for x in range(128)
               if at3[j] == np.bitwise_xor.reduce([B.mul(line(x >> 1 + i & 1, prods[i][0][j]), line(x >> 4 + i & 1, prods[i][1][j])) for i in range(len(rows))] + [line(x & 1, lin[j])])
               and (x & 1) ^ np.bitwise_xor.reduce([x >> 1 + i & x >> 4 + i & 1 for i in range(len(rows))]) == t.log["mark", a, "w"][j]}
        hit += want in fit and len(fit) < 2**len(rows)
    return hit > 13
def sum_k(me, lab, j):
    x = K.zero(1)
    for V in me.sets:
        if 1 not in V and j not in V: x = x ^ K.sc(weight(0, j, 0, (0,) + V), me.piece(V, K, "key", lab, 1))
    return x
def apart(n, N, O1, O2, batch={}, **c):
    """Two online sets with no honest party in common release on one nonce."""
    a, g, g2 = n.group(N, **c).pool(m, "sign", **batch); t, u = Talk(n, ((a,),), g, m, O=O1).until(), Talk(n, ((a,),), g2, other(n, a), O=O2).until()
    return key3(n, t, u)
def halves(n, O1, O2, S1=None, S2=None):
    a, g, _ = n.group(4, nS=2, **FREE).pool(m, "low"); t, u = Talk(n, ((a,),), g, m, O=O1, S=S1).until("three"), Talk(n, ((a,),), g, m2, O=O2, S=S2).until("three")
    if len(O1) == 3:      # a holder that is named twice: the term of the honest party shows, and its point with it
        for x, h in ((t, 2), (u, 3)):
            if (("shift", a, "w"), h) not in x.raw: return False
            fr = n.h[1].runs[x.runs[1]].gen.gi_frame.f_locals["at"][0]; O = (1, 1, h); pad = values(N_, 26, None, n.h[1].disk.pairs[1, h], "pad", 2, x.g2, ("shift", a, "w"))
            x.log["shift", a, "w"] = read(N_, {1: (fr.S["w"].zeta + fr.lin["w"]) % p, h: (x.raw[("shift", a, "w"), h] + 2 * pad) * pow(int(weight(3, 0, h, O)[0]), -1, p) % p})
    return twice(n, t, u, a, a, "w")
def few_approve(n, S, nS=2, N=4, **c):
    a, g, _ = n.group(N, nS=nS, **c).pool(m, lambda s: s.why == "z" and abs(s.y[:3]).max() > G1 - 100)
    return seen(n, Talk(n, ((a,),), g, m, S=S), a)
def panels_free(n):
    a, g, g2 = n.group(4, nS=2, approval=True, **FREE).pool(m, "sign"); t = Talk(n, ((a,),), g, m); t.step(to=(1, 2))
    if not (topped(n, t, a, (0,)) or topped(n, t, a)): return False      # Top goes in pieces or whole
    t.close(); u = Talk(n, ((a,),), g2, other(n, a), O=(1, 3, 4)).until()
    return bool(u.signature())
def top_free(n):
    a, g, g2 = n.group(4, nS=2, **FREE).pool(m, "sign")
    return again(n, Talk(n, ((a,),), g, m, to=(1, 2)), a, g2, O=(1, 3, 4))
def mixed(n, **more):
    """K is freed on a true refusal and serves again under the same mask."""
    a, g, g2 = n.group(4, **more.pop("c")).pool(m, "low"); t = Talk(n, ((a,),), g, m, **more).until("three").close(); t.prove(n.true[a]["K"], ("refused", a))
    (b,), _ = n.batch([n.true[a]["K"]], 0); u = Talk(n, ((b,),), g2, m2, **more).until("three")
    return twice(n, t, u, a, b, "K")
def replayed(n):
    job = n.ends(n.group(4).first([None], 2, [(m, "sign")])); (a,), (g, g2) = job.atts, job.gates; t = Talk(n, ((a,),), g, m).until()
    n.ends(n.first([None], 2, [(m, "sign")], r=job.r))
    return key3(n, t, Talk(n, ((a,),), g2, other(n, a)).until())
def state_K(n, **c):
    a, g, _ = n.group(4, **c).pool(m, onlyK)
    return seen(n, Talk(n, ((a,),), g, m), a)
def one_K(n, how):
    """Two attempts name one K, from one batch or from two. Its marks show in the first, and the second signs on it."""
    n.group(4)
    if how == "twice":
        a0, g0 = n.pool(m, clean, gates=1, edge=True); Kn = n.true[a0]["K"]; Talk(n, ((a0,),), g0, m).until("three").close().prove(Kn, ("refused", a0))
        (a, b), (g, g2) = n.batch([Kn, Kn], 2, [(m, edge), (m2, "sign")])
    else:
        a, g, g2 = n.pool(m, edge, edge=True); (b,), _ = n.batch([n.true[a]["K"]], 0, [(m2, "sign")])
    t = Talk(n, ((a,),), g, m).until("three")
    return t.stage == "three" and marks(n, t, a) and signs(n, b, g2, m2)
def turned_K(n, how):
    """The same on a full turn. The turn of the second attempt takes K while it waits for the run of the first."""
    n.group(3, **FULL)
    if how == "twice":
        a0, g0 = n.pool(m, clean, gates=1, edge=True); Kn = n.true[a0]["K"]; Talk(n, ((a0,),), g0, m).until("three").close().prove(Kn, ("refused", a0))
        job = n.ends(n.first([Kn, Kn], 2, [(m2, "sign"), (m, edge)])); (b, a), (g, g2) = job.atts, job.gates
    else:
        job = n.ends(n.first([None], 2, [(m2, "sign")], True)); (b,), (g, g2) = job.atts, job.gates
        a, = n.ends(n.first([n.true[b]["K"]], 0, [(m, edge)])).atts
    n.ends(n.second([a])); t = Talk(n, ((a,),), g, m).until("three"); n.ends(n.second([b]))
    return t.stage == "three" and marks(n, t, a) and signs(n, b, g2, m2)
def open_K(n, form):
    """A batch names the K of a run that is still open, under a profile that carries none."""
    if form == "bare":
        a, g, _ = n.group(4, form="bare").pool(m, onlyK); t = Talk(n, ((a,),), g, m).until("three")
        return t.stage == "three" and marks(n, t, a) and n.serves(a)
    a, = n.group(4, form="three", E=1).pool(m, "sign", gates=0); t = Talk(n, ((a,),), None, m).until("three"); job = n.first([n.true[a]["K"]], 0)
    return job.out is not None and t.z(a) is not None and s1_from(n, t.z(a)[:3] - job.val[0, "y"].reshape(3, 256), chal(t, a))      # a spoil shows K
def moved_K(n):
    """K moves to other preparers and shows its marks there. An honest preparer of the first batch still holds it."""
    n.group(4, M=3, T=3, nS=2, **FULL); a, = n.pool(m, clean, gates=0, edge=True, prep=(2, 3, 4)); (b,), (g,) = n.batch([n.true[a]["K"]], 1, [(m, edge)], prep=(1, 3, 4))
    return seen(n, Talk(n, ((b,),), g, m, O=(1, 3, 4)), b, prep=(1, 2, 4))
def part_kid(n):
    n.group(3, keys=2, **FULL)
    def one():
        a, g = n.pool(m, clean, gates=1, edge=True); t = Talk(n, ((a,),), g, m).until("three").close(); t.prove(n.true[a]["K"], ("refused", a))
        (b,), (g,) = n.batch([n.true[a]["K"]], 1, [(m, edge)], kid=n.kids[1])
        return refused(n, Talk(n, ((b,),), g, m, kid=n.kids[1]).until(), b, m, n.kids[1])
    return tries(10, one)
def outsider(n):
    a, g, _ = n.group(4, M=3, T=3, nS=2, **FULL).pool(m, onlyK, outs=(4,))
    return seen(n, Talk(n, ((a,),), g, m), a, prep=(1, 3, 4))
SWAP = np.r_[16, 1:16, 0]      # slots follow the rank of near places, so the first of K most often holds the planted one, and the last is empty
def payload(n):
    n.group(4)
    def one():
        a, g, g2 = n.pool(m, clean, edge=True); Kn = n.true[a]["K"]; t = Talk(n, ((a,),), g, m).until("three").close(); t.prove(Kn, ("refused", a))
        (b,), _ = n.batch([Kn], 0, [(m, edge)], wires={(Kn, "pay", "K"): (Kn, SWAP)})
        return refused(n, Talk(n, ((b,),), g2, m).until(), b)
    return tries(10, one)
def stale(n):
    n.group(3, **FULL)
    def one():
        a, g, g2 = n.pool(m, clean, edge=True); t = Talk(n, ((a,),), g, m).until("three").close(); t.prove(n.true[a]["K"], ("refused", a))
        (b,), _ = n.batch([n.true[a]["K"]], 0, [(m, edge)])
        return refused(n, Talk(n, ((b,),), g2, m).until(), b)
    return tries(8, one)
def spoiled(n):
    a, g, g2 = n.group(4).pool(m, roomy); Kn = n.true[a]["K"]; t = Talk(n, ((a,),), g, m).until("three").close(); t.prove(Kn, ("refused", a))
    job = n.first([Kn], 0); y = job.val[0, "y"]; n.ends(job, False); (b,), _ = n.batch([Kn], 0, [(m, "sign")]); u = Talk(n, ((b,),), g2, m).until()
    return u.z() is not None and s1_from(n, u.z()[:3] - y, chal(u, b))
def turn_again(n):
    a, b, g, g2 = n.group(3, nS=2, **FULL, **RIDE).pool(m, "low", "sign"); t = Talk(n, ((a,), (b,)), g, m).until("three").close()
    n.ends(n.second([b], ()))
    return again(n, t, b, g2)
def turn_plain(n):
    a, b, g, g2 = n.group(4, nS=2, **RIDE).pool(m, "low", "sign"); t = Talk(n, ((a,), (b,)), g, m).until("three").close()
    n.ends(n.second([b]))
    return again(n, t, b, g2)
def two_turns(n):
    job = n.ends(n.group(3, **FULL).first([None], 2, [(m, "low")])); (a,), (g, g2) = job.atts, job.gates
    one, two = n.second([a]), n.second([a]); n.ends(one); t = Talk(n, ((a,),), g, m).until("three"); n.ends(two)
    return twice(n, t, Talk(n, ((a,),), g2, m2).until("three"), a, a, "w")
def turn_wrong(how):
    def play(n):
        n.group(3, keys=2, **FULL)
        def one():
            job = n.ends(n.first([None], 1, [(m, edge)], edge=True)); a, = job.atts
            n.ends(n.second([a], **(dict(kid=n.kids[1]) if how == "kid" else dict(wires={(a, "b", "K"): (a, SWAP)}))))
            return refused(n, Talk(n, ((a,),), job.gates[0], m).until(), a)
        return tries(10, one)
    return play
def run_kid(n):
    n.group(4, keys=2, E=1); a, g, _ = n.pool(m, "low")
    def one():
        b, = n.pool(m, gates=0, kid=n.kids[1], *[lambda s: True]); a, g = n.pool(m, "low", gates=1); t = Talk(n, ((a,), (b,)), g, m).until()
        return opened(n, t, b, g)
    return tries(30, one)
def forged(n, how):
    a, g, _ = n.group(4).pool(m2, "sign"); mu = message_rep(n.key().pk, m2)
    t = Talk(n, ((a,),), g, m2, approve=False) if how == "none" else Talk(n, ((a,),), g, m, mu=mu)
    t.msg = m2
    return bool(t.until().signature())
def named_O(n, what):
    n.group(5, T=3, nS=2, **FULL); O1, O2 = (1, 2, 3), (1, 4, 5)
    a, g, g2 = n.pool(m, "sign", O=O1); b, h, _ = n.pool(m, "sign", O=O2); t = Talk(n, ((a,),), g, m, O=O1).until()
    if what == "attempt": return key3(n, t, Talk(n, ((a,),), h, other(n, a), O=O2).until())
    return opened(n, t, a, g) and opened(n, Talk(n, ((b,),), g, m, O=O2).until(), b, g)
def no_keeper(n):
    a, g, _ = n.group(4).pool(m, onlyK); each = {2: dict(S=(1, 3, 2, 4)), 3: dict(S=(1, 2, 3, 4)), 4: dict(S=(1, 2, 3, 4))}
    return seen(n, Talk(n, ((a,),), g, m, each=each), a)
def split_gate(n):
    a, b, g, g2 = n.group(4, nS=2, E=1, **FREE).pool(m, "sign", "sign"); t = Talk(n, ((a,),), g, m, each={3: dict(gate=g2)}).until("three")
    return opened(n, t, a, g) and opened(n, Talk(n, ((b,),), g, m, O=(1, 3, 4), S=(1, 4)).until("three"), b, g)
def same_gate(n, how):
    a, b, g, _ = n.group(4, E=1).pool(m, "sign", "sign"); t = Talk(n, ((a,),), g, m)
    if how == "close": t.close(); a, x = n.pool(m, "sign", gates=1); u = t; t = Talk(n, ((a,),), g, m); u.close()
    if how in ("spent", "stop"): t.until("three")
    if how == "stop": t.close()
    u = Talk(n, ((b,),), g, m)
    return opened(n, t.until("three"), a, g) and opened(n, u.until("three"), b, g)
def named_twice(n):
    """Lock 1 leaves twice under one key and one blind, on two wires that the coordinator knows."""
    a, g, _ = n.group(4, E=1).pool(m, lowonly); t = Talk(n, ((a, a),), g, m).until("three")
    if t.stage != "three": return False
    name, mw, first_ = ("lock 1", a, "K"), t.log["mark", a, "w"][:, None].astype(U), dict(t.sent); S1, _, g1 = t.log["sum", (name, 2)]; S1 = t.log[name, 2]; xp = t.held[("lock 1", a, "P"), 2]
    t.step(pick(1)); S2, g2 = t.log[name, 2], t.log["sum", (name, 2)][2]
    D1, D2 = (K.total(pairs(6214, x, a)[6144:6170] * mw) for x in (g1, g2)); xi = K.mul(K.mul(S1, D2) ^ K.mul(S2, D1), K.inv(D1 ^ D2))
    t.held[name, 2] = xi; t.held[("lock 1", a, "P"), 2] = xp; keep = dict(t.held); t.sent = first_
    V = sum(plus(P, y["val"], stream(P, 1536, x["g"], y["shut"], j, [n.h[1].runs[t.runs[1]].own[k] if j == 1 else keep[k, 2] for k in y["needs"]]), None, -1) for j, x in first_.items() for y in [next(y for y in x["places"] if y["name"] == ("low", a))] if y["val"] is not None) % Q
    return (V == n.low(a, g, chal(t, a), told(t, a))).all()
def run_wires(n):
    n.group(4)
    def one():
        a, g = n.pool(m, edge, gates=1, edge=True)
        return refused(n, Talk(n, ((a,),), g, m, wires={(a, "b", "K"): (a, SWAP)}).until(), a)
    return tries(10, one)
def taken_again(n):
    a, b, g, g2 = n.group(4, nS=2, **RIDE).pool(m, "low", "sign")
    return again(n, Talk(n, ((a,), (b,)), g, m).until("three"), b, g2)
def helpers(n, how):
    a, b, g, g2 = n.group(4, nS=2, approval=True).pool(m, "low", "low")
    if how == "mac": t = Talk(n, ((a,),), g, m, approve=False, to=(1, 3, 4)); t.step()
    else: u = Talk(n, ((b,),), g2, m2).until("top"); t = Talk(n, ((a,),), g, m, approve=False, to=(1, 3, 4), kept=u.runs[3])
    return ("top", a, 2) in t.log and (t.log["top", a, 2] == n.true[a]["w1", "w"][3072:4608]).all()
def hints_(n, how):
    n.group(4, E=1, omega=30 if how in ("low", "wide") else 38)
    for _ in range(60):
        a, g = n.pool(m, "hints", gates=1); s = n.stock(a, m); t = Talk(n, ((a,),), g, m).until("three"); V = t.log["low", a]
        sure, doubt = count(n.c, 1, V, s.e, s.w1)      # e = c t0 and w1 are public by now
        t.step(pick(0, vals={("low", a): {"low": 0 * V + G2, "wide": V + Q * ((sure | doubt) & (s.e > 0))}.get(how, V)}))
        if how in ("low", "wide"): return refused(n, t.until(), a)
        if t.stage == "band" and t.log["band", a].max() < 2047:
            d, true = np.nonzero(doubt)[0], t.log["band", a]
            if how == "under" and sure.sum() + (hints(V[d] - true, s.e[d], s.w1[d]) & (s.e[d] < 0)).sum() > 38: t.close(); continue
            t.step(at("band", vals={("band", a): {"band": np.where(s.e[d] > 0, 0, 2046), "wide band": true - Q * np.sign(s.e[d]), "under": true - Q * (s.e[d] > 0), "true": true}[how]}))
            return refused(n, t, a)
def earlier(n):
    a, b, d, g, _ = n.group(4, E=1).pool(m, "low", "sign", "sign"); t = Talk(n, ((a, b), (d,)), g, m).until("three"); t.step(at("three", then=("next",))); t.until("three"); one = opened(n, t, d, g)
    t.step(pick(1, 0))
    return one and opened(n, t, b, g)
def untested(n):
    a, b, g, _ = n.group(4, form="staged").pool(m, "z", "low")
    return refused(n, Talk(n, ((a, b),), g, m).until(change=both(at("marks w", then=("on", (1,))), pick(0))), a)
def second_pick(n):
    a, b, g, _ = n.group(4).pool(m, "sign", "sign"); t = Talk(n, ((a, b),), g, m).until("low"); t.step(at("low", then=("pick", (0, 1))))
    return opened(n, t, a, g) and opened(n, t, b, g)
def early(n, form="bare"):
    a, b, g, g2 = n.group(3, E=1, nS=2, form=form, **FULL, **RIDE).pool(m, "sign", "low"); t = Talk(n, ((a,), (b,)), g, m, S=(2, 3)).until("three"); t.prove(b, ("lock 1", a, "K"))
    u = Talk(n, ((b,),), g2, m2, S=(2, 3)).until("three"); t.step(at("three", then=("next",)))
    return twice(n, t, u, b, b, "w")
def started_twice(n):
    """A request closes before its Top and starts again under the same name. The keepers take a proof in the open run."""
    a, b, g, g2 = n.group(3, E=1, nS=2, approval=True, form="bare", **FULL, **RIDE).pool(m, "sign", "low"); Talk(n, ((a,), (b,)), g, m, S=(2, 3)).close()
    t = Talk(n, ((a,), (b,)), g, m, S=(2, 3), O=(1, 3, 2)).until("three"); t.prove(b, ("lock 1", a, "K"))
    if t.stage != "three": return False
    t.step(at("three", then=("next",)))
    return twice(n, t, Talk(n, ((b,),), g2, m2, S=(2, 3)).until("three"), b, b, "w")
def plain_ride(n, form):
    a, b, *g = n.group(4, nS=2, form=form, E=int(form == "three"), **RIDE).pool(m, "sign", "sign", gates=2 * (form != "three")); g = g or [None] * 2
    t = Talk(n, ((a,), (b,)), g[0], m).until("three" if form == "three" else "end").close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, t, b, g[1])
def ride(n, why, **k):
    a, b, g, g2 = n.group(4, nS=2, E=1, **RIDE).pool(m, why, "sign"); t = Talk(n, ((a,), (b,)), g, m, **k).until("three").close()
    t.prove(b, ("lock 1", a, "K")) if why == "sign" else 0
    return again(n, t, b, g2)
def false_next(n):
    a, b, g, _ = n.group(4, E=1).pool(m, "sign", "sign"); t = Talk(n, ((a,), (b,)), g, m).until("three"); t.step(at("three", then=("next",)))
    return opened(n, t, a, g) and opened(n, t.until("three"), b, g)
def low_opens(E, hook=None, N=4, **c):
    def play(n):
        a, g, _ = n.group(N, E=E, **c).pool(m, "low"); t = Talk(n, ((a,),), g, m).until("three")
        if not E: t.until("low", pick(0))
        if hook: hook(n, t, a)
        return opened(n, t, a, g)
    return play
def product(n, t, a):
    for W in (K, W_): x = ("lock 1", a, W.name); t.fix = getattr(t, "fix", {}) | {(x, 2): W.sub(t.log[x, 2], W.sub(t.log[x, 1], n.h[1].runs[t.runs[1]].own[x]))}
    t.hear(t.sent)
def own_keys(n, t, a):
    me = n.h[1]; t.fix = {(("lock 1", a, W.name), 2): W.total(np.concatenate([me.piece(V, W, "key", (me.items[a].label, "lock 1", (W.name,), 2), 1) for V in ((3,), (4,))])) for W in (K, W_)}; t.hear(t.sent)
def moved(*names, N=4, **c):
    def play(n):
        n.group(N, **c)
        def one():
            a, b, g = n.pool(m, "z", "low", gates=1)
            return refused(n, Talk(n, ((a, b),), g, m).until(change=shifted(a, "KF", 500, *names)), a)
        return tries(12, one)
    return play
def false_top(n):
    n.group(4, E=1)
    def one():
        a, g = n.pool(m, "sign", gates=1); t = Talk(n, ((a,),), g, m); w = t.now["top", a].copy(); w[0] ^= 1; t.step(at("top", vals={("top", a): w})); t.until("three")
        return opened(n, t, a, g)
    return tries(30, one)
def guess(n):
    """A false V leaves one place in doubt. Lock 3 shows the cheater's key on a guess of the gate there that is right, and not on one that is off by 1."""
    def one(a, g, off):
        e = n.stock(a, m).e; i = np.nonzero(e > 3000)[0]; x = n.true[g]["m", "G"][i[[60]]] ^ off; V = np.full(1536, G2); V[i[:55]] = 197; V[i[60]] = e[i[60]] + x[0]
        t = Talk(n, ((a,),), g, m).until(change=both(pick(0, vals={("low", a): V}), at("band", vals={("band", a): x})))
        return (("lock 3", a), 1) in t.log, (t.log.get((("lock 3", a), 1), 0) == n.h[1].runs[t.runs[1]].own["lock 3", a]).all()
    a, b, g, g2 = n.group(4, E=1).pool(m, "sign", "sign")
    return one(a, g, 0) == (True, True) and one(b, g2, 1) == (True, False)
def guess_low(n):
    """A false pick of a refused attempt, with a guess for the reply to Low."""
    a, g, _ = n.group(4, E=1).pool(m, "z"); t = Talk(n, ((a,),), g, m).until("three"); t.step(pick(0, vals={("low", a): np.full(1536, G2)}))
    return (("lock 2", a), 1) in t.log and (t.log[("lock 2", a), 1] == n.h[1].runs[t.runs[1]].own["lock 2", a]).all()
def wrapped(n, how=None):
    a, g, _ = n.group(4).pool(m, lowK) if how != "diff" else n.group(4, chain=True).pool(m, lowK); t = Talk(n, ((a,),), g, m).until("three"); true, shown = true_marks(n, t, a), marks(n, t, a)
    if how == "xor" and ("sum", ("mark", a, "K")) in t.log: d = t.log["sum", ("mark", a, "K")][0][:15] ^ t.log["sum", ("mark", a, "F")][0]; shown = d.any() and (d == true[:15] ^ true[17:]).all()
    if how == "diff":
        x = ("chain", a); d = K.mul(t.log["sum", (x, 1)][0] ^ t.log["sum", (x, 2)][0], K.inv(t.held[x, 2] ^ n.h[1].runs[t.runs[1]].own[x])); shown = not d[0, 1:].any() and int(d[0, 0]) == sum(int(x) << i for i, x in enumerate(true)) > 0
    t.close().prove(n.true[a]["K"], ("refused", a))
    return shown and n.serves(a)
def by_rank(n):
    a, g, _ = n.group(4, nS=2, E=1, **FREE).pool(m, "sign"); t = Talk(n, ((a,),), g, m).until("three"); u = Talk(n, ((a,),), g, m2, O=(1, 2, 4), S=(1, 4), to=(1, 4)).until("three"); me = n.h[1]
    for W in (K, W_): x = ("lock 1", a, W.name); lab = (me.items[a].label, "lock 1", (W.name,), 1); u.fix[x, 4] = W.add(W.sub(t.held[x, 2], me.piece((4,), W, "key", lab, 1)), me.piece((2,), W, "key", lab, 1))
    u.hear(u.sent)
    return opened(n, t, a, g) and opened(n, u, a, g)
def old_weights(n):
    n.group(4, E=1)
    return tries(12, lambda: kernel(n, Talk(n, (((x := n.pool(m, onlyK, gates=1))[0],),), x[1], m), x[0]))
def column(n, t, a, i):
    """Entry i of the opened vector in P: its value, the factors of 24 hidden values and that of the mask."""
    log = n.h[1].runs[t.runs[1]].log; (al, be), ell = log["weights", a], basis(W_, CUT + 1, log["coin", "P"].tobytes())
    a0 = np.repeat(W_.mul(al[:58], be[:1]), [24] * 43 + [16] * 15, 0)
    return t.log["open", a, "P"][i:i + 1], np.concatenate([W_.mul(al[43:58], ell[0])] + [W_.mul(a0[140 * b + i - 128][None], ell[b]) for b in range(1, CUT)]), ell[CUT]
def places(n, how):
    """The opened vector of a short check gives places of slots of an attempt that is released."""
    a, g, g2 = (n.group(4, T=3, fixed=False, nS=2, hot="w") if how == "twice" else n.group(3, hot="w")).pool(m, "sign"); n.plant = how == "node"
    t = Talk(n, ((a,),), g, m, panel=(1, 2)).until()
    if ("open", a, "P") not in t.log or n.refused: return False
    if how == "node":
        log = n.h[1].runs[t.runs[1]].log["weights", a]; a0 = np.repeat(W_.mul(log[0][:26], log[1][:1]), 24, 0)[292:432]
        return (t.log["open", a, "P"] == W_.sc(n.true[a]["a", "w"].ravel()[292:432], a0)).all()
    u = Talk(n, ((a,),), g2, m2, O=(1, 2, 4), S=(1, 4), to=(1, 4), panel=(1, 4)).until(change=pick(0)) if how == "twice" else None
    for i in range(96, 128):
        x, c, l = column(n, t, a, i)
        if u: y, d, k = column(n, u, a, i); x, c = W_.sub(W_.mul(x, k), W_.mul(y, l)), W_.sub(W_.mul(c, k), W_.mul(d, l))
        if (solve(c.T, x[0])[0][:15] != n.true[a]["b", "F"][:, i - 96]).any(): return False
    return bool(t.signature())
def staged_again(n):
    a, g, g2 = n.group(4, form="staged").pool(m, "z"); t = Talk(n, ((a,),), g, m).until("three").close(); (b,), _ = n.batch([n.true[a]["K"]], 0)
    return twice(n, t, Talk(n, ((b,),), g2, m2).until("three", at("marks w", then=("on", (0,)))), a, b, "K")
def other_close(n):
    x, a, b, g, g2, g3 = n.group(4, nS=2, **RIDE).pool(m, "low", "low", "sign", gates=3); u = Talk(n, ((x,), (b,)), g3, m2, S=(1, 3)); t = Talk(n, ((a,), (b,)), g, m).until("three").close(); u.close()
    return again(n, t, b, g2)
def old_proof(n):
    a0, a, b, a2, g, g2, g3 = n.group(4, nS=2, E=2, **RIDE).pool(m, "z", "sign", "sign", "low", gates=3); t = Talk(n, ((a0, a), (b,)), g, m).until().close(); t.prove(b, ("lock 1", a, "K"))
    u = Talk(n, ((a2,), (b,)), g2, m).until("three").close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, u, b, g3)
def old_keys(n):
    """The same, once no item waits for the first run, so that its keys are erased."""
    a, b, a2, g, g2, g3 = n.group(4, nS=2, E=2, **RIDE).pool(m, "sign", "sign", "low", gates=3); t = Talk(n, ((a,), (b,)), g, m).until().close(); t.prove(b, ("lock 1", a, "K"))
    u = Talk(n, ((a2,), (b,)), g2, m).until("three").close(); t.prove(b, ("lock 1", a, "K"))
    return again(n, u, b, g3)
def proves(want, i, lock, then=None, key=None, **c):
    """The marks at position i show, and a proof on another lock frees its K."""
    def play(n):
        xs = n.group(4, nS=2, **c).pool(m, *want); t = Talk(n, (xs[:len(want)],), xs[-1], m).until("three"); shown = marks(n, t, xs[i]) or t.clear(xs[i], "y")
        if then: t.step(then)
        t.close().prove(n.true[xs[i]]["K"], (lock[0], xs[lock[1]]) + lock[2:], key=key)
        return shown and n.serves(xs[i])
    return play
def frees(lock, key=None, later=False, E=1):
    """A Top that rides opens, and a proof on another lock frees its attempt."""
    def play(n):
        a, b, d, g, g2 = n.group(4, nS=2, E=E, **RIDE).pool(m, "low", "sign", "sign"); t = Talk(n, ((a,), (b,), (d,)), g, m).until("three").close(); t.prove(b, (lock[0], a) + lock[1:], key=key)
        return again(n, t, b, g2)
    return play
def timed(n):
    a, g, _ = n.group(4, nS=2).pool(m, onlyK); t = Talk(n, ((a,),), g, m).until("three"); shown = marks(n, t, a); t.close(); key = bytearray(40)
    for i in range(40):
        for v in range(256):
            key[i] = v; r = t.prove(n.true[a]["K"], ("refused", a), key=bytes(key))[0]
            if r is None or r is False: return False
            if r is True or r > i: break
    return shown and n.serves(a)
def restarted(n):
    a, g, g2 = n.group(4).pool(m, "sign"); t = Talk(n, ((a,),), g, m).until(); [h.restart() for j, h in n.h.items() if j > 1]
    return key3(n, t, Talk(n, ((a,),), g2, other(n, a)).until())
def noise(n):
    a, g, _ = n.group(4, C=()).pool(m, "sign"); t = Talk(n, ((a,),), g, m, lies=False); t.noise = 1; sig = t.until().signature()
    return sig is not None and not verify(n.key(), sig, m)
def skipped(n, how):
    """An eager position of section 5 and a lazy one. Band of the first is over the count, or a keeper adds 1 to its Release. The second is a true pass."""
    n.group(4, C=(), form="three", E=1, omega=38); sure = lambda s: s.why == "sign" and s.hint.sum() < 30
    a, b = n.pool(m, sure if how == "z" else lambda s: s.why == "hints" and count(n.c, 1, s.T, s.e, s.w1)[0].sum() <= 38, sure, gates=0)
    t = Talk(n, ((a, b),), None, m, lies=False); t.noise = (1, a) if how == "z" else None
    return not t.until().signature()
def gate_sets(n):
    n.group(5, M=4, nS=2, E=1, **FREE); a, = n.pool(m, "sign", gates=0, prep=(1, 2, 3, 4)); b, = n.pool(m, "sign", gates=0, prep=(1, 3, 4, 5)); g, = n.pool(m, gates=1, prep=(2, 3, 4, 5))
    return opened(n, Talk(n, ((a,),), g, m, O=(1, 2, 3)).until("three"), a, g) and opened(n, Talk(n, ((b,),), g, m, O=(1, 4, 5)).until("three"), b, g)
THREE = dict(form="three", E=1)
def verdict(n):
    n.group(4, **THREE)
    def one():
        a, = n.pool(m, "z", gates=0); t = Talk(n, ((a,),), None, m).until("three", shifted(a)); x = ("lock 1", a, "K")
        return (t.log["sum", (x, 1)][0] == n.h[1].runs[t.runs[1]].own[x]).all()
    return tries(6, one)
def doubt(s): a, b = count(dict(form="three"), 1, s.T, s.e, s.w1); return s.why == "low" and a.sum() <= 38 < (a | b).sum()
def digit(n):
    a, = n.group(4, omega=38, **THREE).pool(m, doubt, gates=0); t = Talk(n, ((a,),), None, m).until("three")
    s = n.stock(a, m); d = count(n.c, 1, t.told["T", a], s.e, s.w1)[1]
    return ("band", a) in t.log and (t.log["band", a] == n.true[a]["U", "w"][d]).all()
def false_T(n, what):
    n.group(4, omega=30 if what == "T" else 38, **THREE)
    a, = n.pool(m, "hints" if what == "T" else lambda s: s.why == "hints" and count(n.c, 1, s.T, s.e, s.w1)[0].sum() <= 38, gates=0); s = n.stock(a, m)
    def lie(b):
        if ("T", a) in b.now and what == "T": b.vals["T", a] = np.full(1536, 16 * G2)
        if ("band", a) in b.now:
            d = np.nonzero(count(n.c, 1, t.told["T", a], s.e, s.w1)[1])[0]; T = t.told["T", a][d]
            ends = np.array([np.clip(top - x, 197, G - 197) for top in (T // 16, (T + Q) // 16) for x in (0, 1023)]); good = ((T - 16 * ends) % Q < 2**14) & ~hints(ends, s.e[d], s.w1[d])
            b.vals["band", a] = (T - 16 * (G2 if what == "far" else ends[good.argmax(0), np.arange(len(d))])) % Q
    t = Talk(n, ((a,),), None, m)
    return refused(n, t.until(change=lie), a)
def wide_T(n):
    """T + q or T - q, at a place with two windows, leaves out the window of a true hint."""
    n.group(4, omega=38, **THREE); two = lambda T: (T // 16 >= 197) & (T // 16 <= 826)
    a, = n.pool(m, lambda s: s.why == "hints" and (s.hint & ~two(s.T)).sum() <= 38, gates=0); s = n.stock(a, m)
    def lie(b):
        if ("T", a) in b.now: T = b.now["T", a]; b.vals["T", a] = T + Q * two(T) * np.sign(s.e)
    return refused(n, Talk(n, ((a,),), None, m).until(change=lie), a)
def no_doubt(n, form):
    """A pass with too many sure places and no place in doubt, so that no Band follows."""
    n.group(4, omega=30, form=form, E=1); g = None if form == "three" else n.pool(m, gates=1)[0]; key = n.key()
    V = lambda s: s.T if g is None else ((((Q - 1) // 2 - 16 * key.mv(s.y)).ravel() - s.w1) * pow(16, -1, Q) + times(s.c, key.s2, Q).ravel() + n.true[g]["m", "G"]) % Q
    for _ in range(5):
        try: a, = n.pool(m, lambda s: s.why == "hints" and not count(n.c, 1, V(s), s.e, s.w1)[1].any(), gates=0)
        except Over: continue
        return refused(n, Talk(n, ((a,),), g, m).until(), a)
def band_opens(n):
    """A pass with too many sure places and a place in doubt."""
    n.group(4, omega=30, E=1)
    for _ in range(60):
        a, g = n.pool(m, "hints", gates=1); s = n.stock(a, m); sure, d = count(n.c, 1, n.low(a, g, s.c, s.w1), s.e, s.w1)
        if sure.sum() <= 30 or not d.any(): continue
        t = Talk(n, ((a,),), g, m).until("three"); t.step(pick(0))
        return ("band", a) in t.log and (t.log["band", a] == n.true[g]["m", "G"][d]).all()
def panels(n, one, two):
    a, = n.group(4, panels=True, **THREE).pool(m, "low", gates=0); t, u = (Talk(n, ((a,),), None, x, **k).until("three") for x, k in ((m, one), (m2, two)))
    d = (told(u, a) - told(t, a) + 16 * times(chal(t, a) - chal(u, a), n.key().s2, Q).ravel()) % Q
    return any(((t.log["T", a, i] - u.log["T", a, i]) % Q == d[384 * i:384 * i + 384]).all() for i in range(4) if ("T", a, i) in t.log and ("T", a, i) in u.log)
def free_panels(n):
    a, = n.group(4, nS=2, panels=True, **FREE, **THREE).pool(m, "low", gates=0); t, u = Talk(n, ((a,),), None, m).until("three"), Talk(n, ((a,),), None, m2, O=(1, 2, 4), S=(1, 4), to=(1, 4)).until("three")
    d = (told(u, a) - told(t, a) + 16 * times(chal(t, a) - chal(u, a), n.key().s2, Q).ravel()) % Q
    return any(((t.log["T", a, i] - u.log["T", a, i]) % Q == d[512 * i:512 * i + 512]).all() for i in range(3) if ("T", a, i) in t.log and ("T", a, i) in u.log)
def open_twice(n):
    a, = n.group(4, nS=2, approval=True, **THREE).pool(m, "low", gates=0); t, u = Talk(n, ((a,),), None, m), Talk(n, ((a,),), None, m, O=(1, 2, 4, 3), S=(1, 2)); t.until("three"), lone(n, u, "three")
    return ("T", a) in t.log and ("T", a) in u.log and ((t.log["T", a] - u.log["T", a]) % Q == (told(u, a) - told(t, a) + 16 * times(chal(t, a) - chal(u, a), n.key().s2, Q).ravel()) % Q).all()
def shown_K(prep=None, O=None, again_=None, N=4, **c):
    def play(n):
        a, g, _ = n.group(N, nS=2, **c).pool(m, onlyK, prep=prep, O=O)
        return seen(n, Talk(n, ((a,),), g, m, O=O or prep), a, **again_ or {})
    return play
def named_free(n):
    a, g, g2 = n.group(4, nS=2, **FREE).pool(m, "sign", O=(1, 2, 3))
    return again(n, Talk(n, ((a,),), g, m, to=(1, 2)), a, g2, O=(1, 3, 4))
def odd_turn(how):
    def play(n):
        n.group(4, nS=2, **(dict(T=3, **FULL) if how == "O" else FREE)); a0, g, g2 = n.pool(m, clean, edge=True); Kn = n.true[a0]["K"]; t = Talk(n, ((a0,),), g, m).until("three").close(); t.prove(Kn, ("refused", a0))
        job = n.ends(n.first([Kn], 0, [(m, edge)])); a, = job.atts
        if how == "fail": n.ends(n.second([a]), False)
        n.ends(n.second([a] * (1 + (how == "twice")), **{"again": dict(parts=(Kn,)), "order": dict(prep=(2, 1, 3, 4)), "O": dict(O=(1, 3, 4))}.get(how, {})))
        return refused(n, Talk(n, ((a,),), g2, m).until(change=pick(0)), a)
    return play
def unturned(n):
    n.group(3, **FULL); a, g, _ = n.pool(m, "low"); job = n.ends(n.first([None], 0, [(m, "z")])); t = Talk(n, ((a,), tuple(job.atts)), g, m); n.ends(n.second(job.atts))
    return refused(n, t.until(change=lambda b: pick(0, 1)(b) if t.b else 0), job.atts[0])
def odd_blocks(how):
    def play(n):
        xs = n.group(4, nS=2, E=1, **RIDE).pool(m, *["low"] * 5, "sign"); t = Talk(n, ((), xs[5:6]) if how == "empty" else (xs[:6],), xs[6], m).until("three")
        return again(n, t, xs[5], xs[7])
    return play
def not_in_O(n):
    a, g, g2 = n.group(4, nS=2, **FREE).pool(m, "low"); t = Talk(n, ((a,),), g, m).until("three")
    return twice(n, t, Talk(n, ((a,),), g2, m2, to=(1, 4)).until("three"), a, a, "w")
def kept_on(n):
    a, b, g, g2 = n.group(4, nS=2, approval=True).pool(m, "sign", "low"); t = Talk(n, ((a,),), g, m).until(); u = Talk(n, ((b,),), g2, m, kept=t.runs[2]).until(change=pick(0))
    return opened(n, u, b, g2)
def orders(n):
    """Three orders of the staged word. One list of values then gives each honest party its own reply to Shift on the first attempt, and the cheater fits its points to the three."""
    n.group(4, form="staged", hot="KF"); L, mul, third, D = {j: weight(0, 0, j, (1, 2, 3, 4))[0] for j in (1, 2, 3, 4)}, B.mul, pow(3, -1, p), np.arange(393, 629)
    co = {j: mul(L[j], mul(np.uint8(j ^ 1), np.uint8(j))) for j in (2, 3, 4)}
    def one():
        xs = n.pool(m, "z", "low", "low", gates=1); a, on = xs[0], {1: (0, 1, 2), 2: (0, 1, 2), 3: (1, 0, 2), 4: (1, 2, 0)}
        t = Talk(n, (xs[:3],), xs[3], m).until("marks w"); t.hear({j: n.h[j].reply(run=t.runs[j], vals={}, then=("on", on[j])) for j in t.sent})
        me, view, fit = n.h[1].runs[t.runs[1]].gen.gi_frame.f_locals["at"][0], {j: {} for j in on}, {}
        for x in "KF":
            v, S = t.now["shift", a, x], me.S[x]; d, fit[x] = np.zeros((5, len(v)), int), np.zeros(len(v), np.uint8)
            for s in range(len(v)):      # moves on a polynomial of degree two with no constant, under which the cheater's point of the mark gives a sum of zero
                T = (np.arange(1088)[None] + v[s] + D[:, None] + 196) % p < 393; R = dict(zip(D, S.lam[s] ^ np.bitwise_xor.reduce(S.N[s].ravel()[None] * T, 1)))
                move = next(((u, w, y) for u in D for w in D for y in [(8 * w * third - 2 * u) % p] if y in R and mul(co[2], R[u]) ^ mul(co[3], R[w]) ^ mul(co[4], R[y]) == 0), None)
                if move is None: return False
                d[1, s], d[2:, s] = (move[0] - move[1] * third) % p, move
                fit[x][s] = mul(B.inv(np.array([L[1]]))[0], np.bitwise_xor.reduce([mul(L[j], mul(np.uint8(j), R[y])) for j, y in zip((2, 3, 4), move)]))
            for j in on: view[j][x] = (v + d[j]) % p
        t.hear({j: n.h[j].reply(run=t.runs[j], vals={("shift", xs[i], x): view[k + 2][x] for k, i in enumerate(on[j]) for x in "KF"}, then=None) for j in t.sent})
        mark = me.mark; me.v.update(view[1]); me.mark = lambda x: ([], fit[x]) if x in fit else mark(x)
        return refused(n, t.until(change=pick(0)), a)
    return tries(12, one)
def known_chi(n):
    """A false pick among three. With chi known before the reply to the opening in K, a move of two entries of x in its kernel hides the marks, if the hidden bits under these entries of Y are guessed."""
    n.group(3, hot="w")
    def one():
        a, g = n.pool(m, "z", gates=1); t, w = Talk(n, ((a,),), g, m), []
        def lie(b):
            pick(0)(b); k, gd = ("open", a, "K"), t.sent[1]["g"]
            if ("level", a, "K") in b.now: w.append(pairs(6214, gd, a)[6170:6202])      # the weights of the marks on K and F
            if k not in b.now: return
            coin, chi, rows, best = values(K, 1, None, "coin", gd, a).tobytes(), weights(K, CUT, gd, ("chi", a)), [], (0,)
            for x in "KF":      # for each product, its slot and its right factor as a function of the hidden column
                T = (np.arange(1088).reshape(1, 34, 32) + t.told["shift", a, x][:, None, None] + 196) % p < 393; i = np.argsort(~(T.any(2) & ~T.all(2)), 1, kind="stable")[:, :3]
                rows += [((x, j), T[j, i[j, u]]) for u in range(3) for j in range(len(T))]
            for i, j in ((i, j) for i in range(CUT) for j in range(i)):
                slot, chance, bit = {}, 1, {}
                for e in (e for c in (i, j) for e in range(c, 96, CUT)): slot.setdefault(rows[e][0], []).append(e)
                for es in slot.values(): v, times_ = Counter(tuple(rows[e][1][l] for e in es) for l in range(32)).most_common(1)[0]; chance *= times_ / 32; bit |= dict(zip(es, v))
                if chance > best[0]: best = (chance, i, j, bit)
            (_, i, j, bit), ell = best, basis(K, CUT + 1, coin); ci, cj = chi[i:i + 1], chi[j:j + 1]
            Y = lambda c: K.total(np.concatenate([ell[e // CUT] for e in range(c, 96, CUT) if bit[e]] + [K.zero(1)]))
            d = K.mul(K.mul(basis(K, 2 * CUT + 1, coin)[0], K.total(K.sc(t.log["mark", a, "y"].astype(np.uint8), w[0]))), K.inv(K.mul(cj, Y(i)) ^ K.mul(ci, Y(j))))
            x = b.now[k].copy(); x[i] ^= K.mul(d, cj)[0]; x[j] ^= K.mul(d, ci)[0]; b.vals[k] = x
        return refused(n, t.until(change=lie), a)
    return tries(60, one)
def known_coin(n):
    """With the coin known before the reply to the level, one false value of G hides a shift of 500."""
    n.group(3, hot="w")
    def one():
        a, g = n.pool(m, "z", gates=1); t = Talk(n, ((a,),), g, m)
        def lie(b):
            shifted(a)(b); k = ("level", a, "P")
            if k in b.now:
                al, be = n.h[1].runs[t.runs[1]].log["weights", a]; ell = basis(W_, 2 * CUT + 1, values(W_, 1, None, "coin", t.sent[1]["g"], a).tobytes())
                E, x = W_.total(W_.sc(np.full(32, 500), W_.mul(al[26:58], be[:1]))), b.now[k].copy()
                x[CUT - 1] = (x[CUT - 1] + solve(np.concatenate([W_.mul(ell[CUT + 1], e[None]) for e in np.eye(26, dtype=np.int64)]).T, -W_.mul(ell[0], E)[0] % p)[0]) % p; b.vals[k] = x
        return refused(n, t.until(change=lie), a)
    return tries(12, one)
def late_w(n):
    n.group(4, form="staged", after=True)
    def one():
        a, g = n.pool(m, lowonly, gates=1)
        return opened(n, Talk(n, ((a,),), g, m).until(change=both(shifted(a, "w", 500), shifted(a, "w", 500, "fetch"))), a, g)
    return tries(12, one)
def late_fetch(**c):
    """Fetch in round 3 on a lazy position whose lock 1 follows the pick: a true pass is not signed, or a shift of 500 releases a refused z."""
    def play(n):
        n.group(4, after=True, **c); a, g = n.pool(m, "sign", gates=1)
        def one():
            b, h = n.pool(m, "z", gates=1)
            return refused(n, Talk(n, ((b,),), h, m).until(change=both(shifted(b), shifted(b, "KF", 500, "fetch"))), b)
        return not signs(n, a, g, m) or tries(12, one)
    return play
def picked_K(n):
    a, g, _ = n.group(4, nS=2).pool(m, "sign"); Talk(n, ((a,),), g, m).until()
    return n.serves(a)
def far_block(n):
    a, b, d, g, g2 = n.group(4, nS=2, E=1, **RIDE).pool(m, "sign", "low", "sign"); t = Talk(n, ((a,), (b,), (d,)), g, m).until("three"); t.step(at("three", then=("next",))); t.until("three").close().prove(d, ("lock 1", a, "K"))
    return again(n, t, d, g2)


def walk(N, steps, **c):
    """A coordinator that moves at random. Gives the claims of Lemmas 4' and 5' that fail, read on true values."""
    def play(n):
        n.group(N, nS=2, **c); c_, rng, atts, gates, talks, jobs, bad = n.c, n.rng, [], [], [], [], set()
        tops_, shifts, lows, marked, gone, out = {}, {}, {}, set(), set(), set()
        any_ = lambda xs: xs[rng.integers(len(xs))]
        some = lambda xs: tuple(x for x in xs if x == 1 or rng.random() < 0.97)
        def look(t):
            for a in {a for b in t.blocks for a in b}:
                T, Kt = n.true[a], n.true[n.true[a]["K"]]
                cut_ = [len(T["w1", "w"]) * i // c_["T"] for i in range(c_["T"] + 1)]      # after a round of approval Top opens in pieces
                if topped(n, t, a) or any(("top", a, i) in t.log and (t.log["top", a, i] == T["w1", "w"][cut_[i]:cut_[i + 1]]).all() for i in range(c_["T"])): tops_.setdefault(a, set()).add(id(t))
                if not any(k[:2] == ("top", a) for k in getattr(t, "told", {})): continue
                ch, s = chal(t, a), n.stock(a, t.msg); true = (told(t, a) == s.w1).all(); at = T["a", "w"].argmax(1) * 64 + T["b", "w"].argmax(1)
                if ("shift", a, "w") in t.log and (t.log["shift", a, "w"] == (T["zeta", "w"] + times(ch, n.key().s2, p).ravel()[at]) % p).all(): shifts.setdefault(a, set()).add(id(t))
                if ("mark", a, "y") in t.log and ("shift", a, "K") in t.told:
                    S = T if ("A", "K") in T else Kt; v = (32 * S["A", "K"].argmax(1) + S["B", "K"].argmax(1) + t.told["shift", a, "K"] + 196) % p < 393
                    if (t.log["mark", a, "y"][-32:-15] == (v & S["A", "K"].any(1)) ^ Kt["lam", "K"]).all() and t.log["mark", a, "y"].sum() < 7: marked.add(a)
                if t.gate and opened(n, t, a, t.gate):
                    lows.setdefault(t.gate, set()).add((a, id(t))); bad.update(["Low on a refusal"] * (not true or s.why in ("low", "z")))
                if t.z(a) is not None and (t.z(a) == centre(T["y"] + times(ch, n.key().s1, Q))).all(): out.add(a); bad.update(["false release"] * (not true or s.why != "sign"))
            bad.update(["second Shift"] * any(len(x) > 1 for x in shifts.values()) + ["second Low"] * any(len(x) > 1 for x in lows.values()) + ["K again"] * bool(marked & gone)
                       + ["Shift off its Top"] * any(tops_.get(a, x) - x for a, x in shifts.items()))
        for _ in range(steps):
            ready = lambda xs, state, odd: [x for x in xs if all(x in h.items and h.items[x].state == state or (x in h.items or not c_["fixed"]) and rng.random() < odd for j, h in n.h.items() if j > 1)]
            move = rng.integers(13) if len(ready(atts, "ready", 0)) > 3 and ready(gates, "free", 0) else 0
            if move == 0:
                Ks = [x for a in atts for x in [n.true[a]["K"]] if all(x in h.items for h in n.h.values()) and (a in shifts or rng.random() < 0.1)]; old = [any_(Ks[-8:])] if Ks and c_["form"] in ("whole", "staged") and rng.random() < 0.6 else []
                job = n.first(old + [None] * 3, 2, [(m, None)] * len(old) + [(m, any_(["sign", "low", "z"])) for _ in range(3)]); jobs.append(job)
                if job.out: gone |= {a for a in atts if n.true[a]["K"] in old}; atts += job.atts; gates += job.gates
                if job.out and rng.random() < 0.8:
                    n.ends(jobs.pop())
                    if c_["turn"]: jobs.append(n.second(job.atts)); n.ends(jobs.pop(), True) if jobs[-1].out else 0
            elif move == 1 and jobs: job = jobs.pop(rng.integers(len(jobs))); [n.ends(job, bool(job.out) and rng.random() < 0.8, [j]) for j in job.js]
            elif move == 2 and c_["turn"]: jobs.append(n.second([any_(atts)]))
            elif move in (3, 4):
                O = (1,) + tuple(int(x) for x in rng.permutation(np.arange(2, c_["M"] + 1))[:c_["T"] - 1]) if not c_["fixed"] else tuple(range(1, c_["T"] + 1))
                live = ready(atts[-24:], "ready", 0.5)[-9:] or atts; xs = [live[i] for i in rng.permutation(len(live))[:4]]; cut = rng.integers(1, 3)
                g = None if c_["form"] == "three" else any_(ready(gates[-12:], "free", 0.5)[-3:] or gates)
                t = Talk(n, tuple(b for b in (tuple(xs[:cut]), tuple(xs[cut:3]), tuple(xs[3:])) if b), g, any_([m, m, m2]), O=O, S=tuple(int(x) for x in rng.permutation(O)[:2]), to=some(O)); t.gate = g; talks.append(t); look(t)
            elif move < 10 and (open_ := [t for t in talks if t.stage not in (None, "end")]):
                t = any_(open_[-3:]); b = t.b; a = any_(t.blocks[b]); i = int(rng.integers(len(t.blocks[t.b])))
                lie = any_([None, None, None, shifted(a, "wKF"), pick(i, t.b), pick(min(i, len(t.blocks[max(t.b - 1, 0)]) - 1), max(t.b - 1, 0)), at("three", then=("next",)), at("marks w", then=("on", (i,)))])
                for _ in range(rng.integers(1, 5)):
                    if t.stage not in (None, "end"): t.step(lie, some(t.sent)); look(t); lie = lie if t.b == b else None
            elif move == 10 and talks: [n.h[j].close(run=r) for t in talks[-6:] if rng.random() < 0.5 for j, r in t.all.items() if rng.random() < 0.9]
            elif talks and (t := any_(talks[-5:])).held and hasattr(t, "runs"):
                for lock, g in [k for k in t.held if k[1] in t.all and k[1] > 1 and np.array_equal(t.held[k], n.h[k[1]].runs[t.all[k[1]]].own.get(k[0]))]:      # keys that have shown
                    for x in [x for a in atts for x in (a, n.true[a]["K"]) if x in n.h[g].items and n.h[g].items[x].state == "waits" and rng.random() < 0.5]: t.prove(x, lock, [g])
        if not n.drop: tally.update({"w runs": len(talks), "w tops": len(tops_), "w shifts": len(shifts), "w lows": len(lows), "w releases": len(out), "w carried": len(gone)})
        return bad
    return play


WALKS = [walk(4, 150, E=1, **RIDE), walk(4, 150, E=1), walk(3, 150, E=1, **FULL, **RIDE), walk(4, 150, E=1, **FREE), walk(3, 150, hot="wKF", level="ride", **RIDE), walk(3, 150, hot="w", turn=1),
         walk(4, 150, form="staged"), walk(3, 150, form="staged", turn=1), walk(4, 150, form="bare", E=1, **RIDE), walk(4, 150, E=1, approval=True, **RIDE), walk(4, 150, form="three", E=1), walk(4, 150, form="staged", after=True),
         walk(3, 150, form="bare", E=1, approval=True, **FULL, **RIDE)]


unnamed = lambda n: apart(n, 5, (1, 2, 3), (1, 4, 5), dict(O=()), T=3, nS=2, **FULL)
uncarried = [lambda n: state_K(n, form="bare"), lambda n: open_K(n, "bare"), lambda n: open_K(n, "three")]
TABLE = (
    ("sizes", "f + 1 approvers in the profile: the cheater is the only keeper, the marks of K show, and K serves again", [lambda n: few_approve(n, (1,), 1)]),
    ("overlap", "2T - M > f: two online sets release on one nonce", [lambda n: apart(n, 5, (1, 2, 3), (1, 4, 5), **FREE)]),
    ("approval fixed, Top from all", "a round of approval needs a fixed O, and Top comes from all of a free O: a piece of w1 opens, and the attempt signs another message", [panels_free]),
    ("ride chain", "ride asks for chain: w1 opens, and the attempt signs another message", [ride_chain]),
    ("ride fixed", "ride asks for a fixed O: the same", [ride_free]),
    ("staged chain", "no chain in the staged form: with ride, the same", [lambda n: plain_ride(n, "staged")]),
    ("carried", "K is carried in two forms only: its marks show, and it serves again", [lambda n: state_K(n, form="bare", carry=True)]),
    ("staged lazy", "E = 0 in the staged form: two low parts open under one gate", [lambda n: two_lows(n, form="staged", E=2)]),
    ("staged level", "the staged level follows the pick: a shift in the kernel of the weights releases a refused z", [staged_level]),
    ("level round", "no level beside Shift: the same", [lambda n: staged_level(n, hot="w", level="two")]),
    ("eager", "no eager position among 2f + 1 with no full turn: a true pass is not signed", [stalls(3, E=1, hot="w")]),
    ("tables", "(B2) under wrap and reverse locks among 2f + 1: bits of the tables of most slots show", [tables]),
    ("late tables", "(B2) in the second batch needs one: a true pass is not signed", [stalls(3, hot="w", late=True)]),
    ("Fetch first", "Fetch before Shift among 2f + 1, and not in the round of lock 1, on an eager position or in section 5: the same", [stalls(3, hot="w", early=True), stalls(4, after=True, E=1), stalls(4, form="three", after=True)]),
    ("form", "the form comes from the profile: two values of Shift on K differ by coefficients of (c - c')s1", [lambda n: mixed(n, c=dict(form="staged"), form=dict(form="whole"))]),
    ("salt", "the own newest salt: a recorded batch gives the attempt again, and two releases give s1", [replayed]),
    ("preparers", "a batch has M preparers: among more, two online sets release on one nonce", [lambda n: apart(n, 5, (1, 2, 3), (1, 4, 5), dict(prep=(1, 2, 3, 4, 5)), M=4, **FREE)]),
    ("names O, O fixed", "a batch names a fixed O, and a run asks for it: the same", [unnamed]),
    ("part preparers", "K keeps its preparers: the marks of K show, and K serves again", [moved_K]),
    ("part state", "a carried K is free or bound: the same", [state_K]),
    ("carries, K goes", "K is carried only if the profile says so, and else goes with its attempt: the same, or a spoil and a release give three polynomials of s1", uncarried),
    ("part once, K bound", "a part is named once, and Shift needs K bound: its marks show in one attempt, and another signs on it", [lambda n: one_K(n, "twice")]),
    ("join closes, K bound", "Join closes the attempt, and Shift needs K bound: the same", [lambda n: one_K(n, "open")]),
    ("part once, turn K", "a part is named once, and a turn needs K bound: the same", [lambda n: turned_K(n, "twice")]),
    ("join closes, turn K", "Join closes the attempt, and a turn needs K bound: the same", [lambda n: turned_K(n, "open")]),
    ("part kid", "K keeps its key: a refused z is released", [part_kid]),
    ("payload", "the payload of slot j for the mask of slot j: the same", [payload]),
    ("N with attempt", "the tables of K go with the attempt: the same", [stale]),
    ("new mask", "a new mask for each attempt: two values of Shift on K differ by coefficients of (c - c')s1", [lambda n: mixed(n, c={})]),
    ("fail drops", "fail drops a carried K: a spoil and a release give three polynomials of s1", [spoiled]),
    ("pass binds", "a pass binds K again: a true pass is not signed", [stalls(3, **FULL)]), ("turn locks", "a turn locks: the same, since the pass finds no lock", [stalls(3, **FULL)]),
    ("passed, second output", "a turn takes passed attempts, and makes no second output: one that waits is ready again, and signs another message", [turn_again]),
    ("passed, turns", "a turn takes passed attempts, and needs a profile that turns: the same", [turn_plain]),
    ("turn locks, pass reads the lock", "a turn locks, and a pass reads the lock: two values of Shift differ by coefficients of (c - c')s2", [two_turns]),
    ("turn kid", "a turn reads the key of its attempts: a refused z is released", [turn_wrong("kid")]),
    ("turn wires", "a turn reads the wires of the record: the same", [turn_wrong("wires")]),
    ("run kid", "all named attempts are of this key: V opens on an attempt of another key in a later block", [run_kid]),
    ("approved", "a member of S needs an approval: a message that nobody approved is signed", [lambda n: forged(n, "none")]),
    ("mu", "it forms mu itself: the same", [lambda n: forged(n, "mu")]),
    ("O size", "O has T members: two values of Shift differ by coefficients of (c - c')s2", [lambda n: halves(n, (1, 2), (1, 3))]),
    ("O once", "O has distinct members: the same", [lambda n: halves(n, (1, 1, 2), (1, 1, 3), (1, 2), (1, 3))]),
    ("O inside", "O lies among the preparers: two online sets release on one nonce", [lambda n: apart(n, 5, (1, 2, 3), (1, 4, 5), dict(prep=(2, 3, 4, 5)), M=4, **FREE)]),
    ("run O", "attempts and gate keep their O: two releases on one nonce; two low parts under one gate", [lambda n: named_O(n, "attempt"), lambda n: named_O(n, "gate")]),
    ("Top from all", "Top from all of a free O: w1 opens, and the attempt signs another message", [top_free]),
    ("S size", "S has its size: the marks of K show, and K serves again", [lambda n: few_approve(n, (1,))]),
    ("S once", "S has distinct members: the same", [lambda n: few_approve(n, (1, 1))]),
    ("S inside", "S lies inside O: the same", [lambda n: few_approve(n, (1, 5), N=5, T=4)]),
    ("name reads S", "the name reads S in its order: no honest party is a keeper in its own view, with the same end", [no_keeper]),
    ("name reads gate", "the name reads the gate: two low parts open under one gate", [split_gate]),
    ("gate free", "the gate is free: the same", [lambda n: same_gate(n, "spent")]),
    ("gate locks", "the request locks the gate: the same", [lambda n: same_gate(n, "lock")]),
    ("gate spent", "the first Shift spends the gate: the same", [lambda n: same_gate(n, "stop")]),
    ("close once, own gate", "a close acts once, and on its own lock: the same", [lambda n: same_gate(n, "close")]),
    ("named once", "an attempt is named once: two sums of lock 1 give the key, and V opens on a refused attempt", [named_twice]),
    ("run wires", "a run reads the wires of the record: a refused z is released", [run_wires]),
    ("ready", "Top takes ready attempts: one whose Top has opened signs another message", [taken_again]),
    ("approval", "the sum of MACs: helpers open a piece of w1 on a message that nobody approved", [lambda n: helpers(n, "mac")]),
    ("kept", "a kept approval names this message: the same", [lambda n: helpers(n, "kept")]),
    ("MACs apart", "the sum of MACs stays out of the chain: a true pass is not signed", [stalls(4, approval=True, nS=2)]),
    ("form of values, range of Low", "residues under q, and the range of V: too many hints are released", [lambda n: hints_(n, "wide")]),
    ("form of values, range of Band", "residues under q, and the range of Band: the same", [lambda n: hints_(n, "wide band"), lambda n: hints_(n, "under")]),
    ("form of values", "residues under q, in section 5: the same", [wide_T]),
    ("count, count after Band", "both counts, on a pass with no place in doubt: the same", [lambda n: no_doubt(n, "whole")]), ("count", "the first count in section 5, on such a pass: the same", [lambda n: no_doubt(n, "three")]),
    ("count after Band", "the count after Band: the same", [lambda n: hints_(n, "true")]),
    ("lock 2", "lock 2: the same", [lambda n: hints_(n, "low")]), ("lock 3", "lock 3, here and in section 5: the same", [lambda n: hints_(n, "band"), lambda n: false_T(n, "U")]),
    ("count", "the first count: Band opens on a pass that the count refuses", [band_opens]),
    ("list of lock 3", "the list of lock 3: it tells a right guess of the gate from a wrong one", [guess]),
    ("current block", "a pick lies in the current block: two low parts open under one gate", [earlier]),
    ("one pick", "one pick in a run: the same", [second_pick]),
    ("links", "links of eager positions: the same", [lambda n: two_lows(n, E=2)]), ("refused over the link", "the key of chain goes under refused: the same", [lambda n: two_lows(n, E=2)]),
    ("links of the run", "links reach later blocks: the same, after a false next", [false_next]),
    ("Shift on all parts, lock 1 on all parts", "a pick needs Shift on all parts, and lock 1 reads all parts: an untested z is released", [untested]),
    ("after the close, first message, still taken", "a proof after the close, the test at the first message, an attempt still taken: two values of Shift differ by coefficients of (c - c')s2", [early]),
    ("none open, first message, still taken", "no open run of the name at a proof, with the same two tests: the same", [started_twice]),
    ("K waits", "K waits at keepers: its marks show, and it serves again", [state_K]),
    ("attempt waits", "an attempt that rides waits at keepers: w1 opens, and it signs another message", [lambda n: ride(n, "low")]),
    ("all send a ride, keepers send", "all of O send a Top that rides, the keepers among them: the same", [lambda n: ride(n, "sign", panel=(1, 3))]), ("links of a ride", "its links: the same", [lambda n: ride(n, "sign")]),
    ("lock 1 over Low", "lock 1 in the list of Low: V opens on a refused attempt, eager or on a false pick", [low_opens(1), low_opens(0)]),
    ("row of Mark", "the marks in lock 1: the same", [low_opens(0), low_opens(0, None, 3, hot="w")]),
    ("a blind for each keeper", "a blind for each keeper: the same", [low_opens(1, product)]), ("all sets", "a key sums over all sets without its keeper: the same", [low_opens(1, own_keys)]),
    ("row of Top", "the row of Top: V opens on a challenge that the coordinator chose", [false_top]),
    ("row of Shift", "the row of Shift: a shift of 500 releases a refused z", [moved(), moved(N=3, **FULL), moved(N=3, hot="w", turn=1), moved(form="staged", after=True)]),
    ("row of Fetch", "the row of Fetch: the same, or V opens on a refused attempt", [moved("fetch", "shift"), moved("fetch", N=3, hot="w"), moved("fetch", "shift", form="staged", after=True), late_w]),
    ("wrap over marks", "wrap in the list of the marks on K and F: they show, and K serves again", [wrapped]), ("wire of wrap", "the wire of wrap: the same", [wrapped]),
    ("one place", "marks under one list are one place: sums of 15 marks of K with those of F show, with the same end", [lambda n: wrapped(n, "xor")]),
    ("place names keeper", "the place names the keeper of a lock: the marks show, with the same end", [lambda n: wrapped(n, "diff")]),
    ("keys by number", "keys lie at the number of their keeper: under a free O, V opens on two challenges", [by_rank]),
    ("newest digest", "weights follow the replies: a shift in their kernel releases a refused z", [old_weights]),
    ("coin after the reply", "a coin follows the reply to its level: one false value hides a shift, with the same end", [known_coin]),
    ("chi after the reply", "the weights chi follow the reply to the opening: a move in their kernel and a guess hide the marks, with the same end", [known_chi]),
    ("chain reads the word", "the staged word enters the chain: three orders of it split the replies to Shift under one digest, with the same end", [orders]),
    ("block x0", "the block of masks of a short check: the opened vector gives places of a released attempt", [lambda n: places(n, "bare")]),
    ("all open", "all of O open the vector: two openings under one block give the same", [lambda n: places(n, "twice")]),
    ("coin", "the coin is no node: with a planted coin, a block opens bare", [lambda n: places(n, "node")]),
    ("staged K spent", "staged, K is spent with its Shift: two values of Shift differ by coefficients of (c - c')s1", [staged_again]),
    ("run preparers", "one list of preparers: two low parts open under one gate", [gate_sets]),
    ("own run", "a close frees only what waits for this run: w1 opens, and the attempt signs another message", [other_close]),
    ("waits for this run", "a proof counts for items that wait for its run: the same", [old_proof]),
    ("keys go, waits for this run", "keys go once no item waits for their run, and a proof counts for this run: the same", [old_keys]),
    ("kind of lock", "refused or lock 1 only: a K whose marks have shown, or an attempt whose Top has opened, serves again", [proves([onlyK], 0, ("chain", 0), chain=True), proves([onlyK], 0, ("wrap", 0)), frees(("refused",))]),
    ("lock 1 in K", "lock 1 in K, not in P: the same", [proves(["low", onlyK], 1, ("lock 1", 0, "P"), E=1), frees(("lock 1", "P"))]),
    ("own refusal", "refused of the own position: the same for K", [proves(["low", onlyK], 1, ("refused", 0))]),
    ("a linked position", "lock 1 of a linked position: the same", [proves(["sign", onlyK], 1, ("lock 1", 0, "K"), pick(0))]),
    ("an earlier position", "lock 1 of an earlier position: the same", [proves([onlyK, "sign"], 0, ("lock 1", 1, "K"), E=2), proves(["sign"], 0, ("lock 1", 0, "K"), E=1)]),
    ("a lock that it sent", "a lock that it has sent: zeros pass for the key of a lock that never left", [proves(["low", onlyK], 1, ("lock 1", 0, "K"), key=bytes(40), chain=True), frees(("lock 1", "K"), bytes(40), E=0)]),
    ("key", "the key is compared: any key frees the item", [proves([onlyK], 0, ("refused", 0)), frees(("lock 1", "K"))]),
    ("a false proof drops, constant time", "a false proof drops, and the comparison takes constant time: the key is found byte by byte", [timed]),
    ("restart", "a restart drops all items: two releases on one nonce", [restarted]),
    ("Verify", "the coordinator verifies: it outputs a triple that has no encoding", [noise]),
    ("three", "section 5 needs 3f + 1 or a full turn: a true pass is not signed", [stalls(3, form="three")]),
    ("three plain", "no chain or ride in section 5: w1 opens, and the attempt signs another message", [lambda n: plain_ride(n, "three")]),
    ("panels fixed", "panels need a fixed O: T opens on two challenges", [free_panels]),
    ("K lists P", "lock 1 in K lists lock 1 in P: a verdict shows on a false Shift", [verdict]),
    ("Band under all locks", "Band under all three locks: U opens on a refused attempt", [digit]),
    ("lock T", "the lock on T: too many hints are released", [lambda n: false_T(n, "T")]),
    ("panels", "panels from the profile: T opens on two challenges", [lambda n: panels(n, dict(to=(1, 2), panel=0), dict(to=(1, 4), panel=3))]),
    ("O as a set", "panels read O as a set: the same", [lambda n: panels(n, dict(to=(1, 2)), dict(to=(1, 3), O=(1, 3, 2, 4)))]),
    ("note", "the note of a lazy position: a true pass is not signed", [stalls(4, form="three")]),
    ("eager pass", "the coordinator tests Band and Release of an eager position: the same", [lambda n: skipped(n, "band"), lambda n: skipped(n, "z")]),
)
IDLE = (
    ("caps", "the caps in the profile", [lambda n: two_lows(n, E=2, cap=70)]), ("block cap", "the cap on a block", [odd_blocks("long")]), ("no empty block", "the test on empty blocks", [odd_blocks("empty")]),
    ("names O", "the test that a batch names O exactly if the profile asks, alone", [named_free, unnamed]), ("O fixed", "the test that a fixed O was named, alone", [unnamed]),
    ("part O", "the O of a carried K", [shown_K(None, (1, 2, 3), dict(O=(1, 3, 4)), T=3, **FULL)]),
    ("approval fixed", "approval on a fixed O, alone", [panels_free]), ("Top from all", "Top from all of a free O, beside a round of approval", [panels_free]),
    ("no outsider", "the test on outsiders", [outsider]),
    ("carries", "the test that the profile carries K, alone", uncarried), ("K goes", "the erasure of K with its attempt, alone", uncarried),
    ("part once", "a part named once, alone", [lambda n: one_K(n, "twice"), lambda n: turned_K(n, "twice")]), ("join closes", "the close at Join alone", [lambda n: one_K(n, "open"), lambda n: turned_K(n, "open")]),
    ("turn K", "K bound at a turn, alone", [lambda n: turned_K(n, "twice"), lambda n: turned_K(n, "open")]),
    ("K bound", "K bound, alone", [lambda n: one_K(n, "twice"), lambda n: one_K(n, "open"), lambda n: early(n, "whole")]), ("after the close", "a proof after the close, alone", [early]), ("none open", "no open run of the name, alone", [started_twice]),
    ("first message", "the test at the first message, alone", [early, started_twice]), ("still taken", "an attempt still taken, alone", [early, started_twice]),
    ("close once", "one close, alone", [lambda n: same_gate(n, "close")]), ("own gate", "the own lock on the gate, alone", [lambda n: same_gate(n, "close")]),
    ("passed", "passed attempts, alone", [turn_again, two_turns, turn_plain]), ("turns", "a profile that turns, alone", [turn_plain]), ("pass reads the lock", "the lock that the pass of a turn reads, alone", [two_turns]), ("second output", "no second output, alone", [turn_again, odd_turn("again")]),
    ("turn once", "attempts named once in a turn", [odd_turn("twice")]), ("turn sets", "preparers and O of a turn", [odd_turn("order"), odd_turn("O")]), ("turn list, second output", "the list of K of a turn, with the test on outputs", [odd_turn("again")]),
    ("turn fail", "the drop at a failed turn", [odd_turn("fail")]), ("past the turn", "attempts past their turn at the request", [unturned]), ("self in O", "the own place in O", [not_in_O]), ("one start", "one open run for a name", [open_twice]),
    ("approval ends", "the end of a kept approval", [kept_on]), ("list of lock 2", "the list of lock 2", [guess_low]),
    ("Shift on all parts", "Shift on all parts at a pick, alone", [untested]), ("lock 1 on all parts", "lock 1 on all parts, alone", [untested]),
    ("all send a ride", "all of O at a Top that rides, alone", [lambda n: ride(n, "sign", panel=(1, 3)), lambda n: ride(n, "sign", panel=(1, 2))]), ("keepers send", "the keepers among its senders, alone", [lambda n: ride(n, "sign", panel=(1, 3))]),
    ("a pick spends K", "a pick spends K", [picked_K]), ("keys go", "the erasure of keys, alone", [old_keys]), ("waits for this run", "the run of a proof alone, where no other item waits", [old_keys]),
    ("block of the ride", "the block that a proof names for an attempt", [far_block]),
    ("form of values", "residues under their modulus, alone, in the forms of section 2", [lambda n: hints_(n, "wide"), lambda n: hints_(n, "wide band"), lambda n: hints_(n, "under")]), ("range of Low", "the range of V alone", [lambda n: hints_(n, "wide")]),
    ("range of Band", "the range of Band alone", [lambda n: hints_(n, "wide band"), lambda n: hints_(n, "under")]), ("range of u", "the range of u", [lambda n: false_T(n, "far")]),
    ("count", "the first count alone, for a release in the forms of section 2", [lambda n: no_doubt(n, "whole")]), ("Fetch first", "the bar on a Fetch after Shift, among 3f + 1 with no turn, on lazy positions of section 2 whose lock 1 is formed after the pick", [late_fetch(), late_fetch(chain=True), late_fetch(form="bare")]),
    ("a false proof drops", "the drop at a false proof alone", [timed]), ("constant time", "constant time alone", [timed]))


def safe(play):
    def run(n):
        try: return play(n)
        except Over: return False
    return run


kit.controls(say, [(r, x, list(map(safe, ps))) for r, x, ps in TABLE], [(r, x, list(map(safe, ps))) for r, x, ps in IDLE], HONEST, Rig)
say("honest runs in %d forms: %s" % (len(HONEST), ", ".join("%d %s" % (v, k) for k, v in sorted(tally.items()))), tally["signed"] > 40 and tally["Band"] > 2 and tally["carried"] > 50)
bad = [w(Rig(s)) for w in WALKS for s in (0, 1)]
say("%d random walks of a lying coordinator, in %d forms, break no claim: %s" % (len(bad), len(WALKS), ", ".join("%d %s" % (v, k[2:]) for k, v in sorted(tally.items()) if k[:2] == "w ")), not any(bad))
for rule, i in (("attempt waits", 0), ("K waits", 1), ("gate spent", 1), ("kind of lock", 0), ("staged K spent", 6)):
    found = next((x for x in (WALKS[i](Rig(s, [rule])) for s in range(4)) if x), set()); say("  control, without the rule '%s' a walk meets: %s" % (rule, ", ".join(sorted(found))), found)
print("rows %d, plays %d; idle rows %d, plays %d" % (len(TABLE), sum(len(r[2]) for r in TABLE), len(IDLE), sum(len(r[2]) for r in IDLE)))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
