"""Yedoma for large groups on messages (proofs/exact-on-large.md, Tables A to C and Table 2): honest runs for OpenSSL's verifier, and one play for each part of a row.

Run: python3 exact_large_inputs.py        (about two minutes)
Five holders on two slots and four lanes, or seven or nine where a play needs two sets, and four in one play. Party 1 is corrupt beside the coordinator (1 and 6 among seven, and none where honest runs fail).
Each play of TABLE fails under all rules and works with the rules of its row dropped. No play of IDLE works in either case.
Real: all steps after the message, at the sizes of ML-DSA-65. But check rings have degree three (24 to 69 bits), checks 2 and 3 take one weight for each row, and some plays bound the hints by 38 or 30.
Ideal: key generation and batches. A batch draws all values from its name and takes the points of its parts at Join, and its spoil hands over the values that it reads.
Luck is given. stock() on true nonces picks parts and messages on which the standard's pass ends as the play needs. edge plants one value near the bound, and far keeps all other lines of K and F off it.
A coordinator would try again in place of these. No retry gives the two other plants, a mask under its highest name in heavy() and a coin on a node in at_node(), whose chance falls with the degree of the ring.
Apart from this a move reads messages, public values and corrupt parties only, and the true values serve the test of the outcome.
Two more moves read the degree of a ring. kernel() shifts three empty slots, and would shift 26 of the 31 other slots of K and F at the full degree modulo p. fitted_low() searches on four places, and full_ring() makes its move on values at the full degree modulo q.
"""
import sys
from collections import Counter

from _exact_large_inputs import *
from _large_rings import echelon

done, tally, m, m2 = [], Counter(), b"m", b"other"
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
EDGE = dict(edge=((5, 200),), far=True)      # one value near the bound, in slot 0 of the test
edge = lambda s: s.why == "z" and s.K == 1 and not s.F
def at(stage, f): return lambda b: f(b) if b.stage == stage else None
def both(*fs): return lambda b: [f(b) for f in fs]
def bump(stage, name, by, mod): return at(stage, lambda b: b.vals.update({name: (b.now[name] + by) % mod}))
clear = lambda b: b.vals.update({k: 0 * v for k, v in b.now.items() if k[0] == "mark"})
flat = at("low", lambda b: b.vals.update({("low", 0): 0 * b.now["low", 0] + G2}))
def tries(k, play): return any(play() for _ in range(k))
def signs(n, a, g, msg=m, **k): return bool(Talk(n, [a], [g], msg, **k).until().signature())
def refused(n, t, a): s = n.stock(a, t.msg); return t.z() is not None and (t.z() == s.z).all() and s.why != "sign"
def low(n, t, i, y, g): key = n.key(t.kid); return (((Q - 1) // 2 - 16 * key.mv(y).ravel() - t.top(i)) * pow(16, -1, Q) + times(t.chal(i), key.s2, Q).ravel() + n.true[g].m) % Q
def opened(n, t, a, g, i=0, y=None): return ("low", i) in t.log and (t.log["low", i] == low(n, t, i, n.true[a].nonce if y is None else y, g)).all()
def twice(n, t, u, rows=slice(5)):
    """Two releases on one nonce or part: their difference over the difference of the challenges is the key there."""
    if t.z() is None or u.z() is None: return False
    d = ntt(t.chal(t.at) - u.chal(u.at))
    return d.all() and (centre(intt(ntt((t.z() - u.z())[rows]) * power(d, Q - 2) % Q)) == n.key().s1[rows]).all()
def differ(x, form, mod): return (form % mod).any() and ((x - form) % mod == 0).all()
def ct0(t, i=0): return centre(times(t.chal(i), t.n.key(t.kid).t0, Q).ravel())      # public, as all of t is
def fetched(n, t, a, i=0): return times(t.chal(i), n.key().s2, p).reshape(24, 64)[:, n.true[a].place & 63].T
def shifts(n, t, u, a):
    """Two values of Shift under one mask differ by coefficients of the key."""
    d = times(t.chal() - u.chal(), n.key().s2, p).ravel()[n.true[a].place]
    return ("shift", 0, "w") in t.log and ("shift", 0, "w") in u.log and d.any() and ((t.log["shift", 0, "w"] - u.log["shift", 0, "w"]) % p == d).all()
def counts(t): return count(t.told.get(("low", 0), t.log["low", 0]), ct0(t), t.top())      # the places that are sure and in doubt, from public values
def term(t, j, name): return t.run(j).log.get(("term", name))
def reads_others(W, senders):
    """The term of party 2 for slot 0 and lane 0 is a form in the values of the wire and the point of party 1. True if another position has a factor that is not zero."""
    lam, w = W.lag((W.slot(0), W.slot(1), W.at(1)), W.at(2)), W.weight(senders, 0, 2)
    return any(W.out(W.mul(W.mul(w, lam[s]), IN[b] if W.two else 1), 0) for s in range(KAPPA) for b in range(LANES if W.two else 1) if s or b)
def bare(t, name, W, senders):
    """The sum less the term of the cheater is the term of one honest party, which reads other positions."""
    return (name, 2) in t.raw and (W.sub(t.log[name], term(t, 1, name)) == term(t, 2, name)).all() and reads_others(W, senders)
def mu_of(t, n_, k, W): pts = t.log["list", n_]; return W.sum(np.stack([W.sc(w, pts[l][k]) for l, w in zip((1, 2), W.lag((W.at(1), W.at(2)), W.slot(0)))]))
def error(t, W, true=None):
    """The last error after false marks or a false low part, which the coordinator knows."""
    log = t.run(1).log; om = log["weights", W.name]
    if W is F: return F.sum(om * ((true - t.told["low", 0]) % Q)[:, None] % Q)
    return B.lm(B.sum(om[6144:] * np.concatenate([t.log["mark", 0, x] for x in "wKF"])[:, None]), log["scale", "B"])
def hinted(n, a, over=1): return n.other(a, lambda s: s.why == "hints" and s.hint.sum() == n.c["omega"] + over)
def solve3(A, b, mod):
    A = [[int(x) for x in r] + [int(y)] for r, y in zip(A, b)]
    for c in range(3):
        r = next(r for r in range(c, 3) if A[r][c]); A[c], A[r] = A[r], A[c]; A[c] = [x * pow(A[c][c], -1, mod) % mod for x in A[c]]
        A = [row if i == c else [(x - row[c] * y) % mod for x, y in zip(row, A[c])] for i, row in enumerate(A)]
    return np.array([r[3] for r in A])


def honest(M, f, T, runs, k, omega=55):
    """Runs on new nonces, with parts that serve again. Each must end as the standard's loop, in the counted rounds."""
    def play(n):
        n.group(C=(), M=M, f=f, T=T, panel=f + KAPPA, omega=omega); good, Ks, Fs, used = True, [], [], set()
        for r in range(runs):
            one = n.batch(10, 10); Ks, Fs = Ks + one.K, Fs + one.F; take = lambda xs, i: xs.pop(next(j for j, x in enumerate(xs) if x[2] % KAPPA == i % KAPPA))
            pairs_ = [(take(Ks, i), take(Fs, i)) if i != 5 else (None, None) for i in range(7)]; tally["carried"] += sum(x in used for x, _ in pairs_); job = n.batch(gates=6, atts=pairs_); gates = list(job.gates)
            for i in range(0, 6, k):
                atts, msg = job.atts[i:i + k], b"%d %d" % (r, i); t = Talk(n, atts, gates[:k], msg, S=tuple((r + i + x) % M + 1 for x in range(T))).until(); sig, left = t.signature(), t.z() is not None; t.close()
                ref = [n.stock(a, msg) for a in atts]; first = next((x for x in ref if x.why == "sign"), None); band = sum(key[0] == "band" for key in t.log)
                tally.update(runs=1, attempts=len(atts), signed=first is not None, Band=band > 0); good &= sig == (first and first.sig) and left == (first is not None)
                if first and all(x.why != "hints" for x in ref): good &= t.rounds == 17 + (k > 1) + 3 * band
                gates = [g for g in gates if g in n.h[2].items]; back = [n.true[a].K for a, x in zip(atts, ref) if x.why == "low"]; used |= set(back); Ks = back + Ks
                good &= all((n.true[a].K in h.items) == (n.true[a].K in back) and a not in h.items and n.true[a].F not in h.items for a in atts for h in n.h.values())
        return good
    return play
def counted(n):
    """The bound on hints at the true count and one under it."""
    n.group(C=(), omega=38); good = True
    for over in (0, 1) * 4:
        a, g = n.pool(m, lambda s: s.why in ("sign", "hints"), gates=1); msg = n.other(a, lambda s: s.why in ("sign", "hints") and s.hint.sum() == 38 + over)
        t = Talk(n, [a], [g], msg).until(); tally.update(runs=1, attempts=1, signed=not over, Band=("band", 0) in t.log, low=1, low_signed=not over, low_Band=("band", 0) in t.log); good &= t.signature() == n.stock(a, msg).sig and (t.z() is None) == bool(over)
    return good
def highest(n):
    a, g, _ = n.group(C=()).pool(m, edge, late=True, **EDGE); tally.update(runs=1, attempts=1)
    return Talk(n, [a], [g], m).until().rounds == 7
HONEST = (honest(5, 1, 3, 4, 1), honest(5, 1, 5, 4, 3), honest(7, 2, 4, 3, 1), honest(7, 2, 5, 4, 6), honest(9, 1, 3, 2, 2), counted, highest)


def stalls(**c):
    def play(n): a, g, _ = n.group(C=(), **c).pool(m, "sign"); return not signs(n, a, g)
    return play
def top_bare(S=None, **c):
    def play(n): a, g, _ = n.group(**c).pool(m, None); return bare(Talk(n, [a], [g], m, S=S), ("top", 0), B, S or (1, 2))
    return play
def heavy(n): a, g, _ = n.group(weight=65).pool(m, edge, late=True, **EDGE); return refused(n, Talk(n, [a], [g], m).until(), a)
def restored(n):
    a, g, g2 = n.group().pool(m, "sign"); t = Talk(n, [a], [g], m).until()
    for h in n.h.values(): h.restart()
    return twice(n, t, Talk(n, [a], [g2], n.other(a)).until())
def forged(how):
    def play(n):
        a, g, _ = n.group().pool(m2, "sign"); t = Talk(n, [a], [g], m2, approve=False) if how == "none" else Talk(n, [a], [g], m, mu=message_rep(n.key().pk, m2)); t.msg = m2
        return bool(t.until().signature()) and all((n.kid, H("message", m2)) not in h.approved for h in n.h.values())
    return play
def serves(part, stage="end"):
    """A part of an attempt that has gone as far as this stage is named for a second attempt, and both release."""
    def play(n):
        a, g, g2 = n.group().pool(m, "sign", far=True); t = Talk(n, [a], [g], m).until(stage); x = n.true[a]
        b, = n.pool(m2, "sign", gates=0, have=[(x.K, None) if part == "K" else (None, x.F)]); t.until()
        return twice(n, t, Talk(n, [b], [g2], m2).until(), slice(3) if part == "K" else slice(3, 5))
    return play
def uncarried(n):
    a, g, g2 = n.group(carry=False).pool(m, "low"); Talk(n, [a], [g], m).until(); b, = n.pool(m2, "sign", gates=0, have=[(n.true[a].K, None)])
    return signs(n, b, g2, m2)
def late_close(n):
    a, b, g, g2 = n.group().pool(m, "low", "sign"); t = Talk(n, [a, b], [g], m).until("fetch KF"); x, = n.pool(m2, "sign", gates=0, have=[(n.true[a].K, None)]); t.until()
    y, = n.pool(m, "sign", gates=0, have=[(n.true[a].K, None)]); u, v = Talk(n, [x], [g2], m2).until("fetch KF"), Talk(n, [y], n.pool(m, gates=1), m).until()
    return twice(n, u.until(), v, slice(3))
def dropped(stage):
    def play(n):
        a, b, g, _ = n.group().pool(m, "sign", "sign"); t = Talk(n, [a], [g], m).until(stage)
        for h in n.h.values(): h.drop(item=g)
        return opened(n, t.until(), a, g)
    return play
def spoiled(how):
    """A batch is spoiled and shows what it reads. A part that has shown signs later."""
    def play(n):
        (Kn, Fn), = n.group().pairs(m, ["sign"]); x = n.true[Kn]; mate = lambda same: next(k for k in n.spare["K"] if k[0] == Kn[0] and (k[2] % 2 == 0 if same else k[2] == Kn[2] + 1))
        named = Kn if how == "own" else mate(how == "lane"); F2 = next(f for f in n.spare["F"] if f[2] % 2 == 0)
        job = n.batch(atts=[(named, F2)], end=False, **(dict(wires={named: {"at": (0, Kn[2] // 2)}}) if how == "lane" else {})); n.ends(job, False)
        o = n.true[named]; xi = np.zeros(912, np.int64) - 1; xi[o.map] = (job.shown[0][:3].ravel() - nonce(0, o.h[o.map])) % Q
        a, g = n.pool(m, "sign", gates=1, have=[(Kn, Fn)]); t = Talk(n, [a], [g], m).until(); seen = xi[x.map] >= 0
        return t.z() is not None and seen.sum() > 500 and (centre(t.z()[:3].ravel() - nonce(xi, x.h)[x.map]) == centre(times(t.chal(), n.key().s1[:3], Q)).ravel())[seen].all()
    return play
def remapped(where, line=None, role="map"):
    """The request gives another map or another h. It swaps two chosen lines, or takes a line that is not chosen."""
    def play(n):
        n.group(); one = n.batch(8, 8, edge=((911, 100),), far=True)
        for Kn, Fn in ((k, f) for k in one.K for f in one.F if k[2] % 2 == f[2] % 2 == 0 and 911 not in n.true[k].map):
            x, new = n.true[Kn], n.true[Kn].map.copy(); h = x.h.copy()
            if role == "h": h[new[0]] += 1
            elif line: new[-1] = line
            else: new[[0, 1]] = new[[1, 0]]
            y = lambda mp, h_: centre(np.r_[nonce(x.y, h_)[mp], n.true[Fn].nonce[n.true[Fn].map]].reshape(5, 256))
            if stock(n.key(), y(*((new, h) if "batch" in where else (x.map, x.h))), m).low.any(): continue
            w = {Kn: {role: new if role == "map" else h}}; job = n.batch(gates=1, atts=[(Kn, Fn)], **(dict(wires=w) if "batch" in where else {})); (a,), (g,) = job.atts, job.gates
            t = Talk(n, [a], [g], m, **(dict(wires=w) if "run" in where else {})).until()
            if line or role == "h": return refused(n, t, a)
            read = y(new if where == "run" else x.map, x.h)
            return opened(n, t, a, g, y=read) and (read != n.true[a].nonce).any()
    return play
def moved(whole):
    """The request names the position of a neighbour, whose own run goes on beside it."""
    def play(n):
        a, _, b, g, g2 = n.group().pool(m, None, None, "sign", far=True); A, Bt = n.true[a], n.true[b]; pub = lambda y: {k: getattr(n.true[y], k) for k in ("ta", "tb", "map", "h") if hasattr(n.true[y], k)}
        w = {x: dict(at=(y[2] % 2, y[2] // 2 % 4)) | pub(y) for x, y in ((a, b), (A.K, Bt.K), (A.F, Bt.F))}; msg = n.other(b)
        if A.K[0] != Bt.K[0] or A.F[0] != Bt.F[0]: raise Over
        t, u = Talk(n, [a], [g], m, wires=w).until("fetch w"), Talk(n, [b], [g2], msg).until("fetch w")
        return twice(n, t.until(), u.until()) if whole else (t.log["top", 0] == Bt.w1).all() and u.until().signature()
    return play
def theta(n):
    """One flipped bit in the link of h, in each slot of K, sends the test of the slot to the shift of another coefficient."""
    n.group()
    def one(): a, g, _ = n.pool(m, edge, **EDGE); Kn = n.true[a].K; return refused(n, Talk(n, [a], [g], m, wires={Kn: {"ta": n.true[Kn].ta ^ 1}}).until(), a)
    return tries(4, one)
def both_release(n, t, u, rows):
    """Among nine the last panels of attempts 0 and 4 are apart, so each releases before the other closes there."""
    t.until("blind 2"), u.until("blind 2"), t.step(), u.step(), t.step(to=(1, 7, 8, 9)), u.step(to=(1, 2, 3, 4))
    return twice(n, t, u, rows)
def rebound(part, first="new"):
    """A batch names a part of an attempt whose run is open. first says which attempt fetches on K first, and whether the old one does so while the batch runs."""
    def play(n):
        a, g, g2 = n.group(M=9).pool(m, "sign", far=True); x = n.true[a]; t = Talk(n, [a], [g], m).until("mark w" if part == "K" else "blind 2")
        pair, = n.pairs(m2, ["sign"], have=[(x.K, None) if part == "K" else (None, x.F)], far=True); job = n.batch(atts=[(None, None)] * 4 + [pair], end=False)
        if first == "during": t.until("shift KF")
        b, = n.ends(job).atts
        if first == "old": t.until("shift KF")
        return both_release(n, t, Talk(n, [b], [g2], m2).until("shift KF"), slice(3) if part == "K" else slice(3, 5))
    return play
def gives_K(n, t, job): return t.z() is not None and (centre(intt(ntt(t.z()[:3] - job.shown[0][:3]) * power(ntt(t.chal()), Q - 2) % Q)) == n.key().s1[:3]).all()
def shown_K(n):
    """A batch names the K of an open run, and is spoiled after this run has spent it. The run then releases."""
    a, g, _ = n.group().pool(m, "sign"); t = Talk(n, [a], [g], m).until("mark w"); F2 = next(f for f in n.spare["F"] if f[2] % 2 == 0)
    job = n.batch(atts=[(n.true[a].K, F2)], end=False); t.until("shift KF"); n.ends(job, False)
    return gives_K(n, t.until(), job)
def locked_twice(n):
    """Two batches name one K. The first is spoiled, and the attempt of the second releases."""
    (Kn, Fn), = n.group().pairs(m, ["sign"]); F2 = next(f for f in n.spare["F"] if f[2] % 2 == 0)
    one, two = n.batch(atts=[(Kn, F2)], end=False), n.batch(gates=1, atts=[(Kn, Fn)], end=False); n.ends(one, False), n.ends(two)
    return gives_K(n, Talk(n, two.atts, two.gates, m).until(), one)
def spent_again(n):
    """A batch names K after Shift has read it. Join closes its attempt."""
    a, g, g2 = n.group().pool(m, lambda s: not s.low.any()); Kn = n.true[a].K; t = Talk(n, [a], [g], m).until("shift KF")
    x, = n.pool(m2, lambda s: not s.low.any(), gates=0, have=[(Kn, None)]); u = Talk(n, [x], [g2], m2).until("shift KF")
    return shifts_K(n, Kn, t, u)
def shifts_K(n, Kn, t, u, i=0):
    if ("shift", i, "K") not in u.log: return False
    E = np.zeros(960, np.int64); E[n.true[Kn].map] = times(t.chal() - u.chal(i), n.key().s1[:3], p).ravel()
    return differ(t.log["shift", 0, "K"] - u.log["shift", i, "K"], E[n.true[Kn].place], p)
def ready_K(runs):
    """A batch names the K of a ready attempt. Both attempts then go on, in one run or in two."""
    def play(n):
        a, g, g2 = n.group().pool(m, lambda s: not s.low.any()); Kn = n.true[a].K; b, = n.pool(m, lambda s: not s.low.any(), gates=0, have=[(Kn, None)])
        if runs == 2: return shifts_K(n, Kn, Talk(n, [a], [g], m).until("shift KF"), Talk(n, [b], [g2], m).until("shift KF"))
        t = Talk(n, [a, b], [g], m).until("shift KF")
        return shifts_K(n, Kn, t, t, 1)
    return play
def shown_spent(n):
    """A batch names K after Shift has read it, and is spoiled."""
    a, g, _ = n.group().pool(m, lambda s: not s.low.any()); x = n.true[a]; Talk(n, [a], [g], m).until("shift KF"); F2 = next(f for f in n.spare["F"] if f[2] % 2 == 0)
    job = n.batch(atts=[(x.K, F2)], end=False); n.ends(job, False)
    return (job.shown[0][:3] == x.nonce[:3]).all()
def unchosen(n):
    n.group(C=()); one = n.batch(8, 8, edge=((911, 100),), far=True); Kn = next(k for k in one.K if k[2] % 2 == 0 and 911 not in n.true[k].map)
    a, g = n.pool(m, "sign", gates=1, have=[(Kn, None)], far=True)
    return not signs(n, a, g)
def gate_lie(how):
    def play(n):
        t_ = np.array([2] + [pow(2, -i, Q) for i in range(1, 10)]) if how == "narrow" else np.zeros(10, np.int64); u_ = np.array([pow(int(x), -1, Q) for x in t_]) if how == "narrow" else t_ + 1
        a, g = n.group().pool(m, "sign", gates=1, lie={0: (u_, t_), "named": (0,) * (how == "named")}); t = Talk(n, [a], [g], m).until("low")
        return opened(n, t, a, g) and np.ptp(n.true[g].m) <= (11 if how == "narrow" else 0)
    return play
def neighbours(n, w0, w2, stage, **k):
    a, _, b, g, g2 = n.group().pool(m, w0, None, w2, **k)
    return a, b, g, g2, Talk(n, [a], [g], m).until(stage)
def one_mask(n):
    a, b, g, g2, t = neighbours(n, None, None, "fetch w"); u = Talk(n, [b], [g2], m).until("fetch w")
    return differ(t.log["fetch", 0, "w"] - u.log["fetch", 0, "w"], fetched(n, t, a) - fetched(n, u, b), p)
def rows(t, j): return [np.concatenate([v, 0 * v[:2]]) for v in t.run(j).log["rows", "P"]]      # the entries of holder j modulo p, with zero for x0 and y0
def cut(v, k): return np.concatenate([v, 0 * v[:-len(v) % k]]).reshape((k, -1) + v.shape[1:])
def plain_G(n, t):
    """The first level at the nodes 1 to 7, which x0 and y0 do not enter, with no mask. The judge reads it from the points of the holders, in slot 0."""
    return P.read({j: P.T(P.sum(P.lm(*[cut(v, 8)[1:] for v in rows(t, j)]), 1)) for j in n.h}, 0)
def plain_Y(n, t):
    """The last entry at Open without y0, read in the same way."""
    def fold(j):
        Y = rows(t, j)[1]
        for c in t.run(j).log["coins", "P"]: Y = P.sum(P.lm(c[:, None, None], cut(Y, len(c))))
        return Y[-1, 0]
    return P.read({j: fold(j) for j in n.h}, 0)
def shows(x, form): return differ(x, form, p)
def one_level(n):
    a, b, g, g2, t = neighbours(n, "sign", "sign", "mark KF"); u = Talk(n, [b], [g2], m).until("mark KF"); k = ("level", 0, "P", 14)
    return shows((t.log[k] - u.log[k])[:7], plain_G(n, t) - plain_G(n, u))
def no_y0(**c):
    def play(n): a, g, _ = n.group(**c).pool(m, "sign"); t = Talk(n, [a], [g], m).until("open"); return shows(t.log["open", 0, "P"][-1, 0], plain_Y(n, t))
    return play
def one_y0(n):
    a, b, g, g2, t = neighbours(n, "sign", "sign", "open"); u = Talk(n, [b], [g2], m).until("open"); ca, cb = (x.run(1).log["y0", "P"] for x in (t, u))
    return shows(P.lm(cb, t.log["open", 0, "P"][-1, 0]) - P.lm(ca, u.log["open", 0, "P"][-1, 0]), P.lm(cb, plain_Y(n, t)) - P.lm(ca, plain_Y(n, u)))
def fitted_Y(n):
    """A shift of the reply to Open cancels the error of false marks. It reads Top, marks, weights and coins, and guesses that the first factors of all products of Mark are zero. Neighbours in one slot try in turn."""
    def move(b):
        log = b.t.run(1).log; i = len(log["rows", "B"][0]) - 1; size = i + 3
        TX = B.sum(log["weights", "B"] * np.concatenate([b.t.log["top", 0]] + [b.t.log["mark", 0, x] for x in "wKF"])[:, None])
        for c in log["coins", "B"]: size = -(-size // len(c)); TX, i = B.lm(c[i // size], TX), i % size
        b.vals["open", 0, "B"] = b.now["open", 0, "B"] ^ B.lm(error(b.t, B), B.linv(TX))
    def two(): a, _, b, g, g2 = n.pool(m, edge, None, edge, **EDGE); return any(refused(n, Talk(n, [x], [y], m).until(change=both(clear, at("open", move))), x) for x, y in ((a, g), (b, g2)))
    n.group()
    return tries(4, two)
def off(W, n_, by): return at("blind %d" % n_, lambda b: b.vals.update({("blind", 0, n_, W.name): W.sub(b.now["blind", 0, n_, W.name], by(b))}))
def one_beta(n):
    a, _, b, g, g2 = n.group().pool(m, "z", None, "z"); t = Talk(n, [a], [g], m).until(change=clear)
    beta = B.lm(mu_of(t, 1, 1, B) ^ t.told["blind", 0, 1, "B"], B.linv(error(t, B)))
    return refused(n, Talk(n, [b], [g2], m).until(change=both(clear, off(B, 1, lambda x: B.lm(beta, error(x.t, B))))), b)
def one_blind(n):
    a, b, g, g2 = n.group(omega=38).pool(m, "hints", "hints"); t = Talk(n, [a], [g], m).until(change=flat)
    beta = F.lm((mu_of(t, 2, 0, F) + t.told["blind", 0, 2, "F"]) % Q, F.linv(error(t, F, t.log["low", 0])))
    return refused(n, Talk(n, [b], [g2], m).until(change=both(flat, off(F, 2, lambda x: F.lm(beta, error(x.t, F, x.t.log["low", 0]))))), b)
def one_mu(n):
    a, b, g, g2 = n.group().pool(m, "sign", "z"); t = Talk(n, [a], [g], m).until(); known = mu_of(t, 1, 1, B)
    return refused(n, Talk(n, [b], [g2], m).until(change=both(clear, at("blind 1", lambda x: x.vals.update({("blind", 0, 1, "B"): known})))), b)
def two_batches(part):
    def play(n):
        (k1, f1), (k2, f2) = n.group().pairs(m, ["sign", None, None])[::2]; x = (k1, f2) if part == "K" else (k2, f1)
        one, two = n.batch(gates=2, atts=[(k1, f1)], end=False), n.batch(atts=[x], end=False); n.ends(one), n.ends(two)
        return shifts(n, *(Talk(n, j.atts, [g], m).until("shift KF") for j, g in zip((one, two), one.gates)), one.atts[0]) or all(j.atts[0] in n.h[2].items for j in (one, two))
    return play
def part_twice(n):
    (k1, f1), = n.group(M=9).pairs(m, ["sign"], far=True); (k2, _), = n.pairs(m2, ["sign"], have=[(None, f1)], far=True)
    job = n.batch(gates=2, atts=[(k1, f1)] + [(None, None)] * 3 + [(k2, f1)]); (a, b), (g, g2) = job.atts, job.gates
    return both_release(n, Talk(n, [a], [g], m), Talk(n, [b], [g2], m2), slice(3, 5))
def other_kid(n):
    a, g, _ = n.group(keys=2).pool(m, "low"); Talk(n, [a], [g], m).until(); b, g2 = n.pool(m, "z", gates=1, kid=n.kids[1], have=[(n.true[a].K, None)])
    return Talk(n, [b], [g2], m, kid=n.kids[1]).until(change=clear).z() is not None
def replayed(n):
    one = n.group().batch(8, 8); y = lambda a, b: np.r_[n.true[a].nonce[n.true[a].map], n.true[b].nonce[n.true[b].map]].reshape(5, 256)
    pair = next((a, b) for a in one.K for b in one.F if a[2] % 2 == b[2] % 2 == 0 and stock(n.key(), y(a, b), m).why == "sign"); two = n.batch(gates=2, atts=[pair]); (a,), (g, g2) = two.atts, two.gates
    t = Talk(n, [a], [g], m).until(); n.batch(r=one.r), n.batch(r=two.r)
    return twice(n, t, Talk(n, [a], [g2], n.other(a)).until())
def some_prepare(n):
    (k1, f1), = n.group().pairs(m, ["sign"]); f2 = next(f for f in n.spare["F"] if f[2] % 2 == 0); n.ends(n.batch(atts=[(k1, f2)], prep=(1, 2, 3), end=False), False)
    job = n.batch(gates=1, atts=[(k1, f1)], prep=(1, 4, 5))
    return signs(n, job.atts[0], job.gates[0])
def odd_request(how):
    def play(n):
        (k1, f1), = n.group().pairs(m, ["z"]); job = n.batch(gates=1, atts=[{"one": (k1, None), "kinds": (f1, k1)}.get(how, (k1, f1))], **{"O": dict(O=(1, 2, 3)), "cap": dict(K=17)}.get(how, {}))
        t = Talk(n, job.atts, job.gates, m).until(change=clear)
        return t.z() is not None and refused(n, t, job.atts[0])
    return play


def apart(n):
    a, g, g2 = n.group(M=9).pool(m, "sign"); t = Talk(n, [a], [g], m, O=(1, 2, 3, 4, 5)).until()
    return twice(n, t, Talk(n, [a], [g2], n.other(a), O=(1, 6, 7, 8, 9), S=(1, 6, 7)).until())
def halves(n):
    a, g, _ = n.group(M=9).pool(m, None); sets = ((1, 2, 3, 4, 5), (1, 6, 7, 8, 9)); t = Talk(n, [a], [g], m, to=sets[0], senders=sets).until("shift w"); n.side = 1
    return shifts(n, t, Talk(n, [a], [g], m, to=sets[1], senders=sets).until("shift w"), a)
def named_twice(n):
    a, g, _ = n.group().pool(m, None); t = Talk(n, [a, a], [g], m).step(lambda b: b.vals.update({("top", 1): 1 - b.now["top", 1]}))
    return t.stage == "fetch w" and differ(t.log["fetch", 0, "w"] - t.log["fetch", 1, "w"], fetched(n, t, a) - fetched(n, t, a, 1), p)
def two_runs(n): a, g, g2 = n.group().pool(m, None); return shifts(n, Talk(n, [a], [g], m).until("shift w"), Talk(n, [a], [g2], m2).until("shift w"), a)
def gates_(many):
    def play(n): a, g, g2 = n.group().pool(m, "z"); return Talk(n, [a], [g, g2][:many], m).until(change=clear).z() is not None
    return play
def long_run(n): *atts, g = n.group(long=2).pool(m, "z", "z", "z", gates=1); return Talk(n, atts, [g], m).until(change=clear).z() is not None
def one_gate(how):
    """Two low parts open under one gate."""
    def play(n):
        a, b, g, _ = n.group().pool(m, "sign", "sign")
        if how == "twice":
            t = Talk(n, [a, b], [g, g], m).until("low").step(lambda x: x.vals.update({("low", 0): 0 * x.now["low", 0]})).until("low")
            return opened(n, t, a, g) and opened(n, t, b, g, 1)
        if how == "close": x, = n.pool(m, None, gates=0); old = Talk(n, [x], [g], m).close()
        t = Talk(n, [a], [g], m)
        if how == "close": old.close()
        if how in ("spent", "stop"): t.until("low")
        if how == "stop": t.close()
        u = Talk(n, [b], [g], m)
        return opened(n, t.until("low"), a, g) and opened(n, u.until("low"), b, g)
    return play
def run_kid(n):
    n.group(keys=2)
    def one(): a, = n.pool(m, "sign", gates=0); g, = n.pool(m, gates=1, kid=n.kids[1]); return opened(n, Talk(n, [a], [g], m, kid=n.kids[1]).until("low"), a, g)
    return tries(4, one)
def one_name(n):
    a, b, g, _ = n.group().pool(m, None, None); t = Talk(n, [a], [g], m).close(); u = Talk(n, [b], [g], m); k = ("top", 0)
    return (k, 2) in u.raw and (t.raw[k, 2] ^ u.raw[k, 2] == term(t, 2, k) ^ term(u, 2, k)).all()
def split_mu(n):
    a, g, _ = n.group().pool(m, "sign", far=True)
    return ("low", 0) in Talk(n, [a], [g], m, each={j: dict(mu=message_rep(n.key().pk, m2)) for j in (4, 5)}).until().log
def split_gates(n):
    """Requests are split over the two panels of Low."""
    _, a1, _, a3, g, g2 = n.group().pool(m, None, "sign", None, "sign")
    t = Talk(n, [a3], [g], m, each={j: dict(gates=(g2,)) for j in (4, 5)}).until("low"); one = opened(n, t, a3, g); t.close()
    return one and opened(n, Talk(n, [a1], [g], m, each={j: dict(gates=(g2,)) for j in (2, 3)}).until("low"), a1, g)
def split_S(n):
    """Two sets with the same honest members. The pads cancel, and the sum has the weights of two sets."""
    a, g, _ = n.group(C=(1, 6), M=7, f=2, T=4, panel=4).pool(m, None); S1, S2, k = (1, 2, 3, 4), (6, 2, 3, 4), ("top", 0)
    t = Talk(n, [a], [g], m, S=S1, each={4: dict(S=S2), 6: dict(S=S2)})
    strip = lambda j, l: t.raw[k, j] ^ B.prf(t.raw[k, j].shape, n.h[l].disk.pairs[j], "pad", 1, t.sent[j]["g"], k, top=2)
    return (strip(2, 1) ^ strip(3, 1) ^ strip(4, 6) == term(t, 2, k) ^ term(t, 3, k) ^ term(t, 4, k)).all()
def split_level(n):
    """Levels come from two halves of nine, and one half gets another reply to the first level. The cheater plays both views."""
    a, g, _ = n.group(M=9).pool(m, "sign"); sets = ((1, 2, 3, 4, 5), (1, 6, 7, 8, 9)); t = Talk(n, [a], [g], m, senders=sets); n.side = 1
    twin = n.h[1].start(kid=n.kid, mu=t.mu, hM=H("message", m), O=t.O, S=(1, 2, 3), atts=(a,), gates=(g,), senders=sets); one, two = ("level", 0, "P", 14), ("level", 0, "P", 28)
    def move(b):
        nonlocal twin
        other = dict(b.vals)
        if one in b.vals: b.vals[one] = P.sum(np.stack([t.raw[one, j] for j in sets[0]])); other[one] = (b.vals[one] + 1) % p; b.each = dict.fromkeys(sets[1][1:], other)
        twin = n.h[1].reply(run=twin["run"], vals=other)
    t.until("level", move); mine = next(x["val"] for x in twin["places"] if x["name"] == two); R = n.h[1].runs[twin["run"]]
    sums = [(P.sum(np.stack([x] + [t.raw[two, j] for j in half[1:]])), P.sum(np.stack([y] + [term(t, j, two) for j in half[1:]])))
            for half, x, y in ((sets[0], t.raw[two, 1], term(t, 1, two)), (sets[1], mine, R.log["term", two]))]
    return all((x == y).all() for x, y in sums) and (sums[0][0] != sums[1][0]).any()
def kernel(early):
    """A shift of the live slot, with shifts of empty slots in the kernel of weights that are known before the reply."""
    def play(n):
        a, g, _ = n.group().pool(m, edge, **EDGE)
        def move(b):
            al = weights("P", 58, b.t.run(1).shifted if early else H("chain", b.t.run(1).r, b.t.lead["g"]), (a, 0))[26:43]; d = np.zeros(17, np.int64); d[0] = 500
            d[1:4] = solve3(al[1:4].T, -500 * al[0] % p, p); b.vals["shift", 0, "K"] = (b.now["shift", 0, "K"] + d) % p
        return refused(n, Talk(n, [a], [g], m).until(change=at("shift KF", move)), a)
    return play
def lied(*change, want=edge, **k):
    def play(n): a, g, _ = n.group(**k).pool(m, want, **(EDGE if want is edge else {})); return refused(n, Talk(n, [a], [g], m).until(change=both(*change)), a)
    return play
first = np.eye(1, 17, dtype=np.int64)[0]
cancel = lied(bump("shift KF", ("shift", 0, "K"), 500 * first, p), bump("shift KF", ("shift", 0, "F"), -500 * first[:15], p))
def wide_low(n):
    a, g, _ = n.group(omega=30).pool(m, "hints")
    return refused(n, Talk(n, [a], [g], m).until(change=at("low", lambda b: b.vals.update({("low", 0): b.now["low", 0] + Q * np.sign(ct0(b.t))}))), a)
def banded(how):
    """One hint too many, at a place in doubt."""
    def play(n):
        n.group(omega=38)
        for _ in range(12):
            a, g = n.pool(m, lambda s: s.why in ("sign", "hints"), gates=1); t = Talk(n, [a], [g], hinted(n, a)).until("band")
            if t.stage != "band": continue
            D = counts(t)[1]; e = ct0(t)[D]
            if how == "under" and not (hints(t.told["low", 0][D] - t.log["band", 0], e, t.top()[D]) & (e > 0)).any(): continue
            false = lambda b: b.vals.update({("band", 0): {"true": b.now["band", 0], "wide": b.now["band", 0] - Q * np.sign(e), "under": b.now["band", 0] - Q * (e > 0)}.get(how, np.where(e > 0, 0, 1023))})
            again = at("blind 3", lambda b: b.vals.update({("blind", 0, 3, "F"): -mu_of(b.t, 2, 0, F) % Q}) if how == "pair" else None)
            return refused(n, t.until(change=both(at("band", false), again)), a)
    return play
def past_count(n):
    a, g, _ = n.group(omega=30).pool(m, "hints"); t = Talk(n, [a], [g], m).until("band")
    return t.stage == "band" and counts(t)[0].sum() > 30 and counts(t)[1].any() and (t.log["band", 0] == n.true[g].m[counts(t)[1]]).all()
def raw_top(n): a, g, _ = n.group().pool(m, None); t = Talk(n, [a], [g], m); return (t.raw[("top", 0), 2] == term(t, 2, ("top", 0))).all() and reads_others(B, (1, 2, 3))
def split_reply(n):
    a, g, _ = n.group().pool(m, "sign"); t = Talk(n, [a], [g], m).until("shift w").step(lambda b: b.each.update({2: {k: (v + 1) % p for k, v in b.now.items()}})); k = ("mark", 0, "w")
    return (t.log[k] == B.sum(np.stack([term(t, j, k) for j in n.h]))).all()
def one_pad(n): a, b, g, _ = n.group().pool(m, None, None); t = Talk(n, [a, b], [g], m); return (t.raw[("top", 0), 2] ^ t.raw[("top", 1), 2] == term(t, 2, ("top", 0)) ^ term(t, 2, ("top", 1))).all()
def lane(n):
    n.group()
    def one(): one_ = n.batch(8, 0, **EDGE); a, g = n.pool(m, edge, gates=1, have=[(next(k for k in one_.K if k[2] in (2, 4, 6)), None)], far=True); return refused(n, Talk(n, [a], [g], m).until(), a)
    return tries(5, lambda: safe(lambda _: one())(n))
def false_top(n):
    a, g, _ = n.group().pool(m, "sign")
    return opened(n, Talk(n, [a], [g], m).until("low", bump("top", ("top", 0), np.eye(1, 6144, dtype=np.uint8)[0], 2)), a, g)
def coin_known(n):
    a, g, _ = n.group().pool(m, "z"); done_ = []
    def move(b):
        k = next((k for k in b.now if k[:3] == ("level", 0, "B")), None)
        if k and not done_:
            c = B.basis(15, B.prf((3,), "coin", b.t.lead["g"], k[1:]).tobytes()); D = B.sum(b.t.run(1).log["weights", "B"][6144:] * np.concatenate([b.t.log["mark", 0, x] for x in "wKF"])[:, None])
            b.vals[k] = b.now[k].copy(); b.vals[k][0] ^= B.lm(B.lm(c[0], D), B.linv(c[0] ^ c[1])); done_.append(1)
    return refused(n, Talk(n, [a], [g], m).until(change=both(clear, move)), a)
def at_node(n): n.plant = True; return lied(clear, want="z")(n)
def no_blind(n): return lied(flat, off(F, 2, lambda b: error(b.t, F, b.t.log["low", 0])), want="hints", omega=38)(n)
def one_ahead(how):
    """One honest party, outside the last panel, lists first. The others then get the reply that fits."""
    def play(n):
        a, g, _ = n.group(omega=38).pool(m, "hints"); t = Talk(n, [a], [g], m).until("blind 2", flat); wait = dict(t.sent); t.step(to=(1, 5)); early = dict(t.sent)
        if t.stage != "list": return False
        at_ = lambda x: F.sum(np.stack([F.sc(w, early[l]["points"][0]) for l, w in zip((1, 5), F.lag((1, 5), x))])); rest = (2, 3, 4)
        t.sent, t.stage = wait, "blind 2"; t.step(lambda b: b.each.update({j: {("blind", 0, 2, "F"): -at_(0 if how == "value" else j) % Q} for j in rest}), to=rest); t.sent |= early
        def mirror(b):
            for v in rest: b.each[v] = dict(points={l: t.sent[v]["points"] for l in (1, 2)}, sum=B.sum(np.stack(list(t.sent[v]["macs"].values()))))
        t.sent[1]["macs"] = {v: n.h[1].mac(1, v, 2, (t.sent if n.h[1].forms("e in the MACs") else wait)[v]["g"], early[1]["points"]) for v in rest + (5,)}
        return refused(n, t.step(mirror if how == "mirror" else None, to=rest), a)
    return play
def bent(own):
    """A list through the value that fits and, if own, the point of its reader."""
    def play(n):
        a, g, _ = n.group(omega=38).pool(m, "hints")
        def move(b):
            if b.t.lead["n"] != 2: return
            e = b.t.told["blind", 0, 2, "F"]
            for v in set(n.h) - {1}:
                x = v if own else 1; line = lambda l: F.sum(np.stack([F.sc(w, y) for w, y in zip(F.lag((0, x), l), (-e % Q, b.t.sent[x]["points"][0]))]))
                b.each[v] = dict(points={l: [line(l)] for l in (1, 2)}, sum=b.each[v]["sum"])
        return refused(n, Talk(n, [a], [g], m).until(change=both(flat, at("list", move))), a)
    return play
def unpassed(n): a, g, _ = n.group().pool(m, "low"); return opened(n, Talk(n, [a], [g], m).until("low", clear), a, g)
def outside(n):
    a, g, _ = n.group().pool(m, "low"); t = Talk(n, [a], [g], m).until("low", clear)
    return any(k[0][0] == "low" for k in t.raw if k[1] != 1)
def outside_band(n):
    """A false V leaves many places in doubt, so Band follows check 2."""
    *atts, g = n.group().pool(m, None, None, None, None, "sign", gates=1); e = lambda t: centre(times(t.chal(), n.key().t0, Q).ravel())
    t = Talk(n, atts[4:], [g], m).until("band", at("low", lambda b: b.vals.update({("low", 0): np.where(e(b.t) > 197, e(b.t), G2)})))
    return t.stage == "band" and (t.log["band", 0] == n.true[g].m[count(t.told["low", 0], e(t), t.top())[1]]).all()
def low_bare(*who):
    def play(n): a, g, _ = n.group().pool(m, "sign"); return bare(Talk(n, [a], [g], m, panel=who).until("low"), ("low", 0), F, who)
    return play
def helpers(n): a, g, _ = n.group().pool(m, None); t = Talk(n, [a], [g], m, approve=False, panel=(1, 4, 5)); return (t.log["top", 0] == n.true[a].w1).all()
def fitted_low(n):
    a, g, _ = n.group(omega=38).pool(m, "hints")
    def move(b):
        om, V, ends = weights("F", 1536, b.t.lead["g"], 2), b.now["low", 0], np.logical_or(*counts(b.t)); new = np.where(ends, G2, V); free = np.nonzero(~ends)[0][:4]; d = np.arange(40000, G - 40000) - V[free[3]]
        base, step_ = (solve3(om[free[:3]].T, x % Q, Q) for x in (-F.sum(om * ((new - V) % Q)[:, None] % Q), -om[free[3]]))
        got = (V[free[:3]] + base + step_ * (d[:, None] % Q)) % Q; i = np.nonzero(((got > 40000) & (got < G - 40000)).all(1))[0][0]
        new[free[:3]], new[free[3]] = got[i], V[free[3]] + d[i]; b.vals["low", 0] = new
    return refused(n, Talk(n, [a], [g], m).until(change=at("low", move)), a)
def noise(n):
    """The cheater sits on the last panel and adds 9 to one value of its term. Bytes of zero stand for a triple with over 55 hints, which has no encoding."""
    *_, a, g, g2 = n.group().pool(m, None, None, "sign"); t = Talk(n, [a], [g], m).until(); k = ("z", 0); t.raw[k, 1][0] += 9
    t.log[k] = F.sum(np.stack([v for (x, _), v in t.raw.items() if x == k])); sig = t.signature()
    tally["hints"] = int((high_bits(n.key().mv(t.z()) - times(t.chal(), n.key().t1 << 13, Q)).ravel() != t.top()).sum())
    return sig is not None and any(sig) and not verify(n.key(), sig, m)
def lll(b):
    """Reduces a basis of rows, with the Gram-Schmidt form in double precision."""
    b, k = b.copy(), 1
    while k < len(b):
        for j in range(k - 1, -1, -1): r = np.linalg.qr(b[:k + 1].T.astype(float), "r"); b[k] -= int(round(r[j, k] / r[j, j])) * b[j]
        r = np.linalg.qr(b[:k + 1].T.astype(float), "r")
        if r[k, k]**2 + r[k - 1, k]**2 >= 0.99 * r[k - 1, k - 1]**2: k += 1
        else: b[[k - 1, k]] = b[[k, k - 1]]; k = max(k - 1, 1)
    return b
def full_ring(free=24):
    """The move of fitted_low on values, for products of weights in the field of q^11 elements. A reduced basis of the kernel on a few places keeps them in range."""
    n = Rig(0).group(omega=38); a, g, _ = n.pool(m, "hints"); t = Talk(n, [a], [g], m).until("low"); V, ends = t.log["low", 0], np.logical_or(*counts(t))
    assert pow(10, (Q - 1) // 11, Q) != 1      # y^11 - 10 is irreducible
    w, i = F.prf((80, 11), "weights", t.lead["g"]), np.arange(1536); x, y = w[i // 40], w[40 + i % 40]
    om = sum(np.roll(x[:, s:s + 1] * y % Q, s, 1) * np.where(np.arange(11) < s, 10, 1) for s in range(11)) % Q
    at_ = np.nonzero(~ends)[0][:free]; new = np.where(ends, G2, V); new[at_] = G2
    E = echelon(np.c_[om[at_].T, -F.sum(om * ((new - V) % Q)[:, None] % Q) % Q], Q, range(11))[0]
    b = lll(np.block([[Q * np.eye(11, dtype=np.int64), np.zeros((11, free - 11), np.int64)], [-E[:, 11:free].T % Q, np.eye(free - 11, dtype=np.int64)]]))
    d = np.r_[E[:, free], np.zeros(free - 11, np.int64)]; qq, r = np.linalg.qr(b.T.astype(float))
    for j in range(free - 1, -1, -1): d -= int(round(qq[:, j] @ d / r[j, j])) * b[j]
    new[at_] += d; sure, doubt = count(new, ct0(t), t.top())
    return not F.sum(om * ((new - V) % Q)[:, None] % Q).any() and 197 <= new.min() and new.max() <= G - 197 and not (sure | doubt).any(), abs(d).max()
bound = {}
def safe(play, row=None):
    def run(n):
        try: return play(n)
        except (Over, KeyError): return False
        finally: bound[row] = n.c["omega"]
    return run


shift_K = bump("shift KF", ("shift", 0, "K"), 500, p)
HINTS = dict(want="hints", omega=38)
TABLE = [
    ("M over 2f", "A, M over 2f': honest runs fail", [stalls(M=4)]),
    ("T over f", "A, T over f': the term of one honest party shows at Top", [top_bare(T=2)]),
    ("T within M", "A, T at most M: no run starts", [stalls(T=6)]),
    ("weight", "A, weight at most 49: a live slot has no row, and a refused response leaves", [heavy]),
    ("panel size", "A, panels of f' + 1: honest runs fail", [stalls(panel=2)]),
    ("blocks", "A, blocks reach the number of entries: Open shows a form with no mask", [no_y0(depth=3)]),
    ("restart", "A, a restart drops items: two releases on one nonce", [restored]),
    ("a close erases F, F free", "A and B, a close erases F, with F free at Join: two releases on one F", [serves("F")]),
    ("K goes", "A, K goes if none is carried: it serves a second attempt", [uncarried]),
    ("salt", "B, own salt: replayed batches give two releases on one nonce", [replayed]),
    ("K unspent at Join, join closes", "B, K unspent at Join, with the close at Join: two releases on one K", [serves("K", "shift KF")]),
    ("K free or bound", "B, K free or bound at Join: two batches lock one K, a spoil of the first shows it, and it signs", [locked_twice]),
    ("a spent K goes, K unspent at Join", "A and B, a close erases a spent K, with K unspent at Join: two replies to Shift differ by values of the key", [spent_again]),
    ("a spent K goes, K unspent at Join, K free or bound", "A and B, a close erases a spent K, with both tests on the state of K at Join: two releases on one K", [serves("K")]),
    ("part once, address once", "B, each part once, with no address twice: two releases on one F among nine", [part_twice]),
    ("F free", "B, F free: the same", [rebound("F")]),
    ("slot, slot of the part", "B, slot of the attempt, with reads in the slot of the part: a spoil shows a neighbour, which signs later", [spoiled("slot")]),
    ("batch place", "B, wires and addresses from the record: the same, in another lane", [spoiled("lane")]),
    ("batch map", "B, map from the record: V opens on a low part that no test covered", [remapped("batch")]),
    ("batch map, run map, address", "B, no address for a line that is not chosen, with both maps: a refused response leaves", [remapped("batch run", 911)]),
    ("batch h, run h", "B and C, h from the record at both steps: a refused response leaves", [remapped("batch run", role="h")]),
    ("join closes, K bound, K unspent at Fetch", "B and C, Join closes the old attempt, with K unspent and bound at Fetch: two releases on one K among nine", [rebound("K")]),
    ("join closes, K bound, K unspent at Fetch", "B and C, the same three rules: two replies to Shift differ by values of the key", [ready_K(2)]),
    ("join closes, K bound", "B and C, Join closes the old attempt, with K bound at Fetch: a spoil shows K, which then signs", [shown_K]),
    ("chosen", "B, the bit chosen: an honest run stops on a pass that signs", [unchosen]),
    ("row of the root", "B, row of the root: V opens under a gate of width 11", [gate_lie("narrow")]),
    ("row of the inverse", "B, row of the inverse: V opens under a known gate", [gate_lie("zero")]),
    ("named gates", "B, a named gate gives no output: the same", [gate_lie("named")]),
    ("own mask", "B, own masks: two replies to Fetch differ by values of the key", [one_mask]),
    ("own level", "B, own masks of levels: two replies differ by a form with no mask", [one_level]),
    ("own y0", "B, own y0: two replies to Open give a form with no mask", [one_y0]),
    ("own beta", "B, own blind of check 1: false marks pass", [one_beta]),
    ("own blind", "B, own blind of a gate: a false V passes", [one_blind]),
    ("own mu", "B, own last mask: false marks pass", [one_mu]),
    ("fail drops", "B, fail drops parts and frees none: a part that a spoil has shown signs", [spoiled("own")]),
    ("O all, senders are all M", "C, O holds all, with senders, MACs and panels then read from O: two releases on one nonce among nine", [apart]),
    ("S size", "C, size of S: the term of one honest party shows at Top", [top_bare((1, 2))]),
    ("S once", "C, distinct members of S: the same", [top_bare((1, 1, 2))]),
    ("approved", "C, approval: a forgery", [forged("none")]),
    ("mu, mu from the approval", "C, equal copies, at members of S that then read the copy: a forgery", [forged("mu")]),
    ("attempt once", "C, each attempt once: two replies to Fetch differ by values of the key", [named_twice]),
    ("ready", "C, ready: two replies to Shift differ by values of the key", [two_runs]),
    ("start takes", "C, the request takes the attempt: the same", [two_runs]),
    ("gate free", "C, gate free: two low parts open under one gate", [one_gate("spent")]),
    ("gate once, gate locked", "C, each gate once, with the lock at the list: the same", [one_gate("twice")]),
    ("start locks, gate locked", "C, the request locks the gate, with the lock at the list: the same", [one_gate("both")]),
    ("gate spent", "C, gate spent with the list: the same", [one_gate("stop")]),
    ("close once, own gate, gate locked", "C, one close, on its own gate, with the lock at the list: the same", [one_gate("close")]),
    ("run kid", "C, kid of the items: V opens on a low part that no test covered", [run_kid]),
    ("run place", "C, position from the record: high bits open on one message, and the attempt signs another", [moved(False)]),
    ("run place, run map, run h, address", "C, position, map, h and addresses from the record: two releases on one nonce", [moved(True)]),
    ("run map", "C, map from the record: V opens on a low part that no test covered", [remapped("run")]),
    ("run theta", "C, opened links from the record: a refused response leaves, in up to four tries", [theta]),
    ("name reads items", "C, the name reads the attempts: two messages leave under one pad", [one_name]),
    ("name reads S", "C, the name reads S: a sum opens under the weights of two sets among seven", [split_S]),
    ("name reads gates", "C, the name reads the gates: two low parts open under one gate", [split_gates]),
    ("chain reads replies", "C, replies enter the chain: a shift in the kernel of the weights passes", [kernel(False)]),
    ("form of values, range of Low", "C, residues under q, with the range of V: a refused response leaves", [wide_low]),
    ("form of values, range of Band", "C, residues under q, with the range of Band: the same", [banded("wide")]),
    ("pads", "C, pads: single terms show", [raw_top]),
    ("pads read the digest", "C, pads read the digest: a sum opens on split views", [split_reply]),
    ("pads name the place", "C, pads name the place: two messages leave under one pad", [one_pad]),
    ("own lane", "C, each term in its own lane: a refused response leaves", [lane]),
    ("Top from S", "C, Top from S: high bits open with no approval", [helpers]),
    ("all send", "C, all M send: two replies to Shift differ by values of the key among nine", [halves]),
    ("K spent", "C, K spent at Fetch: two releases on one K", [serves("K")]),
    ("marks", "C, marks are zero: a refused response leaves", [lied()]),
    ("row of Top", "C, row of Top: V opens on false high bits", [false_top]),
    ("row of Fetch", "C, rows of Fetch: a refused response leaves", [lied(bump("fetch KF", ("fetch", 0, "K"), 500, p))]),
    ("row of Shift", "C, rows of Shift: the same", [lied(shift_K)]),
    ("row of Mark", "C, rows of Mark: the same", [lied(clear)]),
    ("rows through all parts", "C, rows numbered through all parts: two shifts cancel", [cancel]),
    ("weights after the rows", "C, weights after the last row: a shift in their kernel passes", [kernel(True)]),
    ("x0", "C, x0: a shift of the reply to Open lets false marks pass, in up to eight tries", [fitted_Y]),
    ("y0", "C, y0: Open shows a form with no mask", [no_y0()]),
    ("all send levels", "C, all M send levels: two sums open under one mask among nine", [split_level]),
    ("coin after the reply", "C, coin after the reply: a false level ends the lie", [coin_known]),
    ("coin", "C, coin off the nodes: false marks pass at a planted coin", [at_node]),
    ("blind", "C, the blind: a false V passes", [no_blind]),
    ("e in the MACs", "C, the last reply in the MACs: a false V passes after one list", [one_ahead("value")]),
    ("MACs", "C, MACs of all others: a bent list passes", [bent(True)]),
    ("zero in B", "C, zero over bits: false marks pass", [lied(clear)]),
    ("zero in P", "C, zero modulo p: a false Shift passes", [lied(shift_K)]),
    ("zero in F", "C, zero modulo q: a false V passes", [lied(flat, **HINTS)]),
    ("own pass 1", "C, pass of check 1: V opens on a refused low part", [unpassed]),
    ("own pass 2", "C, pass of check 2: a refused response leaves", [lied(flat, **HINTS)]),
    ("own pass 3", "C, pass of check 3: the same", [banded("false")]),
    ("panels, size of a picked panel", "C, panels from the profile, with f' + 1 members: the term of one honest party shows at Low", [low_bare(1, 2)]),
    ("count", "C, the count: Band opens with more sure places than the bound", [past_count]),
    ("count after Band", "C, the count after Band: a refused response leaves", [banded("true")]),
    ("weights under Blind", "C, weights under Blind: a false V in their kernel passes", [fitted_low]),
    ("second pair", "C, second pair for check 3: a false Band passes", [banded("pair")]),
]
IDLE = [
    ("own K", "the test that K is still bound at a close", [late_close]),
    ("a spent K goes", "the erasure of a spent K alone", [spent_again]),
    ("a close erases F", "the erasure of F alone", [serves("F")]),
    ("a drop closes", "the close of a run at a drop", [dropped("open"), dropped("list")]),
    ("all prepare", "all holders as preparers", [some_prepare]),
    ("no O", "the refusal of O in a batch", [odd_request("O")]),
    ("batch cap", "the cap on a batch", [odd_request("cap")]),
    ("both parts", "both parts or none", [odd_request("one")]),
    ("kinds", "the kinds of parts", [odd_request("kinds")]),
    ("still locked", "the lock at the pass", [two_batches("K")]),
    ("part kid", "the kid of a part", [other_kid]),
    ("batch h", "h from the record in a batch alone", [remapped("batch run", role="h")]),
    ("run h", "h from the record in a run alone", [remapped("batch run", role="h")]),
    ("address", "the address of a line alone", [remapped("batch run", 911)]),
    ("join closes", "the close at Join alone", [rebound("K"), shown_K, serves("K", "shift KF")]),
    ("K unspent at Join", "K unspent at Join alone", [serves("K", "shift KF"), spent_again, shown_spent]),
    ("K unspent at Join, K free or bound", "both tests on the state of K at Join, for two releases or two replies to Shift", [serves("K", "shift KF"), serves("K"), spent_again, two_batches("K")]),
    ("part once", "each part once alone", [part_twice]),
    ("address once", "no address twice alone", [part_twice]),
    ("slot", "the slot of the attempt alone", [spoiled("slot")]),
    ("slot of the part", "reads in the slot of the part alone", [spoiled("slot")]),
    ("O all", "O holds all alone", [apart]),
    ("senders are all M", "all M for senders, MACs and panels alone", [apart]),
    ("panels", "panels from the profile alone", [low_bare(1, 2), low_bare(1, 2, 3)]),
    ("size of a picked panel", "the size of a picked panel alone", [low_bare(1, 2)]),
    ("mu", "equal copies alone", [forged("mu")]),
    ("mu, name reads mu", "equal copies and mu in the name", [forged("mu")]),
    ("mu from the approval", "mu from the approval alone", [forged("mu")]),
    ("K bound", "K bound at Fetch alone", [rebound("K"), shown_K]),
    ("join closes, K bound", "the close at Join and K bound at Fetch, for two releases or two replies to Shift", [rebound("K", x) for x in ("new", "old", "during")] + [ready_K(1), ready_K(2)]),
    ("join closes, K unspent at Fetch", "the close at Join and K unspent at Fetch", [rebound("K", x) for x in ("new", "old", "during")] + [shown_K, ready_K(2)]),
    ("K bound, K unspent at Fetch", "K unspent and bound at Fetch", [rebound("K"), shown_K]),
    ("Verify", "Verify at the coordinator", [noise]),
    ("own x0", "an own x0", [fitted_Y]),
    ("S inside", "S inside the holders", [top_bare((1, 2, 9))]),
    ("run cap", "the cap on a run", [long_run]),
    ("gate count", "the count of gates", [gates_(0), gates_(2)]),
    ("gate once", "each gate once alone", [one_gate("twice")]),
    ("gate locked", "the lock at the list alone", [one_gate("twice"), one_gate("both"), one_gate("close")]),
    ("close once, own gate", "one close on its own gate alone", [one_gate("close")]),
    ("start locks", "the lock at the request alone", [one_gate("both")]),
    ("name reads mu", "mu in the name", [split_mu]),
    ("form of values", "the form of residues alone", [wide_low, banded("wide"), banded("under")]),
    ("range of Low", "the range of V alone", [wide_low]),
    ("range of Band", "the range of Band alone", [banded("wide")]),
    ("own point", "the own point in a list", [bent(False)]),
    ("order of the ends", "the order of the ends in a MAC", [one_ahead("mirror")]),
    ("pass outside the panel", "the pass of a party outside the panel", [outside, outside_band]),
]
if __name__ == "__main__":
    wrap = lambda rows: [(r, text, [safe(x, text) for x in plays]) for r, text, plays in rows if len(sys.argv) < 2 or any(x in r for x in sys.argv[1:])]
    kit.controls(say, wrap(TABLE), wrap(IDLE), HONEST if len(sys.argv) < 2 else (), Rig)
    good, far = full_ring(); say("weights under Blind, on values in the field of q^11 elements: a false V in range, with no hint, lies in their kernel, with 24 places within 2^14 of the middle", good and far < 2**14)
    print("the false term at Release in the play on Verify leaves %(hints)d hints, so this triple has no encoding" % tally)
    print("honest: %(runs)d runs on %(attempts)d attempts, %(carried)d of them on a K that served before; %(signed)d signed, each as the standard does; Band in %(Band)d" % tally)
    print("among them, at a bound of 38 hints: %(low)d runs, %(low_signed)d signed, Band in %(low_Band)d; one more run has a planted mask" % tally)
    print("plays of the table at a lower bound on hints: %(38)d at 38 and %(30)d at 30" % Counter(str(bound.get(x[1])) for x in TABLE))
    print("%d rows with %d plays, %d idle rows; %d of %d checks hold" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(done), len(done))); sys.exit(not all(done))
