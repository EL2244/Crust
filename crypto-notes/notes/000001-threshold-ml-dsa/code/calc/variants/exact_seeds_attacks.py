"""Attacks on the exact signer on seeds (proofs/yedoma.md, Table 6), each under all rules and with one rule dropped.

Run: python3 exact_seeds_attacks.py        (about eight minutes)
All steps after the message run on real points, seeds, pads, folds and Verdict, as in exact_seeds_toy.py: at full size and by Table 2, with each check after the rounds that it covers and rows of Fetch that are not joined.
Key generation and batches are ideal: they run on values and deal their outputs as points.
Holder 1 is corrupt beside the coordinator. It refuses no request, goes on after a failed check, erases nothing, and runs one of two requests on a copy of its memory.
Moves read the sums that the coordinator adds, the public key with t, and the memory of holder 1. Plays read true values to pick attempts and messages, and judges read them to test the gain.
"Stops" are the tests at which honest holders stopped under all rules, or under those that a line keeps. With none, pads or masks hide the value. The last three checks count exactly, on values.
"""
import sys
from collections import Counter

import _exact_engine
from _exact_group import *

done, stops = [], Counter()
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


class Holder(Runner):
    """The request, the run and the close of section 4, for one attempt. All N holders prepare, and the profile fixes T."""
    def go(s, prog):
        req, mem, O, S, N, T, bad = s.req, s.mem, s.prep, s.req["S"], s.keys.N, s.keys.T, s.j == 1
        name = req["attempt"]; att, gate = mem.get(name), mem.get(req["gate"])
        tests = {"T members": len(O) == T and set(O) <= set(s.keys.all), "O distinct": len(set(O)) == len(O), "all preparers": T < N or set(O) == set(s.keys.all), "f + 1 approvers": len(S) > s.f,
                 "S distinct": len(set(S)) == len(S), "S inside O": set(S) <= set(O), "2T - M > f": T == N or 2 * T - N > s.f, "ready attempt": att and att.state == "ready" and att.K in mem,
                 "free gate": gate and gate.state == "free", "approval": s.j not in S or req["M"] in mem.get("approved", ())}
        for rule, holds in tests.items():
            if not (holds or bad or rule in s.drop): raise Stop(rule)
        if bad: s.drop = (*s.drop, *BOUND)
        s.prep = s.targets = O = tuple(sorted(set(O)))      # (R3) reads O as a set
        att.state, gate.state, K = "running", "locked", mem[att.K]
        label = name[:1] if "attempt in labels" in s.drop else name
        s.rid, s.fixed, n = label, {("top",): tuple(sorted(set(S))) if T == N or "Top from all" in s.drop else O}, 0      # O is fixed at T = M, by the test on all preparers
        s.g = s.other = H("run", sorted(req.items(), key=str))
        try:
            run = prog(s, att, K, gate, mem["key"])
            while True:
                try: step = next(run)
                except StopIteration as end: return end.value
                if step is None: yield from s.round(); continue
                n += 1
                if step in s.drop: continue      # its rows wait for the next check
                s.rid = (label, "check", n)
                ok = yield from s.check()
                s.rid, s.rows = label, []
                if not (ok or bad): raise Stop(step)
        finally:      # to close: erase the attempt, and free or erase the items whose lock or binding is that of this run
            if gate.state == "locked": gate.state = "free"
            if (K.state, K.att) == ("bound", name): K.state = "free"
            for x in [] if bad else [name] + [req["gate"]] * (gate.state == "spent") + [att.K] * ((K.state, K.att) == ("spent", name)): del mem[x]
BOUND = ("K of this attempt", "K not spent")
def spend(s, K, attempt):
    """A run reads K only while it is bound to this attempt, which is two tests, and marks it spent in the same act."""
    for rule, holds in zip(BOUND, (K.att == attempt, K.state == "bound")):
        if not (holds or rule in s.drop): raise Stop(rule)
    K.state = "bound" if "K spent" in s.drop else "spent"
_exact_engine.Runner, _exact_engine.spend = Holder, spend


class Team(Group):
    def __init__(g, N, T, seed): super().__init__(N, 1, seed); g.keys.T, g.atts, g.gates = T, [], []
    def joins(g, carry, drop=()):
        """An honest holder tests that a part is named once, and that it holds it free or bound to an attempt, which it closes as it joins."""
        good = [g.keys.mem[j] for j in g.all[1:]]
        why = "named once" if len(set(carry)) < len(carry) and "named once" not in drop else None if all(k in m and m[k].state != "spent" for k in carry for m in good) else "carried K"
        if why: stops[why] += len(good); return False
        for m in good: [m.pop(m[k].att, None) for k in carry]
        return True
    def play(g, att, gate, msg, away=(), copy=(), **more):
        """One run. Holders in 'away' are not given the request, and 'copy' holds copies of memory. Gives the sums that the coordinator saw, with c and a released z."""
        out, log, _ = g.run(att, gate, msg, mem=dict(copy) | {j: {} for j in away}, **more)
        stops.update(o for j, o in out.items() if j > 1 and j not in away and isinstance(o, str))
        whole = lambda x: np.concatenate([log[x, i] for i in range(3)]) if (x, 2) in log else None
        w1 = word(log.get(("top",), np.zeros(6144, np.uint8)).reshape(4, -1)); ct = challenge(message_rep(g.pub.pk, msg), w1); z = whole("z")
        return Box(log=log, w1=w1.reshape(6, 256), ct=ct, c=sample_in_ball(ct), V=whole("low"), z=z if z is None else centre(z.reshape(5, 256)), att=att, msg=msg)
    def take(g, why, twice=False):
        """A ready attempt, a free gate and one or two messages on which the standard's pass ends as asked."""
        while True:
            if not g.atts: a, b = g.batch(40, 40); g.atts, g.gates = a, g.gates + b
            a = g.atts.pop(); m = g.find(a, "sign" if why == "hints" else why); n = m and twice and g.find(a, why, start=50)
            if m and why == "hints": m = next((x for x in (b"h%d" % i for i in range(1500)) if g.stock(a, x).why == why), None)
            if m and (n or not twice): return (a, g.gates.pop(), m) + (n,) * twice
    def released(g, r): return r.z is not None and (r.z == g.stock(r.att, r.msg).z).all()      # the sums of Release are y + c s1
    def hints(g, r): return int((high_bits(g.mv(r.z) - times(r.c, g.t1 << 13, Q)) != r.w1).sum())
    def signed(g, r): return r.z is not None and g.hints(r) <= 55 and g.verify(g.signature(r), r.msg)
    def shows_w1(g, r): return (r.w1.ravel() == g.true[r.att].w1).all()


PLAIN = {"mark w": "marks on w", "mark KF": "marks on K or F", "range": "range of V", "count": "count of hints", "carried K": "a batch finds K erased"}
def stopped(): return ", ".join(sorted(PLAIN.get(x, x) for x in stops)) or "none"
def both(name, rule, tries, attack, text, more=0):
    stops.clear(); kept = sum(attack(()) for _ in range(tries)); why = stopped(); lost = sum(attack((rule,)) for _ in range(tries + more))
    say(name, kept == 0 and lost > 0, f"{text}: {lost} of {tries + more} without the rule, {kept} of {tries} under all rules (stops: {why})")
def change(prefix, f):
    def move(told, log):
        for k in told:
            if k[0] == prefix: told[k] = f(told[k])
    return move
no_marks = change("mark", lambda e: 0 * e)
solve = lambda c, d: centre(intt(ntt(d % Q) * P.power(ntt(c % Q), Q - 2) % Q))      # d / c
def eliminate(M, m):
    """Solves the system whose last column is the right side, modulo a prime. None if it has no single solution."""
    M, n = M % m, M.shape[1] - 1
    for i in range(n):
        r = np.nonzero(M[i:, i])[0]
        if not len(r): return None
        M[[i, i + r[0]]] = M[[i + r[0], i]]; M[i] = M[i] * pow(int(M[i, i]), -1, m) % m
        x = M[:, i].copy(); x[i] = 0; M = (M - x[:, None] * M[i]) % m
    return None if M[n:].any() else M[:n, n]

g = Team(3, 3, 5)
def refused(move):
    def attack(drop): r = g.play(*g.take("z"), drop=drop, move=move); return g.released(r) and abs(r.z).max() >= G1 - BETA
    return attack
both("row of Mark", ("row", "mark"), 3, refused(no_marks), "false marks release a z that the standard refuses")
zonly = lambda name: lambda told, log: told.update({k: (e + 500) % p for k, e in told.items() if k[0] == name and k[1] != "w"})
both("row of Shift", ("row", "shift"), 8, refused(zonly("shift")), "a shift of 500 releases a refused z")
both("row of Fetch", ("row", "fetch"), 8, refused(zonly("fetch")), "an error of 500 releases a refused z")

def low(drop):
    a, gate, m = g.take("low"); r = g.play(a, gate, m, drop=drop, move=no_marks)
    return r.V is not None and ((r.V - g.true[gate]) % Q == (G2 - centre(g.mv(g.true[a].y) - G * r.w1) + times(r.c, g.s2, Q)).ravel() % Q).all()
both("check 1", "check 1", 3, low, "V opens on an attempt that fails on its low part")

def fewer(drop):      # the coordinator moves all of V to the middle
    r = g.play(*g.take("hints"), drop=drop, move=change("low", lambda e: 0 * e + G2)); return g.released(r) and g.hints(r) > 55
both("check 2", "check 2", 3, fewer, "a false V releases a triple with over 55 hints")
def band(drop):
    while True:
        a, gate, m = g.take("hints")
        def move(told, log):      # each place in doubt is given the end of the range at which it does not hint
            if ("band", 0) in told:
                V, R, w1 = np.concatenate([log["low", i] for i in range(3)]), 2 * 1023, word(log["top",].reshape(4, -1))
                e = centre(times(sample_in_ball(challenge(message_rep(g.pub.pk, m), w1)), g.pub.t0, Q)).ravel()
                d = np.nonzero(hints(np.maximum(V - R, 197), e, w1) ^ hints(np.minimum(V, G - 197), e, w1))[0]; x = np.where(e[d] > 0, 0, R); at = 0
                for k in sorted(told): told[k], at = x[at:at + len(told[k])], at + len(told[k])
        r = g.play(a, gate, m, drop=drop, move=move)
        if ("band", 0) in r.log: return g.released(r) and g.hints(r) > 55
both("check 3", "check 3", 3, band, "false masks on the band release a triple with over 55 hints")

def again(drop, parts=16, turns=18):
    """Each K serves one attempt after another. The coordinator tells the marks of w as 0 and ends each run after Shift on K. An empty slot reads place 0."""
    atts, (gate,) = g.batch(parts, 1); K_, last, rows, each = tuple(g.keys.mem[1][a].K for a in atts), None, [], True
    for _ in range(turns):
        now = [g.play(a, gate, b"m", drop=drop, move=no_marks, rounds=6) for a in atts]
        for k, one, two in zip(K_, last or (), now):
            d, v = one.c - two.c, (one.log["shift", "K"] - two.log["shift", "K"]) % p
            each &= (v == times(d, g.s1[:3], p).ravel()[g.true[k].slots.place]).all(); rows.append(np.r_[d[:1], -d[:0:-1], v[-1]])
        last, made = now, g.batch(parts, 0, K_, drop=drop)
        if made is None: return False
        atts = made[0]
    got = eliminate(np.array(rows), p)
    return each and got is not None and (centre(got, p) == g.s1[0]).all()
both("K is spent", "K spent", 1, again, "values of Shift on one K differ by a coefficient of (c - c')s1 in all 17 slots, and 288 runs on 16 parts give a polynomial of s1")

def twice(drop):      # one gate under two openings; the first run ends at the count of hints
    a, gate, m = g.take("hints"); b, _, n = g.take("sign"); t = (g.t1 << 13) + g.pub.t0
    one, two = g.play(a, gate, m, drop=drop), g.play(b, gate, n, drop=drop)
    if not g.signed(two): return False
    u = (G2 - centre(g.mv(two.z) - times(two.c, t, Q) - G * two.w1)).ravel(); got = (G * one.w1.ravel() + G2 - (one.V - two.V + u)) % Q
    return one.z is None and (got == (g.mv(g.stock(a, m).z) - times(one.c, t, Q)).ravel() % Q).all()
both("the gate is spent", "gate spent", 2, twice, "a release gives Az - ct of an attempt that the standard refuses for its hints")

def labels(drop):
    (a, gate, m), (b, _, n) = g.take("low"), g.take("low")
    if a[0] != b[0]: return labels(drop)
    one, two = g.play(a, gate, m, drop=drop, rounds=2), g.play(b, gate, n, drop=drop, rounds=2)
    return (((one.log["fetch", "w"] - two.log["fetch", "w"]) % p).reshape(26, 24)[-1] == times(one.c - two.c, g.s2, p).reshape(24, 64)[:, 0]).all()
both("the attempt in labels", "attempt in labels", 2, labels, "two replies to Fetch differ by 24 coefficients of (c - c')s2")

a, gate, m = g.take("sign"); g.keys.mem[3]["approved"].discard(m); r = g.play(a, gate, m, S=(1, 3), approve=False)
say("no approval", not g.released(r) and 0.45 < (r.log["top",] == bits(g.true[a].w1, 4).ravel()).mean() < 0.55, "under all rules, if the honest member of S has not approved, it sends nothing, w1 does not open and no z is released")

def two_sets(h, first, second, restored=()):
    def attack(drop):
        a, gate, m, n = h.take("sign", twice=True); old = {j: h.snapshot(j) for j in (1,) + restored}
        for x in old.values(): x["approved"].add(n)
        one, two = h.play(a, gate, m, O=first, drop=drop), h.play(a, gate, n, O=second, drop=drop, copy=old)
        return h.signed(one) and h.signed(two) and (solve(one.c - two.c, one.z - two.z) == h.s1).all()
    return attack
both("2T - M > f", "2T - M > f", 2, two_sets(Team(5, 3, 5), (1, 2, 3), (1, 4, 5)), "among five holders two online sets release on one nonce, which gives s1")
h = Team(4, 3, 4)
say("limit: a restored party", two_sets(h, (1, 2, 3), (1, 2, 4), (2,))(()), "under all rules, among four holders with three online, one restored party beside one cheater gives s1")
def early(h, O, then, away):      # Top opens on one message, and a second run ends on another
    def attack(drop):
        a, gate, m, n = h.take("sign", twice=True); one = h.play(a, gate, n, O=O, S=(1, 4), away=away, copy={1: h.snapshot(1)}, drop=drop, rounds=1)
        return h.shows_w1(one) & h.signed(h.play(a, gate, m, O=then, S=(1, 2), drop=drop))
    return attack
both("Top from all of a varying O", "Top from all", 2, early(h, (1, 2, 4), (1, 2, 3), (2,)), "w1 opens on one message, and the same attempt signs another")

def left(party):
    """The public factor of each entry of a_j and b_j, and of x0, in the value that Open shows modulo p."""
    L = party.log["P"]; plan, at, c = [b for b, _ in L.coins], np.arange(sum(len(o) for _, o in L.left) + 1), None
    for i, (b, z) in enumerate(L.coins):
        x = np.concatenate(basis(W_, b, z.tobytes()))[at // int(np.prod(plan[i + 1:], dtype=int)) % b]; c = x if c is None else W_.mul(c, x)
    c[:-1] = W_.mul(c[:-1], np.concatenate([o for _, o in L.left])); out, at = {}, 0
    for (kind, x), o in L.left:
        out.setdefault((kind, x), []).append(c[at:at + len(o)].reshape(SLOTS[x][1], -1, DEG).sum(1) % p); at += len(o)
    return {k: np.stack(v, 1) for k, v in out.items()}, c[-1:]
PAIRS, seen = ((("w", 2), ("w", 3)), (("w", 2), ("K", 0)), (("w", 2), ("F", 0)), (("K", 0), ("K", 1)), (("K", 0), ("F", 0)), (("F", 0), ("F", 1))), []
def search(D, aim):
    """Places that fit the equation, in the first two slots of w and one of these pairs of slots, if all others are empty. A near place at index 0 reads as an empty slot."""
    key = lambda v: (v % p @ p**np.arange(6)).ravel(); first = key(D["w"][0][:, None, :6] + D["w"][1][None, :, :6]); order = np.argsort(first); first = first[order]
    for (x, i), (y, k) in PAIRS:
        rest = key(aim[:6] - D[x][i][:, None, :6] - D[y][k][None, :, :6]); at = np.searchsorted(first, rest) % len(first)
        for n in np.nonzero(first[at] == rest)[0]:
            got = {("w", 0): order[at[n]] // 1536, ("w", 1): order[at[n]] % 1536, (x, i): n // len(D[y][k]), (y, k): n % len(D[y][k])}
            if not ((aim - sum(D[z][j][v] for (z, j), v in got.items())) % p).any(): return {s: v for s, v in got.items() if v}
def opens(drop):
    """Holder 3 alone is given a request under O = {1, 2, 3}, whose panel for Open is {1, 3}, and made-up replies. Levels stay with all of O. Then {1, 2, 4} signs on this attempt.
    Under all rules the pad of holder 2 hides the first opening."""
    a, gate, m = h.take("sign"); one = h.play(a, gate, m, O=(1, 2, 3), S=(1, 2), away=(2,), copy={1: h.snapshot(1)}, drop=drop, move=no_marks); two = h.play(a, gate, m, O=(1, 2, 4), drop=drop)
    (c1, u1), (c2, u2) = left(one.log["party"][1]), left(two.log["party"][1]); aim, D = W_.sub(W_.mul(u2, one.log["open", "P"]), W_.mul(u1, two.log["open", "P"]))[0], {}
    mix = lambda x: W_.sub(W_.mul(c1[x].reshape(-1, DEG), u2), W_.mul(c2[x].reshape(-1, DEG), u1)).reshape(c1[x].shape)
    for x in "wKF":
        A_, B_ = mix(("shift", x)), mix(("fetch", x)); aim = (aim - A_[:, 0].sum(0) - B_[:, 0].sum(0)) % p
        D[x] = (A_[:, :, None] - A_[:, :1, None] + B_[:, None] - B_[:, None, :1]).reshape(len(A_), -1, DEG) % p
    t = h.true[a]; true = {(x, j): v for x, S in (("w", t.w), ("K", h.true[t.K].slots), ("F", t.F)) for j, v in enumerate(S.place) if v}
    hit = h.signed(two) and search(D, aim) == true; seen.extend([(hit, any(set(true) <= {("w", 0), ("w", 1), *x} for x in PAIRS), len(true))] * len(drop))
    return hit
both("Open from all of O", "Open from all", 4, opens, "two openings under one x0 give all near places of a released attempt, by a search over the first two slots of w and two more", more=16)
sizes_ = lambda hit: ", ".join(str(n) for n in sorted(n for a, _, n in seen if a == hit))
say("  its reach", all(a == b for a, b, _ in seen), f"the search finds each set that lies in its slots; the sets found have {sizes_(True)} places, and those missed {sizes_(False)}")

def unasked(S):      # only the cheater approves
    def attack(drop):
        a, gate, m = h.take("sign")
        for j in h.all: h.keys.mem[j]["approved"].discard(m)
        return h.signed(h.play(a, gate, m, O=(1, 2, 4), S=S, approve=False, drop=drop))
    return attack
both("S lies inside O", "S inside O", 2, unasked((1, 3)), "with an approver outside O, a message that no honest holder approved is signed")
both("f + 1 approvers", "f + 1 approvers", 2, unasked((1,)), "with the cheater as the only approver, the same")
both("distinct members of S", "S distinct", 2, unasked((1, 1)), "with the cheater named twice, the same")
both("distinct members of O", "O distinct", 2, early(h, (1, 1, 4), (1, 2, 3), ()), "at T = 3 of 4 an O that names the cheater twice holds one honest holder, so w1 opens on one message, and the same attempt signs another")
stops.clear(); four = early(Team(4, 4, 6), (1, 1, 2, 4), (1, 1, 2, 3), (2,)); r = [four(d) for d in ((), ("O distinct",), ("all preparers",), ("O distinct", "all preparers"))]
say("  at T = M = 4", r == [False, False, False, True], f"such an O counts as fixed, with the same end under checks with folds, only if the test on all preparers is dropped too (stops: {stopped()})")
def shared(drop, order=1):      # a batch carries one free K into two attempts, and binds it to the second
    while True:
        a, gate, m = g.take("low"); g.play(a, gate, m); K = g.keys.mem[1][a].K; stops.pop("mark w"); b = g.batch(2, 2, (K, K), drop=drop)
        if b is None: return False
        ms = [g.find(x, "sign", start=50 * i) for i, x in enumerate(b[0])]
        if all(ms): break
    one, two = (g.play(*x, drop=drop) for x in list(zip(*b, ms))[::order])
    return g.signed(one) and g.signed(two) and (solve(one.c - two.c, one.z[:3] - two.z[:3]) == g.s1[:3]).all()
once = ("named once",); stops.clear(); r = [shared(d) for d in ((), once, BOUND, once + BOUND[:1], once + BOUND[1:])]; why = stopped()
say("a part is named once, and read while bound", not any(r) and shared(once + BOUND), f"a batch names one K twice: with both rules dropped two runs in turn release on it, which gives three polynomials of s1; either rule stops this, and so does either test of the second (stops: {why})")
stops.clear(); say("  in the other order", not shared(once + BOUND, -1), f"if the attempt to which K is bound runs first, its close erases K (stops: {stopped()})")

x1, x2 = np.meshgrid(np.arange(p), np.arange(p))      # two lines, on the sum and on the difference of two hidden numbers; the first also adds a known number
fold = lambda T: (T & 1023) + 3 * ((T >> 10) + 1)
def spread(view, hidden, n):
    """The largest and the mean distance of the hidden value from uniform, given the view."""
    at = np.unique(view, return_inverse=True)[1]; c = np.zeros((at.max() + 1, n)); np.add.at(c, (at, hidden), 1); d = np.abs(c / c.sum(1, keepdims=True) - 1 / n).sum(1) / 2
    return d.max(), d @ c.sum(1) / c.sum()
def key_lines(known):
    """Step 3 of key generation: each line also adds its coefficient plus 4. The first line is dropped, and the second is kept and opens whole."""
    view, s2 = [], []
    for s in range(9):
        F_ = fold(x1 + x2 + known + s) % 1024; on = F_ < 64
        for t in range(9): top = ((x1 - x2)[on] + t) % p + 3; view.append((64 * top + F_[on])[top >= 64]); s2.append(np.full(len(view[-1]), t))
    view, s2 = np.concatenate(view), np.concatenate(s2)
    return spread(view >> 6, s2, 9)[0], *spread(view, s2, 9)
r = np.array([key_lines(k) for k in range(0, 1024, 64)])
say("the top four digits first", r[:, 0].max() < 1e-9 < r[:, 1].min(), "on two lines of key generation that share two hidden numbers, a dropped line leaves the coefficient on the other uniform; "
    "if all its digits open, this coefficient moves by up to %.2f to %.2f, by the known number (8/9 fixes it), and by %.4f in the mean over such pairs" % (r[:, 1].min(), r[:, 1].max(), r[:, 2].mean()))
def digits(b, known):
    F_, top = fold(x1 + x2 + known) % 1024, (x1 - x2) % p + 3; on = (F_ < 64) & (top >= 64); return spread(64 * (top[on] >> b) + (F_[on] >> b), top[on] & 2**b - 1, 2**b)[0]
r = np.array([[digits(b, k) for k in range(0, 18400, 100)] for b in (4, 5)])
say("  digits of four and five bits", r[:, :11].max() < 1e-9 < r.max(1).min(), "if a dropped line opens its digits up to 5, the digit on the other line does not move while the first stays under 3 * 1024, and moves by up to %.2f and %.2f under 20 * 1024" % tuple(r.max(1)))
def masks(known):
    """A spoil that shows the residue of a mask line, or its fold, which has two names on a few residues."""
    T = x1 + x2 + known; few = T % p < 15; other = ((x1 - x2) % p)[few]; most, mean = spread(fold(T)[few], other, p)
    return spread((T % p)[few], other, p)[0], most, mean * few.mean()
r = np.array([masks(k) for k in range(0, 1024, 32)])
say("a batch reads no wire of a slot", r[:, 0].max() < 1e-9 < r[:, 1].min(), "on two such lines a mask leaves the other uniform; the name of its fold moves the other by up to %.2f to %.2f, by the known number, and by %.4f in the mean over all values" % (r[:, 1].min(), r[:, 1].max(), r[:, 2].mean()))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
