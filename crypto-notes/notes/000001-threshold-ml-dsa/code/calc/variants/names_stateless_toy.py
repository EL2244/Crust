"""The standard's tests on seeds with no state (proofs/exact-stateless.md). Run: python3 names_stateless_toy.py        (ten to fifteen minutes)

Part 1 plays the checks under replays on real seeds among 4 and 7 parties, in one prime field. 'Explained' means that after a change of a hidden factor some values of the
hidden seed, each set once, give all messages again. Part 2 signs on values among 7 under changing roles. Part 3 runs whole sessions on real points among 4. OpenSSL verifies.
Ideal: part 1 has one to three products and one level, shows the value of a check by all directly, and takes a tag as given or not. Its last line and the window in part 2 are
counts on values. Part 3 has no approvals and no tags on requests, cookies name no version, and no party tests the kind of a fact or the ranges of the count.
"""
import random
import sys

from cryptography.hazmat.primitives.asymmetric import mldsa

import _names_stateless as M
import _names_stateless_small as S
from _names_stateless import *
from exact_seeds_gates import number, wires

done = []
def say(name, good): done.append(bool(good)); print("ok  " if good else "FAIL", name, flush=True)

print("1. Checks under replays")
for N, f in ((4, 1), (7, 2)):
    Fq, hon = S.F, range(f + 1, N + 1)
    def both(play, drop=(), shift=("x", 0)):
        a = S.World(N, f, drop); r = play(a); b = S.World(N, f, drop, {shift: 1}, a.sent); play(b); return r, b.good and a.sent.keys() == b.sent.keys()
    def many(w):
        out = []
        for false in (None, 1):
            w.products(3, false); out.append((S.fits(w.by_all()[0], 2 * f - 1), [w.folds(*d)[0] for d in ((0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (0, 1, 0), (0, 2, 5), (0, 0, 7))]))
        return out
    (true, false), same = both(many)
    say(f"{N} parties: both checks pass on true replies and on no other of 14 chains, and all messages are explained", true[0] and all(true[1][0].values()) and not false[0] and not any(any(x.values()) for x in true[1][1:] + false[1]) and same)
    say("   control: masks that ignore the view are not explained", not both(many, ("view in masks",))[1])
    w = S.World(N, f, ("ends hidden",)); w.products(3); got = [w.folds(d) for d in range(4)]; x = S.solve([g[0] for g in got], [g[1] for g in got])
    say("   control: bare ends under four coins give all left factors", all(x[i] == w.val(w.x[i]) * S.H(w.g, i) % Fq for i in range(3)))
    def cancel(drop, how):
        w = S.World(N, f, drop); w.products(3, 1); seen = w.folds()[1]; seen = seen if how == "bare" else seen[1]
        return all(w.folds(dW=-seen)[0][v] for v in hon) if how != "target" else all(w.folds(dv=lambda v: -seen)[0].values())
    say("   a false view does not pass on what a cheater read in a first run; controls: W opened bare, and one blind for all targets", not cancel((), "W") and not cancel((), "target") and cancel(("W hidden",), "bare") and cancel(("a blind for each target",), "target"))
    def guess(drop):
        w = S.World(N, f, drop); w.products(2, bits=True); _, _, l0, l = w.folds(dA=1)
        return [g for g in range(4) if all(w.folds(dA=1, dW=-l0 * (l[0] * (g & 1) + l[1] * (g >> 1)))[0].values())], sum(w.val(y) << i for i, y in enumerate(w.y))
    say("   no guess of two hidden bits passes; control: with no y0 the true guess passes", guess(())[0] == [] and guess(("y0",))[0] == [guess(())[1]])
    lists = [(e, g) for e in (1, 2) for g in (0, 1, 2)]
    def read(drop):
        w = S.World(N, f, drop); got, o = w.dealer(N, lists); X_ = [S.solve([[1, t1, t2] for _, t1, t2, _, _ in got[i:i + 3]], [(r + t2 * g) % Fq for _, _, t2, g, r in got[i:i + 3]])[1] + o for i in (0, 3)]
        return S.solve([[1 - got[i][0], got[i][0]] for i in (0, 3)], X_)[0] == w.val(w.wire("a", own=N))
    (rows, _), same = both(lambda w: w.dealer(N, [(0, 0), (0, 1)] + lists), shift=("a",))
    say("   the row of an honest dealer is zero on its list only, and eight lists are explained; control: with no blind six lists give its input", rows[0][4] == 0 and all(r[4] for r in rows[1:]) and same and not read(()) and read(("row blind",)))
    def three(drop, h, tagged=True):
        w = S.World(N, f, drop); got = [w.account(h, o, tagged=tagged) for o in (1, 2, 3)]
        if None in got: return False
        x = 0 if tagged else h; y = S.solve([[o, 1, g[2]] for o, g in zip((1, 2, 3), got)], [(S.at({j: g[0][j] for j in list(hon)[:f + 1]}, x) + g[2] * o) % Fq for o, g in zip((1, 2, 3), got)])[0] * S.inv(1 - got[0][1]) % Fq
        return y == (w.val(w.wire("y", 0)) if tagged else w.wire("y", 0)[h])
    clear = lambda h: (lambda p_: S.fits(p_, f) and S.at(p_, h) == 0)(S.World(N, f).account(h)[0])
    say("   true accounts clear; three false proofs of a cheater are explained; control: with no vanishing mask they give a factor", all(clear(h) for h in range(1, N + 1)) and both(lambda w: [w.account(1, o) for o in (1, 2, 3)], shift=("y", 0))[1] and not three((), 1) and three(("vanishing mask",), 1))
    say("   no holder answers with no tag; control: forged proofs for an honest party give its point", not three((), N, False) and three(("tag",), N, False))
    two_views = lambda w: [w.account(1, o, c, said=0) for o in (1, 2) for c in (1, 2)]      # a cheater names one message on both views
    def factor(drop):
        w = S.World(N, f, drop); g = two_views(w); y = {j: (g[3][0][j] - g[2][0][j] - g[1][0][j] + g[0][0][j]) * S.inv(1 - g[0][1]) % Fq for j in list(hon)[:f + 1]}
        return S.at(y, 0) == w.val(w.wire("y", 0))
    say("   two views under one proof are explained; control: not if the summary leaves out the view, and two such proofs give a factor", both(two_views, shift=("y", 0))[1] and not both(two_views, ("view in the summary",), ("y", 0))[1] and not factor(()) and factor(("view in the summary",)))
    w = S.World(N, f); d = w.wire("opened") - (w.val(w.wire("opened")) + 1); made = {l: d[N] * l * S.inv(N) % Fq for l in w.all}
    accept = lambda pts: any(S.fits({0: 0, N: d[N]} | {l: pts[l] for l in T}, f) for T in combinations(range(1, N), 2 * f))
    say("   a false opening fails its test on tagged points; control: with no tags the coordinator makes points that fit", not accept({l: made[l] if l in w.C else d[l] for l in w.all}) and accept(made))
def notes(fresh):      # a dealer of a code with 22 residues and 11 sums, asked on three replies to D
    xi = [S.H("xi", i) for i in range(22)]; eq = [([S.H(v, t, i) for i in range(22)], t, S.H("nu", t, v * fresh), v) for v in range(3) for t in range(11)]
    return S.solve([lam + [-int(t == u) for u in range(11)] for lam, t, _, _ in eq], [(sum(a * (x + v) for a, x in zip(lam, xi)) - nu - v * sum(lam)) % S.F for lam, _, nu, v in eq])[:22] == xi
say("three notes of a link on three replies do not give the dealer's residues; control: they do if the masks of the sums ignore the view", not notes(1) and notes(0))

print("2. Roles, on values among seven")
rng = np.random.default_rng(7); k7 = Stored(7, 2, 5); f, sets, Xg = 2, k7.sets, X
mul = lambda c, v: centre(times(c, v, Q))
def pieces(lab, n): return {V: values(P, n, None, k7.seed[V], lab) for V in sets}
def name(v): v = v % Q; return np.where((v + Q < 2**23) & (rng.integers(0, 2, len(v)) == 1), v + Q, v)
def line(part, const, role):
    """Bits of a line. Leaders group the pieces, or fresh numbers go in and the difference is taken by one summand or as a public operand."""
    n = len(const); c = Xg.Circuit(n)
    if role in ("operand", "absorb"):
        V = [rng.integers(0, 2**23, n) for _ in range(f + (role == "operand"))]; D = (sum(part.values()) + const - sum(V)) % Q
        T = Xg.lines(c, Xg.leaders(f), [wires(v, 23) for v in V + [D] * (role == "absorb")], 2**23 - 1, [[(wires(D, 23), Q - 1)]] if role == "operand" else None)[0][0]
    else:
        grp = {d: 0 for d in role}
        for V in sets:
            if V != role: grp[rnd.choice([d for d in role if d not in V])] += part[V]
        T = Xg.lines(c, Xg.leaders(f), [wires(name(v + 0 * const), 23) for v in grp.values()] + [wires((part[role] + const) % Q, 23)], 2**23 - 1)[0][0]
    return c, pad(T, 24)
def top(lab, n, keep, low, role):
    x = pieces(lab, n); c, T = line(x, np.zeros(n, np.int64), role); m = number(c, Xg.fold(c, T, 23, 23), n); at = np.nonzero(m >> 20)[0][:keep]
    v = (sum(x.values()) + 8191 - (m >> low << low))[at] % Q; assert (v == (m[at] & (1 << low) - 1)).all(); return v
def on_values(msg, omega=55):
    mu, gate = message_rep(k7.pk, msg), 0
    for a in range(256):
        role = lambda: rnd.choice(sets + ["operand", "absorb"] * 5)
        Uy = top(("fixed", mu, a), LINES, 1280, 20, role())
        if len(Uy) < 1280: continue
        y = (Uy - G1 + 1).reshape(5, 256); xx = ((Q - 1) // 2 - 16 * k7.mv(y)) % Q
        c, T = line({0: xx.ravel()}, np.zeros(1536, np.int64), rnd.choice(["operand", "absorb"])); w1 = number(c, Xg.rounding(c, T)[0], 1536).reshape(6, 256)
        ct = challenge(mu, w1); ch = sample_in_ball(ct); u = (xx - w1) * pow(16, -1, Q) % Q + mul(ch, k7.s2); z = y + mul(ch, k7.s1)
        if (xx == Q - 1).any() or u.min() < 197 or u.max() > G - 197 or np.abs(z).max() >= G1 - BETA: continue
        V = u + top(("fixed", mu, "gate", (gate, 0)), GATES, 1536, 10, role()).reshape(6, 256); h = hints(u, mul(ch, k7.t0), w1)
        if h.sum() > omega: gate += 1; continue
        return sig_encode(ct, z, h) if omega == 55 else (a, gate), V.tobytes()
def verify(k, sig, msg):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(k.pk).verify(sig, msg); return True
    except Exception: return False
outs = [[(rnd := random.Random(100 * i + r)) and on_values(b"view %d" % i) for r in range(4)] for i in range(6)]
say("six messages, each four times under other leaders, groups, names and lines: one low part and one signature, the standard's, which OpenSSL accepts", all(len(set(o)) == 1 and o[0][0] == stock(k7, b"view %d" % i)[0] and verify(k7, o[0][0], b"view %d" % i) for i, o in enumerate(outs)))
rnd = random.Random(1); m = top("law", 60000, 60000, 10, "operand"); cnt = np.bincount(m, minlength=1024); chi = ((cnt - cnt.mean())**2 / cnt.mean()).sum()
say("the gate is uniform on 1,024 values (chi-square %.0f on 1,023 degrees)" % chi, len(cnt) == 1024 and 870 < chi < 1180)
u = rng.integers(2000, G - 2000, 1536); lo, hi = np.zeros(1536, int), np.full(1536, G)
for _ in range(21): V = u + rng.integers(0, 1024, 1536); lo, hi = np.maximum(lo, V - 1023), np.minimum(hi, V)
say("control: a gate that changes with the 21 lists of leaders narrows the window from 1,024 to %.0f values" % (hi - lo + 1).mean(), (hi - lo + 1).mean() < 120)

print("3. Whole sessions on real points among four")
k = Stored(4, 1, 3); msgs = [b"m%d" % i for i in range(400)]; ends = {m: stock(k, m)[2] for m in msgs}
pick = lambda test, n=0: [m for m in msgs if test(m)][n]
good = lambda sig, m: sig == stock(k, m)[0] and verify(k, sig, m)
roles = [dict(), dict(me=2, leaders=(3,), order=(4, 3, 2, 1), form="folds"), dict(me=4, leaders=(2,), order=(2, 3, 4), silent=lambda j, n: j == 1), dict(me=3, leaders=(4,), order=(1, 4, 3, 2), restart=range(7, 200, 23))]
for m in (pick(lambda m: ends[m] == ["low", "z", "sign"]), pick(lambda m: len(ends[m]) == 5)):
    got = []
    for r, n in zip(roles, (1, 2, 3, 4)): o = Coordinator(k, **r); got.append((o.sign(m, n), o.end.V.tobytes(), o.out))
    say(f"attempts end as {ends[m]}: four runs with 1 to 4 attempts at once, other leaders, senders and checks, a silent party and lost memory give one low part and the standard's signature", all(good(x[0], m) and x[1] == got[0][1] and not x[2] for x in got))
def near(m):
    y = nonce(k, message_rep(k.pk, m), 0); x, u = ((Q - 1) // 2 - 16 * k.mv(y)).ravel() % Q, y.ravel() + G1 - 1
    return y, np.nonzero((x <= 8191) | (x >= Q - 8193))[0], np.nonzero((u < 512) | (u >= 2**20 - 512))[0]
m0 = pick(lambda m: ends[m] == ["sign"] and len(near(m)[1]) > 2 and len(near(m)[2]) > 0); runs = [Coordinator(k, form="folds", restart=r) for r in ((), range(1, 200, 9))]
say("a run whose processes are built again at each ninth step sends the same bytes", all(good(o.sign(m0), m0) for o in runs) and runs[0].bytes == runs[1].bytes)
o = Coordinator(k, silent=lambda j, n: j == 3 and n < 70 or j == 4 and n >= 70); say("a late party joins on tags of passes, and another falls silent", good(o.sign(m0), m0) and not o.out)
o = runs[0]; count = int(np.frombuffer(stock(k, m0)[0][-1:], np.uint8)[0]); o.k = k.at(omega=count); say(f"at a bound equal to its {count} hints Band opens, and the signature stays", good(o.last(m0, 0, 0, [(0, 0)]), m0) and "band" in o.seen)
o = Coordinator(k.at(lines=900)); say("a short first page of the gate takes a second one", good(o.sign(m0), m0) and len(o.log) == 2)
mc = pick(lambda m: (lambda e: e.count("count") == 1 and len(e) == 2)(stock(k, m, 38)[2])); o = Coordinator(k.at(omega=38)); sig = o.sign(mc, 2)
say("at a bound of 38 hints the first pass is counted out, and the next takes gate 1", o.facts["out", 0][0] == "count" and ("gate", (1, 0)) in o.facts and verify(k, sig, mc) and sig == stock(k, mc, skip=1)[0])

def lie(*pref, quiet=False, how=None):
    def move(name, x):
        if name == "honest": return quiet
        if (name if isinstance(name, tuple) else (name,))[:len(pref)] != pref: return x
        if how: return how(x)
        x = x.copy(); x[0] = x[0] ^ 1 if x.dtype != np.int64 else (x[0] + 1) % p
        return x
    return move
bump = lambda x: x ^ U(1) if x.dtype == U else (x + 1) % p
each = lambda d: {a: bump(x) for a, x in d.items()}
base_ = Coordinator(k); head = base_.head(m0, (0,), (0, 0), list=4); script = base_.session(head)[1]; at = {x: [i for i, s_ in enumerate(script) if s_[0] == "check"][i] + 1 for i, x in enumerate("ABCD")} | {"": 0}
plays = [("a carry of an adder", "", lie("add 23", 5), "account"), ("a digit modulo p", "", lie("add 10", 3), "account"), ("a bare point of h", "A", lie("h"), "point"), ("a bare point of D'", "A", lie("D"), "account"),
         ("a gate of the rounding, and no account", "A", lie("round", 9, quiet=True), "not cleared"), ("a gate of the sorting", "A", lie(("sort", "w"), 12), "account"), ("a power modulo p", "A", lie("power", 6, 9), "account"),
         ("a bare point of w1", "B", lie("w1"), "account"), ("Fetch", "B", lie("fetch", "y"), "account"), ("a table", "B", lie(("mask", "w"), 4), "account"), ("Shift", "C", lie("shift", "w"), "account"), ("Mark", "C", lie("mark", "y"), "account"),
         ("the masks of Mark", "D", lie("marks", "w"), "point"), ("a level", "B", lie("level", "K", 1), "account"), ("A", "C", lie("A", "P"), "account"), ("W", "C", lie("W", "K"), "account"), ("W toward the coordinator", "C", lie("Wv", "K"), "account"),
         ("W toward another party", "C", lie("Wv", "K", how=lambda x: x ^ (np.arange(4)[:, None] == 2).astype(U)), None), ("points toward others", "C", lie("toward", how=lambda d: {v: each(x) for v, x in d.items()}), None),
         ("the value of the check by all", "C", lie("by all", how=each), None), ("points of a test", "D", lie("test", how=each), None), ("Low", "D", lie("low"), "point"), ("Release", "D", lie("z"), "point")]
res = []
for text, start, move, why in plays:
    o = Coordinator(k, cheat={2: move}, form="all" if text.endswith("by all") else "folds"); o.facts, o.told = ({x: v for x, v in base_.facts.items() if x[0] == "gate"} if start in ("B", "C", "D") else {}), dict(base_.told)
    res.append(good(o.sign(m0, start=(head, script[:at[start]])), m0) and [x for x in o.log if x[0] in k.all] == ([(2, why)] if why else []))
    if not res[-1]: print("    ", text, o.log)
say(f"{sum(res)} of {len(plays)} false messages of one party: the same signature, the cheater named or outvoted, nobody else named", all(res))
o = Coordinator(k, form="folds", cheat={2: lambda n, x: each(x) if n == "points" else lie("shift", "w")(n, x)}); o.facts, o.told = {x: v for x, v in base_.facts.items() if x[0] == "gate"}, dict(base_.told)
say("false points on the accounts of others frame nobody", good(o.sign(m0, start=(head, script[:at["C"]])), m0) and o.out == {2})
lead = [lie("number", "y"), lie("number", "mask"), lie("number", "x"), lie("list", how=lambda d: d | {"tree": d["tree"] ^ U(1)}), lie("list", how=lambda d: d | {"g0": [bump(x) for x in d["g0"]]}), lie("list", how=lambda d: d | {("e", p): (d["e", p] + 1) % p})]
res = [good((o := Coordinator(k, leaders=(2, 3), cheat={2: x})).sign(m0), m0) and o.out == {2} for x in lead]
say(f"{sum(res)} of {len(lead)} false lists of a leader: it is named or not cleared, and a new list signs", all(res))
o = Coordinator(k, leaders=(2,), cheat={2: lie("number", how=lambda x: np.where(x + (Q if x.max() > p else p) < (2**23 if x.max() > p else 1024), x + (Q if x.max() > p else p), x))})
say("a leader that enters second names changes nothing", good(o.sign(m0), m0) and not o.out and o.end.V.tobytes() == runs[0].end.V.tobytes())
short = [Coordinator(k, form="folds", cheat={2: lie("fetch", "y", how=lambda x: x[:1])}), Coordinator(k, leaders=(2, 3), cheat={2: lie("list", how=lambda d: d | {("e", p): d["e", p][:1]})})]
short[0].facts, short[0].told = {x: v for x, v in base_.facts.items() if x[0] == "gate"}, dict(base_.told)
say("a message and a list of another form name their sender, and the signature stays", good(short[0].sign(m0, start=(head, script[:at["B"]])), m0) and good(short[1].sign(m0), m0) and all([x for x in o.log if x[0] in k.all] == [(2, "form")] for o in short))
gone = [(Coordinator(k, leaders=(2, 3), cheat={2: lead[0]}, silent=lambda j, n: j == 2 and n > 0), "", "not cleared"), (Coordinator(k, cheat={2: lie("fetch", "y")}, silent=lambda j, n: j == 2 and n >= at["C"] - 1), "B", "not cleared"),
        (Coordinator(k, cheat={2: lambda n, x: lie("fetch", "y")(n, lie(("mask", "w"), 4, how=lambda x: x[:1])(n, x))}), "B", "form")]
for o, start, _ in gone[1:]: o.facts, o.told = {x: v for x, v in base_.facts.items() if x[0] == "gate"}, dict(base_.told)
say("a false list or point and then silence, or a message of another form: the cheater is left out, and the signature stays", all(good(o.sign(m0, start=start and (head, script[:at[start]])), m0) and [x for x in o.log if x[0] in k.all] == [(2, why)] for o, start, why in gone))

print("   a lying coordinator, each move beside its control")
mu, (y0, near_w, near_y) = message_rep(k.pk, m0), near(m0); c0 = sample_in_ball(challenge(mu, high_bits(k.mv(y0))))
def branch(start, name, change, until, drop=(), cheat={}, skip=None):
    """Two runs from one point, the second with a false reply, and with an empty round in place of the check 'skip'. Gives both true replies at a later place, or None."""
    out = []
    for bad in (False, True):
        o = Coordinator(k, drop=drop, cheat=cheat, move=lambda r: change(r) if bad and name in r else None); o.facts = dict(base_.facts) if start in "BCD" and start else {}
        part = script[:at[start]] if "view in masks" not in drop else ()
        if bad and skip: part = o.session(head, lambda s: s.step == ("check", skip), part)[1] + [("round", ({},))]
        o.session(head, lambda s: until[-1] in o.seen, part); out.append([o.seen.get(x) for x in until])
    return None if out[1][-1] is None else out
def shift_(drop, **more): r = branch("B", ("fetch", "w"), lambda r: r.update({("fetch", "w"): (r["fetch", "w"] + np.tile(np.arange(24), 26)) % p}), [("shift", "w")], drop, **more); return r and ((r[1][0] - r[0][0]) % p)[:len(near_w)].tolist() == (near_w >> 6).tolist()
say(f"   Shift does not follow a false Fetch; control: with no check C two replies give the rows of all {len(near_w)} near places", shift_(()) is None and len(near_w) and shift_(("check C",)))
say("   nor if the transcript holds a round in place of check C; control: it does if a party follows the kind of each entry", shift_((), skip="check C") is None and shift_(("kind of each step",), skip="check C"))
empty = {2: lie("by all", how=lambda d: d | {"P": d["P"][:0]})}
say("   nor if a cheater tags an empty value in the check by all; control: it does if points of another form count", shift_((), cheat=empty) is None and shift_(("form of points",), cheat=empty))
def theta(drop):
    r = branch("A", ("flag", 4, 1), lambda r: r["flag", 4, 1].__setitem__(0, r["flag", 4, 1][0] ^ 1), [("theta", "y", 0), ("theta", "y", 1)], drop)
    return r and word((r[0][0] ^ r[1][0]).reshape(6, -1))[0] + 64 * word((r[0][1] ^ r[1][1]).reshape(5, -1))[0] == near_y[0]
say("   theta does not follow a false flag; control: with no check B two replies give a near place of the nonce", theta(()) is None and len(near_y) and theta(("check B",)))
def nonces(a, b):      # the difference of the nonces under two replies D' on the same fresh lines
    d = ntt(((b - a) * pow(16, -1, Q) % Q).reshape(6, 256)); S.F, old, inv = Q, S.F, S.inv; S.inv = lambda a: pow(a, -1, Q)
    y = intt(np.array([S.solve(k.A[:5, :, i].tolist(), d[:5, i].tolist()) for i in range(256)]).T).ravel(); S.F, S.inv = old, inv
    return y
def dprime(drop):
    r = branch("A", "h", lambda r: r["h"].reshape(3, -1).__setitem__((slice(None), np.nonzero(r["h"].reshape(3, -1).any(0))[0][0]), 0), ["D"], drop)
    if not r: return None
    return (nonces(r[0][0], r[1][0])[:-1] == (y0.ravel()[:-1] - y0.ravel()[1:]) % Q).all()
say("   D' does not follow a false h; control: with no test two replies give all differences of neighbours in the nonce", dprime(()) is None and dprime(("test of h",)))
def masks(drop):
    r = branch("B", "w1", lambda r: r["w1"].__setitem__(0, r["w1"][0] ^ 1), [("fetch", "w")], drop); w = high_bits(k.mv(y0)); w[0, 0] ^= 1
    return ((r[0][0] - r[1][0]) % p).reshape(26, 24)[0].tolist() == (times(c0 - sample_in_ball(challenge(mu, w)), k.s2, p).reshape(24, 64)[:, near_w[0] % 64]).tolist()
say("   Fetch on two challenges shows nothing; control: masks that ignore the view give 24 coefficients of (c - c')s2", not masks(()) and masks(("view in masks",)))
o = Coordinator(k, move=lambda x: x.update({("y", 0): x["y", 0] ^ (np.arange(len(x["y", 0])) == 0)}) if ("y", 0) in x else None); end = o.session(head)[0]
say("   a changed list of an honest leader: nobody passes by all or by folds", end == ("stop", "check A") and not any(o.ok.values()))
m2 = pick(lambda m: ends[m] == ["sign"] and stock(k, m, skip=1)[1] == 1); one = Coordinator(k); one.session(one.head(m2, (0, 1), (0, 0))); s0 = one.last(m2, 0, 0, [(0, 0)]); V0 = one.end.V
def names(drop):      # sessions on attempts 0 and 1 whose requests list the same values under other names
    mu2, rest, D = message_rep(k.pk, m2), dict(msg=m2, gate=None, number=1, list=4, facts={}), []
    for h in (rest | dict(aa=(1,), atts=(0,)), rest | dict(atts=(1,), b=(0,))): o = Coordinator(k, drop=drop); o.session(h, lambda s: "D" in o.seen); D.append(o.seen.get("D"))
    return None if D[0] is None else bool((nonces(*D) == (nonce(k, mu2, 0) - nonce(k, mu2, 1)).ravel() % Q).all())
say("   requests with further fields are refused, and their digests differ if they are not; control: with no names in the digest two replies D' give the difference of two nonces", names(()) is None and names(("form of requests",)) is False and names(("form of requests", "names in the request")))
def bytes_(sizes):      # two requests in their form, hashed as bytes: attempts 5 and 0 of one message, and attempt 0 of this message with the byte 5 behind it
    def read(h): return b"".join([len(h["msg"]).to_bytes(8, "little") * sizes, h["msg"], bytes([len(h["atts"])]) * sizes, bytes(h["atts"]), bytes([0, 0, 0, h["list"]]), h["number"].to_bytes(8, "little")])
    class Bytes(Proc):
        def __init__(s, keys, j, head, *a): super().__init__(keys, j, head, *a); s.V = s.V0 = H("view", keys.kd, flat(keys.version), read(head))
    M.Proc, D, asks = Bytes, [], ((m2, (5, 0)), (m2 + b"\5", (0,)))
    for m, atts in asks: o = Coordinator(k); o.session(dict(msg=m, atts=atts, gate=None, number=1, list=4, facts={}), lambda s: "D" in o.seen); D.append(o.seen["D"][:1536])
    M.Proc = Proc
    return bool((nonces(*D) == (nonce(k, message_rep(k.pk, asks[0][0]), 5) - nonce(k, message_rep(k.pk, asks[1][0]), 0)).ravel() % Q).all())
say("   requests on two messages have digests of their own; control: with no length before the message and no count before the attempts two replies D' give the difference of two nonces", not bytes_(1) and bytes_(0))
def counts(drop, move=None, a=0, n=0, on=False, **more):
    o = Coordinator(k, drop=drop, move=move); o.facts, o.told = dict(one.facts), dict(one.told); end = o.last(m2, a, n, [(0, 0)], **more); o.move = None
    return (end == "count" and (s := o.sign(m2)) != s0 and verify(k, s, m2)) if on else end
odd = [dict(atts=(-1,)), dict(atts=(False,)), dict(atts=(0, 0)), dict(atts=(256,)), dict(gate=(False, 0)), dict(gate=b"None"), dict(list=5), dict(lines=900)]
say(f"   a bound on hints in the request and {len(odd) + 2} other forms are refused; control: a bound of 0 counts out the attempt that signs, and the next one gives a second valid signature", counts((), omega=0) == counts((), a=False) == counts((), n=False) == "request" and all(Proc(k, 2, head | x).step == ("stop", "request") for x in odd) and counts(("form of requests",), on=True, omega=0))
wide = lambda r: r.update(low=r["low"] + Q) if "low" in r else None
say("   a reply to Low that is not reduced is refused; control: it passes its test and counts out the attempt that signs, and the next one gives a second valid signature", counts((), wide) == "form" and counts(("form of replies",), wide, on=True))
def forged(drop, h=2):      # three forged proofs for an honest h, on its message to Shift, with no tag
    part = script[:at["D"] - 1]; P2, P3 = (Coordinator(k, drop=drop).build(j, head, part) for j in (h, 3)); rec = next(r for r in P2.sent if r.name[1] == ("shift", "w")); W = W_
    msgs = {rec.name: next(x[1][h][rec.name[1]] for kind, x in part if kind == "round" and rec.name[1] in x[0])}; true = P2.account(h, msgs); rows, seen, fold = [], [], M.alone
    assert P2.answer(h, msgs, true) and P3.answer(h, msgs, true)
    M.alone = lambda *a: seen.append(fold(*a)) or seen[-1]      # the coin, which is public, and the point that the move seeks
    for i in (1, 2, 3):
        x = values(W, 1, None, H("forged", i)); proof = ({W.name: true[0][W.name][:-1] + [x]}, dict.fromkeys(k.all, b"")); other, got = P3.answer(h, msgs, proof), P2.answer(h, msgs, proof)
        if got: th = values(W, 1, None, seen[-1][2]); rows.append((x, th, W.add(got[W], W.mul(th, x)), seen[-1][0]))
    M.alone = fold
    if other or len(rows) < 3: return bool(other or rows) or None
    (x1, t1, d1, o1), (x2, t2, d2, o2), (x3, t3, d3, _) = rows; cross = lambda a, b, c: W.sub(W.mul(W.sub(a, b), W.sub(t1, t3)), W.mul(W.sub(a, c), W.sub(t1, t2)))
    return bool(cross(x1, x2, x3).any() and W.sub(o1, o2).any() and (W.mul(cross(d1, d2, d3), W.sub(x1, x2)) == W.mul(cross(x1, x2, x3), W.sub(o1, o2))).all())
say("   a party answers no forged proof on itself; control: with no test of its own tag three give its point of the folded factors of Shift", forged(()) is None and forged(("own tag",)))
def second(drop): one.drop = drop; return one.last(m2, 1, 0, [(0, 0)])
say("   a later attempt that passed does not open; control: with no order it gives a second valid signature", good(s0, m2) and second(()) == "order" and (s1 := second(("order",))) != s0 and verify(k, s1, m2))
def void(drop):      # a version with few spare lines, and new free numbers until a session is void
    o = Coordinator(k.at(spare=0), drop=drop)
    while o.session(o.head(m2, (0,), None), lambda s: "D" in o.seen)[0] != ("stop", "void"): o.seen = {}
    return o.number, o.sign(m2)
(tries, same_), (_, other_) = void(()), void(("void",))
say(f"   a void session, here number {tries} on few spare lines, gives no fact, and the signature stays; control: as a refusal it gives a second valid signature", same_ == s0 and other_ != s0 and verify(k, other_, m2))
o = Coordinator(k.at(omega=38)); o.session(o.head(mc, (0, 1), (0, 0))); first = o.last(mc, 0, 0, [(0, 0)]); V = o.seen["low"]; again = o.last(mc, 1, 0, [(0, 0)]); o.drop = ("gate number",); sig = o.last(mc, 1, 0, [(0, 0)])
def low(a): y = nonce(k, message_rep(k.pk, mc), a); w = k.mv(y); return ((((Q - 1) // 2 - 16 * w - high_bits(w)) * pow(16, -1, Q) + times(sample_in_ball(challenge(message_rep(k.pk, mc), high_bits(w))), k.s2, Q)) % Q).ravel()
shown = (((Q - 1) // 2 - o.end.w1) * pow(16, -1, Q) - k.mv(centre(o.seen["z"].reshape(5, 256))) + times(o.end.c, (k.t1 << 13) + k.t0, Q)).ravel() % Q      # the low part of the released attempt, from z and t
say("   a gate serves one attempt; control: read twice, the release gives the low part of the attempt that was counted out", first == "count" and again == "gate" and ((V - o.end.V + shown) % Q == low(0)).all())
def retyped(o): o.facts["out", 0] = (b"'count'", o.facts["out", 0][1]); return o.last(mc, 1, 0, [(0, 0)])
a_, b_ = Coordinator(o.k), Coordinator(o.k, drop=("kinds in cookies",)); a_.facts, a_.told = dict(o.facts), o.told; b_.session(b_.head(mc, (0, 1), (0, 0))); b_.last(mc, 0, 0, [(0, 0)])
say("   nor if a count is handed back as bytes; control: it does if a cookie leaves out the kinds of its parts", retyped(a_) == "order" and retyped(b_) == sig)
o.seen, o.drop, o.k = {}, (), k.at(omega=20); o.last(mc, 0, 0, [(0, 0)]); shut = "band" not in o.seen; o.drop = ("band rule",); o.last(mc, 0, 0, [(0, 0)])
say("   Band stays shut if the sure places decide; control: a band at any count and on all places gives the low part of an attempt that is counted out", shut and ((V - o.seen["band"]) % Q == low(0)).all())
def band(bound, drop): o.seen, o.drop, o.k = {}, drop, k.at(omega=bound); return o.last(mc, 0, 0, [(0, 0)]) == "count", o.seen.get("band")
bound = next(b for b in range(54, 37, -1) if band(b, ())[0]); (out_, few), (out_all, every) = band(bound, ()), band(bound, ("band rule",))
say(f"   at a bound of {bound} hints the count is undecided, Band opens on {len(few)} places in doubt and the attempt is counted out; control: on all places it gives the whole low part", out_ and out_all and len(few) < 30 and ((V - every) % Q == low(0)).all())
o = Coordinator(k); o.session(o.head(m0, (0,), (0, 1))); r = o.last(m0, 0, 0, [(0, 1)]); o.drop = ("pages",); o.last(m0, 0, 0, [(0, 1)])
say("   Low needs the pages of the gate in order; control: another page opens the low part under a second mask", r == "pages" and (o.end.V != runs[0].end.V).mean() > 0.99)
o = Coordinator(k); o.facts = {("out", 0): ("refused", base_.facts["gate", (0, 0)][1])}; r = o.session(o.head(m2, (16,), None))[0]; one.drop = (); one.facts["out", 0] = o.facts["out", 0]
say("   cookies of another fact do not serve, and a session 16 attempts ahead is refused", r == ("stop", "window") and one.last(m2, 1, 0, [(0, 0)]) == "order")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
