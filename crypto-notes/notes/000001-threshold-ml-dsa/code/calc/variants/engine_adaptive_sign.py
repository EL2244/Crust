"""The reductions of Theorems 2 and 3 of proofs/seed-engine-adaptive.md run Yedoma at full size, for a signer whose key they lack.

Run: python3 engine_adaptive_sign.py        (about three minutes)
All parties run their code on a dummy key. A stock signer with one pass for each call holds the key, and each sum at Top, Mark, Low and Release shows a simulated attempt.
In the game with B the first member of B among the senders shifts its message, one member mends the sums of Verdict, and nothing is set.
In the game with late pads the last honest sender carries the shift, and at a fall the shift moves under a pad with an honest party, whose value is set at this moment.
A checker holds the keys of one fallen party and runs its code again on its history. Parties outside B run unchanged code, so for them it tests only that nothing else was changed.
Real: seeds, pads and blinds from SHAKE256, folds, Verdict and OpenSSL's verifier. Ideal: key and batches are dealt as points (_exact_group.py), so rho and t are not shifted.
All parties hold one view, and fallen parties follow their code. The distribution of views is tested in engine_adaptive_exact.py, and not here.
"""
import sys
from collections import Counter

from _exact_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
MARKED = ("top", "mark", "low", "band", "z")


class Stock:
    """The signer of the stock game, with one pass for each call. It gives rho and all of t."""
    def __init__(k, rng):
        k.rng, k.calls, rho = rng, [], rng.bytes(32)
        k._s1, k._s2, A = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), expand_a(rho)
        k.mv = lambda v: intt(mat(A, ntt(v % Q)))
        k.t = (k.mv(k._s1) + k._s2) % Q; k.t1, t0 = power2round(k.t); k.pub = Box(A=A, t0=t0, pk=pk_encode(rho, k.t1))

    def sign(k, msg):
        k.calls.append(msg); y = k.rng.integers(-G1 + 1, G1 + 1, (5, 256)); w = k.mv(y)
        c = sample_in_ball(challenge(message_rep(k.pub.pk, msg), high_bits(w)))
        z, r = y + centre(times(c, k._s1, Q)), (w - times(c, k._s2, Q)) % Q
        h = high_bits(r + times(c, k.pub.t0, Q)) != high_bits(r)
        return (c, z) if abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(z).max() < G1 - BETA and h.sum() <= 55 else None


class Attempt:
    """The simulated attempt. It reads the public key and one answer of the signer."""
    def __init__(v, stock, msg, rng):
        v.rng, v.lied, v.z, got = rng, False, None, stock.sign(msg)
        if got:
            c, v.z = got; r = (stock.mv(v.z) - times(c, stock.t, Q)).ravel() % Q
            v.w1 = high_bits(r); v.u = G2 - centre(r - G * v.w1); v.leak = {x: None for x in "wKF"}
            return
        while True:
            x = rng.integers(0, Q, 1536); v.w1, v.u = np.where(x == Q - 1, 15, x % 16), np.where(x == Q - 1, -1, x // 16)
            v.leak = {"w": v.slots("w", v.u), "K": v.slots("K"), "F": v.slots("F")}
            c = sample_in_ball(challenge(message_rep(stock.pub.pk, msg), v.w1))
            if any(v.marks(t).any() for t in "wKF") or hints(v.u, centre(times(c, stock.pub.t0, Q).ravel()), v.w1).sum() > 55: return

    def slots(v, part, kappa=None):
        """Places, live bits, distances and fixed marks of the slots, for a draw with no shift."""
        n, J, b0, _ = SLOTS[part]
        if part == "w": a = np.where(kappa < G // 2, kappa, kappa - G); near, zone = (a >= -512) & (a <= 511), (a >= -509) & (kappa >= 0)
        else:
            y = v.rng.integers(-G1 + 1, G1 + 1, n); a = np.where(y <= 0, y + G1, y - G1); near, zone = (a >= -511) & (a <= 512), a >= -508
        at = np.nonzero(near)[0]; out = Box(h=np.zeros(J, int), live=np.zeros(J, bool), X=np.zeros(J, int), lam=np.zeros(J, np.uint8))
        if len(at) > J: out.lam[0] = 1; return out
        k = len(at); out.h[:k], out.live[:k], out.X[:k] = at >> b0, zone[at], a[at]
        if part == "w": out.lam[:k] = kappa[at] < 0
        return out

    def lie(v, shown):
        """At the first false reply: new leaks for parts whose marks have not opened."""
        if v.lied: return
        v.lied = True
        for t in sorted(set("wKF") - shown):
            v.leak[t] = v.slots(t, v.rng.integers(0, G, 1536) if t == "w" else None)

    def marks(v, t, fetch=None, shift=0):
        S = v.leak[t]
        if S is None: return np.zeros(SLOTS[t][1], np.uint8)
        err = shift + (0 if fetch is None else fetch.reshape(len(S.h), -1)[np.arange(len(S.h)), S.h])
        return S.lam ^ (S.live & ((S.X + err + 196) % p < 393)).astype(np.uint8)


class Sender(Runner):
    """Top from all of O, or from S in the form as printed. With 'all', all of O also send Low, Band and Release. keys.late holds what is added to F at pads that were set."""
    def panel(s, name, size):
        return s.prep if name == ("top",) and not s.req["fix"].get("printed") or s.req["fix"].get("all") and name[0] in MARKED else super().panel(name, size)

    def pads(s, ring, n, mod, group, *label):
        out = super().pads(ring, n, mod, group, *label)
        for l in group:
            d = s.keys.late.get((min(l, s.j), max(l, s.j), ring.name) + label)
            if d is not None: out = plus(ring, out, d, mod, 1 if s.j < l else -1)
        return out


class Shadow(Sender):
    """The run on values. It notes which rows a check covers."""
    def check(s):
        s.log["rows"] = [(r[0].fam, r[1]) for r in s.rows]
        return (yield from super().check())


def on_values(g, names):
    """The values behind the points of the named items."""
    def walk(key, x):
        if isinstance(x[1], Box): return Box(**{k: walk(k, {j: getattr(b, k) for j, b in x.items()}) for k in vars(x[1])})
        if not isinstance(x[1], np.ndarray): return x[1]
        ring = B if key in ("lam", "A", "B", "w1") else N_ if key in ("a", "b", "zeta", "p1", "p2") else P
        return value(ring, {j: e.ravel() for j, e in x.items()}, g.all[:g.f + 1]).reshape(x[1].shape)
    return {n: walk(n, {j: g.keys.mem[j][n] for j in g.all}) for n in names} | {"approved": set()}


def approve(g, req):
    """The round of approval. Gives the parties whose test holds."""
    g0 = H("run", sorted(req.items(), key=str)); mac = lambda a, b: np.frombuffer(H(g.keys.pairs[min(a, b), max(a, b)], "approve", g0, a, b, size=32), np.uint8)
    total = lambda b, who: np.bitwise_xor.reduce([mac(a, b) for a in who if a != b] + [np.zeros(32, np.uint8)])
    sent = [a for a in req["S"] if req["M"] in g.keys.mem[a]["approved"]]
    return [b for b in req["prep"] if (total(b, sent) == total(b, req["S"])).all()]


def game(g, stock, att, gate, msg, S, liars, fix, move=None, mend=True, refuse=(), approval=True, hold=None, falls={}, setting=True):
    """One run of the game with B = liars, or with late pads if liars is empty. hold: a kind of place and a sender that falls in place of sending it.
    falls: parties that fall after a kind of place, after the test of a check or at the end. Gives outcomes, and for each party its history and its messages."""
    for j in set(S) - set(refuse): g.keys.mem[j]["approved"].add(msg)
    req = dict(kid=g.keys.kid, prep=g.all, outs=(), S=S, M=msg, attempt=att, gate=gate, fix=fix)
    past, prog = {j: Box(mem=g.snapshot(j), req=req, replies=[], sent=[], carried=False) for j in g.all}, signer(g.pub)
    names = ("key", att, g.keys.mem[1][att].K, gate)
    party = {j: Sender(g.keys, j, req) for j in g.all}
    true = Shadow(g.keys, 0, req); true.mem = on_values(g, names)
    m, ready = true.mem[gate].m, approve(g, req) if approval else g.all
    live, shade, out, reply, wait = {j: party[j].go(prog) for j in ready}, true.go(prog), dict.fromkeys(set(g.all) - set(ready), "approval"), dict.fromkeys(party), None
    V, tau, err, shown, fallen, carry, tests = None, {}, {}, set(), set(), {}, 0
    b = liars[0] if liars else min(set(g.all) - set(refuse) - set(hold or ()))      # the party whose view the run on values follows
    def step(j):
        past[j].replies.append(copy.deepcopy(reply[j]))
        try: sent[j] = live[j].send(reply[j])
        except (Stop, StopIteration) as end: out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
    def under(j, n, ring, label, d):      # from now on the code of j adds d to this message, and that of n takes it off
        key = (min(j, n), max(j, n), ring.name) + label; assert not {j, n} & fallen
        if setting: g.keys.late[key] = plus(ring, g.keys.late.get(key, 0 * d), d, None, 1 if j < n else -1)
    def fall(*who):
        for j in who:
            if j in fallen: continue
            for (ring, label), c in carry.items():
                if c.h != j: continue
                past[j].carried, n = True, max(set(c.who) - fallen - {j}, default=None)
                if n: under(j, n, ring, label, c.d); c.h = n
            fallen.add(j)
    while live:
        sent = {}
        for j in [b] * (b in live) + sorted(set(live) - {b}):
            late = hold and hold[1] not in fallen and isinstance(sent.get(b), list) and any(x.name[0] == hold[0] and hold[1] in x.senders for x in sent[b])
            if not (late and j == hold[1]): step(j)
        fall(*falls.get(tests, ()))
        if b not in sent: break
        if wait is None: wait = shade.send(reply[b])
        if isinstance(sent[b], list):
            if not liars and any(set(x.senders) - set(sent) - fallen - {late and hold[1]} for x in wait): out |= dict.fromkeys(live, "open"); break      # a place does not close
            for x in wait:
                tau[x.name] = x.msg
                if x.name[0] not in MARKED: continue
                if x.name[0] == "top": V = Attempt(stock, msg, g.rng); want = bits(V.w1, 4).ravel()
                elif x.name[0] == "mark": t = x.name[1]; want = V.marks(t, err.get(("fetch", t)), err["shift", t])
                elif x.name[0] == "band": want = x.msg
                else:
                    whole = (V.u + m if x.name[0] == "low" else V.z.ravel()) % Q; k = len(g.all); i = x.name[1]
                    want = whole[len(whole) * i // k:len(whole) * (i + 1) // k]
                who = next((j for j in liars if j in x.senders), None) if liars else max(set(x.senders) & set(sent) - fallen)
                if who is None: continue
                d = plus(x.ring, want.astype(x.msg.dtype), x.msg, None, -1); tau[x.name] = want; label = ("pad", party[b].r, party[b].g, x.name)
                if late and hold[1] in x.senders: under(hold[1], who, x.ring, label, d)      # the place closes by the fall
                else: y = next(y for y in sent[who] if y.name == x.name); y.msg = plus(x.ring, y.msg, d)
                if not liars: carry[x.ring, label] = Box(h=who, d=d, who=x.senders)
            if late: fall(hold[1]); [t["approved"].add(msg) for t in (g.keys.mem[hold[1]], past[hold[1]].mem)]; step(hold[1])
            shown |= {x.name[1] for x in wait if x.name[0] == "mark"}
            told = {x.name: add_up(x, [y.msg for t in sent.values() for y in t if y.name == x.name and y.msg is not None]) for x in wait}
            if move: move(told)
            for x in wait:
                err[x.name] = e = plus(x.ring, told[x.name], tau[x.name].astype(told[x.name].dtype), None, -1)
                if e.any(): V.lie(shown)
            for j in sent: past[j].sent.append({y.name: y.msg for y in sent[j] if y.msg is not None})
            fall(*[j for x in wait for j in falls.get(x.name[0], ())])
            reply, wait = {v: told for v in sent}, None
        else:
            keep, true.rid, tests = true.rid, party[b].rid, tests + 1
            for W, wires in true.log["tested"].items():      # the sum becomes a blind if a reply was false against the shown values, and else zero
                false = any(err[k].any() for fam, k in true.log["rows"] if fam == W.fam) or any(e.any() for k, e in err.items() if k[0] in ("level", "open") and k[1] == W.name)
                for v in g.all if mend else ():
                    d = true.draw(W, "blind", (v, 0), 1) if false else W.zero(1)
                    for i, x in enumerate(wires): d = W.sub(d, W.mul(true.draw(W, "blind", (v, i), 1), x))
                    h = b if liars else max(set(sent) - fallen) if v in fallen else v      # with late pads an honest target adds the shift in its own test
                    box = party[h].log["own"] if v == h else sent[h][v]; box[W] = W.add(box[W], d)
                    if not liars: carry[W, ("verdict", party[b].log["g"], v)] = Box(h=h, d=d, who=g.all)
            true.rid = keep
            reply = {v: {W: W.total(np.concatenate([t[v][W] for t in sent.values() if v in t])) for W in party[v].log["own"]} for v in sent}
            for j in sent: past[j].sent.append({(v, W.name): x for v, t in sent[j].items() for W, x in t.items()})
    fall(*falls.get("end", ()))
    for x in list(live.values()) + [shade]: x.close()
    for j in fallen: past[j].fell = True
    return out, past


def fits_history(g, j, past, out):
    """The checker holds the keys of j and no other, and runs its code on its memory and its replies. It notes in past.sums whether each sum of Verdict toward j is zero."""
    keys = Box(N=g.N, f=g.f, sets=g.keys.sets, seeds={j: g.keys.seeds[j]}, pairs={k: x for k, x in g.keys.pairs.items() if j in k}, mem={j: copy.deepcopy(past.mem)}, late={k: x for k, x in g.keys.late.items() if j in k[:2]})
    me, past.sums = Sender(keys, j, past.req), []; run = me.go(signer(g.pub))
    for i, reply in enumerate(past.replies):
        if isinstance(reply, dict) and reply and isinstance(next(iter(reply)), Ring):
            reply = {next(W for W in SE.CHECK if W.name == R.name): x for R, x in reply.items()}; past.sums.append(not any(W.add(x, me.log["own"][W]).any() for W, x in reply.items()))
        try: now = run.send(reply)
        except (Stop, StopIteration) as end: return i == len(past.sent) and (str(end) == out if isinstance(end, Stop) else not isinstance(out, str) and (end.value.z == out.z).all())
        now = {y.name: y.msg for y in now if y.msg is not None} if isinstance(now, list) else {(v, W.name): x for v, t in now.items() for W, x in t.items()}
        if i == len(past.sent) or now.keys() != past.sent[i].keys() or any((now[k] != past.sent[i][k]).any() for k in now): return False
    return False


def group(N, f, seed):
    g = Group(N, f, seed); stock = Stock(np.random.default_rng(seed + 1)); g.pub, g.mv, g.t1, g.keys.late = stock.pub, stock.mv, stock.t1, {}
    return g, stock
def accepted(g, o, msg):
    h = high_bits(g.mv(o.z) - times(o.c, g.t1 << 13, Q)) != o.w1
    return h.sum() <= 55 and abs(o.z).max() < G1 and g.verify(sig_encode(o.ct, o.z, h), msg)
def end(out): e = {o if isinstance(o, str) else "sign" for o in out.values()}; return e.pop() if len(e) == 1 else "split"


print("The game with B")
for N, f, liars, fix, sizes, text in ((3, 1, (2,), {"all": 1}, (16, 14), "all send"), (5, 2, (1, 3), {}, (14,), "panels of three that go round"), (4, 1, (1, 3), {"no fold": 1}, (16,), "panels of two that go round, no folds")):
    g, stock = group(N, f, 7 * N); tally, good, fit, tried, caught, free, gates, carried = Counter(), 0, 0, 0, Counter(), [], [], 0
    for size in sizes:
        atts, more = g.batch(size, size // 2, tuple(free)); gates += more; carried += len(free)
        for i, a in enumerate(atts):
            msg = b"message %d" % (sum(tally.values()) // 4); gate = next(x for x in gates if g.keys.mem[1][x].state == "free")
            out, past = game(g, stock, a, gate, msg, tuple(sorted(g.all[(i + k) % N] for k in range(f + 1))), liars, fix)
            e = end(out); tally[e] += 1; good += e == "sign" and accepted(g, out[1], msg)
            for j in g.all:
                ok = fits_history(g, j, past[j], out[j])
                if j in liars: caught[j, e == "sign"] += not ok
                else: fit += ok; tried += 1
        free = [g.true[a].K for a in atts if g.keys.mem[1][g.true[a].K].state == "free"]
    n, wrong = sum(tally.values()), ((g.mv(g.s1) + g.s2 - stock.t) % Q != 0).mean()
    say(f"{f + 1} of {N}, {text}, B = {liars}", good == tally["sign"] > 0 and len(stock.calls) == n and wrong > 0.99, f"{n} attempts, {carried} on a carried part: {dict(sorted(tally.items()))}; OpenSSL accepts {good}; one call for each attempt; the shared key does not fit t")
    say("  parties outside B fall", fit == tried, f"{fit} of {tried} histories give the messages that were sent")
    say("  control: a member of B falls", caught[liars[0], 0] + caught[liars[0], 1] == n and all(caught[j, 1] == tally["sign"] for j in liars), "the first member fails in each attempt, and each member in each release")
    if N == 3: g3, s3 = g, stock

g, stock = g3, s3
def some(count, **more):
    atts, gates = g.batch(count, count); res = []
    for a, gate in zip(atts, gates):
        out, past = game(g, stock, a, gate, b"more", (1, 3), **({"liars": (2,), "fix": {"all": 1}} | more)); e = end(out)
        res.append((e, e == "sign" and accepted(g, out[1], b"more"), all(fits_history(g, j, past[j], out[j]) for j in (1, 3))))
    return res
def clear_marks(told):
    for k in told:
        if k[0] == "mark": told[k][:] = 0
def shift_500(told):
    if ("shift", "w") in told: told["shift", "w"] = (told["shift", "w"] + 500) % p
def level(told):
    clear_marks(told)
    if ("level", "P", 1) in told: told["level", "P", 1][0, 0] = (told["level", "P", 1][0, 0] + 1) % p
for name, move in (("marks put to zero", clear_marks), ("a shift of 500", shift_500), ("marks put to zero and a false value of a level", level)):
    r = some(8, move=move); c = Counter(x[0] for x in r)
    say("a lie, " + name, all(x[2] for x in r) and all(x[1] for x in r if x[0] == "sign") and (c["check 1"] > 0 if move is clear_marks else not c["sign"]), f"{dict(sorted(c.items()))}; all histories outside B fit")
r = some(12, mend=False); c = Counter(x[0] for x in r)
say("control: no shift at Verdict", c["check 1"] > 0 and not c["sign"], f"{dict(sorted(c.items()))}")
r = some(12, fix={}); c = Counter(x[0] for x in r)
say("control: panels of two, and B has one member", not any(x[1] for x in r) and c["range"] + c["count"] + c["sign"] > 0, f"{dict(sorted(c.items()))}; no valid signature")
atts, gates = g.batch(2, 2); called = []
for a, gate, ask in zip(atts, gates, (True, False)):
    game(g, stock, a, gate, b"new", (1, 3), (2,), {"all": 1}, refuse=(3,), approval=ask); called.append(stock.calls.count(b"new"))
say("the round of approval", called == [0, 1], "a member of S does not approve: the signer is not called, and with no round of approval it is called on this message")

print("The game with late pads, in the form as printed: five holders, of whom two fall; Top from S = (1, 2, 3) and panels of three")
g, stock = group(5, 2, 40); stack = []
def until(count, stop=lambda e: e == "sign", **more):
    """Runs until 'count' of them end as asked, twelve times as many at most. Gives ends, valid signatures and the histories of the fallen."""
    ends, valid, seen = Counter(), 0, []
    for i in range(12 * count):
        if not stack: stack.extend(zip(*g.batch(24, 24)))
        out, past = game(g, stock, *stack.pop(), b"late", (1, 2, 3), (), {"printed": 1}, approval=False, **more); e = end(out); ends[e] += 1
        valid += e == "sign" and accepted(g, out[1], b"late"); seen += [(fits_history(g, j, x, out[j]), x) for j, x in past.items() if hasattr(x, "fell")]
        if sum(n for k, n in ends.items() if stop(k)) == count: break
    return dict(sorted(ends.items())), valid, seen
for text, more in (("a sender of Top holds back and falls, and the sender that takes its shift falls at the end", dict(hold=("top", 1), falls={"end": (3,)})),
                   ("a sender of Release holds back and falls, and another party falls after Low", dict(hold=("z", 5), falls={"low": (4,)})),
                   ("the last sender of Top falls after it, and then the sender that takes its shift", dict(falls={"top": (3, 2)})),
                   ("the last sender of Top falls after it, and the last sender of Verdict toward it falls at the end", dict(falls={"top": (3,), "end": (5,)})),
                   ("two targets fall after their tests of checks 1 and 2", dict(falls={1: (5,), 2: (2,)}))):
    calls = len(stock.calls); ends, valid, seen = until(2, **more); moved, calls = sum(x.carried for _, x in seen), len(stock.calls) - calls
    e2, v2, s2 = until(1, lambda e: e in ("sign", "check 1", "check 2"), setting=False, **more)
    say(text, valid == ends.get("sign") == 2 and calls == sum(ends.values()) and all(ok for ok, _ in seen) and moved and all(all(x.sums) for _, x in seen), f"{ends}; OpenSSL accepts {valid}; one call for each attempt; {sum(ok for ok, _ in seen)} of {len(seen)} histories fit, {moved} of them of parties that carried a shift; each sum of Verdict toward them is zero")
    say("  control: no pad is set", not all(ok for ok, _ in s2) or not v2, f"{e2}; OpenSSL accepts {v2}; {sum(ok for ok, _ in s2)} of {len(s2)} histories fit")
ends, valid, seen = until(3, lambda e: e == "check 1", move=clear_marks, falls={1: (5, 2)}); failed = [x.sums for _, x in seen if x.sums == [False]]
say("marks put to zero, and two targets fall after their tests", all(ok for ok, _ in seen) and len(failed) == 2 * ends["check 1"] == 6 and valid == ends.get("sign", 0), f"{ends}; {sum(ok for ok, _ in seen)} of {len(seen)} histories fit; the sum of Verdict is not zero in the {len(failed)} that end at check 1")
called = []
for m, more in ((b"refused", {}), (b"refused, then fallen", dict(hold=("top", 3)))):
    game(g, stock, *[x[0] for x in g.batch(1, 1)], m, (1, 2, 3), (), {"printed": 1}, approval=False, refuse=(3,), **more); called.append(stock.calls.count(m))
say("a member of S does not approve", called == [0, 1], "Top does not close and the signer is not called; it is called once this member has fallen")
ends, valid, seen = until(1, falls={"end": (3, 2, 1)})
say("control: all three senders of Top fall", not all(ok for ok, _ in seen), f"{sum(ok for ok, _ in seen)} of {len(seen)} histories fit")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
