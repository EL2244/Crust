"""Names after the message for the exact signer on seeds, at full size, for OpenSSL's ML-DSA-65 verifier.

Run: python3 names_runs_toy.py        (about eight minutes)
Runs use real seeds, words from seeds, slots, tallies, audits, bare points and accounts. Batches and the key come from circuits on values,
and each output is a mask from the seeds plus a public value. Holders answer on accounts with no state, from a signed summary that holds no reply. Signatures on claims are ideal but in two plays.
"""
import sys
from collections import Counter
from itertools import cycle

import _names
from _names import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
END = {"mark w": "low", "mark KF": "z", "count": "hints", "count at Band": "hints", "end": "sign"}
class Pool:
    def __init__(s, g): s.g, s.atts, s.gates = g, [], []
    def take(s, why, omega=55, twice=False):
        while True:
            if not s.atts: a, b = s.g.batch(40, 40); s.atts, s.gates = a, s.gates + b
            a = s.atts.pop(); m = s.g.find(a, why, omega); n = m and twice and s.g.find(a, why, omega, 50)
            if m and (n or not twice): return (a, s.gates.pop(), m) + (n,) * twice
def serve(g, a, gate, m, O=None, cheat={}, omega=55, **more):
    """The honest coordinator: a run, then an audit of a refusal, and accounts after any failure. Gives names, late parties and a signature."""
    log = g.run(a, gate, m, O, cheat, omega=omega); named, late, sig, how = set(log.named), set(log.late), None, "run"
    if log.end == "end":
        if not g.verify(g.signature(log.o), m): named, late, _ = g.dispute(log, only=lambda x: x[0] == "z", **more); g.again(log, named | late); how = "release"
        sig = g.signature(log.o)
    elif log.end in END or log.end == "range":
        log = g.audit([log], cheat); named, late, how = set(log.named), set(log.late), "audit"
        if not (named or late or log.sums["audit"]): named, late, _ = g.dispute(log, **more)
    elif not (named or late): named, late, _ = g.dispute(log, **more)
    return Box(named=named, late=late, sig=sig, how=how)
def bump(m, by=1):
    m = m.copy(); i = (0,) * m.ndim; m[i] = m[i] ^ m.dtype.type(1) if m.dtype != np.int64 else (m[i] + by) % p if m[i] < p else m[i] - by
    return m
def lie(*name, by=1): return lambda x, m: bump(m, by) if x[:len(name)] == name else m

say("the check field", field(), "x^26 - x - 9 is irreducible modulo 1,021")
G4, G7 = Names(4, 1, 41), Names(7, 2, 72); P4, P7 = Pool(G4), Pool(G7)
for g, O, sizes_ in ((G4, (1, 2, 3, 4), (20, 20)), (G4, (1, 2, 4), (16,)), (G7, G7.all, (16, 16)), (G7, (1, 2, 3, 5, 6, 7), (12,)), (G7, (2, 3, 4, 6, 7), (12,))):
    tally, agree, free, carried, good, audits, wait, rounds, gates = Counter(), 0, [], 0, 0, [], [], 0, []
    for size in sizes_:
        atts, more = g.batch(size, size // 2, tuple(free)); gates += more; carried += len(free)
        for a in atts:
            msg = b"message %d" % (sum(tally.values()) // 3); gate = next(x for x in gates if g.keys.mem[O[0]][x].state == "free")
            log = g.run(a, gate, msg, O); ref = g.stock(a, msg); end = END.get(log.end); tally[end] += 1
            agree += end == ref.why and (end != "sign" or g.signature(log.o) == ref.sig); good += end == "sign" and g.verify(g.signature(log.o), msg)
            if end == "sign": rounds = max(rounds, len(log.prog[0].tr.g))
            else: wait.append(log)
            if len(wait) >= (1 if len(O) > 3 * g.f else 5): audits.append(g.audit(wait).sums["audit"]); wait = []
        free = [g.true[a].K for a in atts if all(g.keys.mem[j][g.true[a].K].state == "free" for j in g.all)] if O == g.all else []
    n = sum(tally.values())
    say(f"{len(O)} of {g.N} online", agree == n and good == tally["sign"] > 0 and all(audits) and audits, f"{n} attempts, {carried} on a carried part: {dict(sorted(tally.items()))}; each ends as the standard's pass; OpenSSL accepts {good}, in {rounds} rounds at most; {len(audits)} audits pass")

def band(g, pool, O):      # an attempt on which Band runs, at a bound of 38 hints
    while True:
        a, gate, m = pool.take("sign", 38); old = {j: g.snapshot(j) for j in O}
        if any(x[0] == "band" for x in g.run(a, gate, m, O, omega=38, mem=old).true): return a, gate, m
def seen(g, a, gate, m, O, name): return g.run(a, gate, m, O, mem={j: g.snapshot(j) for j in O}).true[name]
PLACES = [("top",), ("fetch", "w"), ("shift", "w"), ("mark", "w"), ("fetch", "K"), ("shift", "F"), ("mark", "K"), ("tally", 1, 0), ("tally", 1, 3), ("low",), ("tally", 2, 2), ("z",)]
FOLDS = [("level", 1, 3, 0), ("level", 1, 3, 3), ("level", 1, 0, 1), ("open", 1, 3), ("open", 1, 0)]
MOVES = ["plain", "level", "theta", "fit"]
def plays(g, pool, O, bad, others, places):
    """One lie at each kind of place. In the move 'fit' all cheaters send values on a polynomial through f honest ones and a zero at the prover."""
    res = Counter()
    for i, x in enumerate(places):
        a, gate, m = pool.take("sign"); how = MOVES[i % 4]
        r = serve(g, a, gate, m, O, {bad: lie(*x, by=300)}, how={bad: how}, agree=others)
        res[r.how] += 1; res["wrong"] += r.named != {bad} | (set(others) if how == "fit" else set()) or bool(r.late) or x == ("z",) and r.sig != g.stock(a, m).sig
    for x in (("band",), ("tally", 3, 2)):
        a, gate, m = band(g, pool, O); r = serve(g, a, gate, m, O, {bad: lie(*x)}, 38, how={bad: "plain"}, agree=others); res[r.how] += 1; res["wrong"] += r.named != {bad} or bool(r.late)
    a, gate, m = pool.take("low"); r = serve(g, a, gate, m, O, {bad: lie("tally", "audit")}, how={bad: "plain"}, agree=others); res[r.how] += 1; res["wrong"] += r.named != {bad}
    a, gate, m = pool.take("z"); true = {x: seen(g, a, gate, m, O, ("mark", x)) for x in "KF"}      # a cheater that guesses the marks cancels them
    r = serve(g, a, gate, m, O, {bad: lambda x, v: v ^ true[x[1]] if x[0] == "mark" and x[1] in true else v}, how={bad: "plain"}, agree=others); res[r.how] += 1; res["wrong"] += r.named != {bad} or r.sig is not None
    a, gate, m = pool.take("sign"); r = serve(g, a, gate, m, O, {bad: lambda x, v: ({k: bump(u) for k, u in v[0].items()}, v[1]) if x == ("list", 1) else v}); res["commitment"] += 1; res["wrong"] += r.named != {bad}
    a, gate, m = pool.take("sign"); r = serve(g, a, gate, m, O, {bad: lie("low")}, how={bad: "silent"}); res["silent account"] += 1; res["wrong"] += bool(r.named) or r.late != {bad}
    a, gate, m = pool.take("sign"); r = serve(g, a, gate, m, O, {bad: lambda x, v: None if x[0] == "shift" else v}); res["silence"] += 1; res["wrong"] += bool(r.named) or r.late != {bad}
    n = sum(v for k, v in res.items() if k != "wrong")
    say(f"lies, {len(O)} of {g.N} online", res["wrong"] == 0, f"{n} plays end with the cheater named or late and no honest party; found in {dict(sorted((k, v) for k, v in res.items() if k != 'wrong'))}")
plays(G4, P4, G4.all, 2, (), PLACES); plays(G4, P4, (1, 3, 4), 3, (), PLACES + FOLDS); plays(G7, P7, G7.all, 5, (1,), PLACES); plays(G7, P7, (1, 2, 4, 5, 6), 4, (7,), PLACES[1::2] + FOLDS)

g = G7; atts, gates = g.batch(40, 12); O, out, signed = g.all, [], 0
for bad, x in ((1, ("mark", "w")), (5, ("level", 1, 3, 1)), (None, None)):      # one stock, and two cheaters in turn
    while True:
        a = atts.pop(); m = g.find(a, "sign")
        if m: break
    r = serve(g, a, gates.pop(), m, O, {bad: lie(*x)} if bad else {}, how={bad: "plain"}); out.append((len(O), sorted(r.named))); O = tuple(j for j in O if j not in r.named)
say("one stock, two names", out == [(7, [1]), (6, [5]), (5, [])] and r.sig == g.stock(a, m).sig and g.verify(r.sig, m), f"online and named: {out}; the five sign on from the batch of seven")
a, gate, m = P7.take("sign"); log = g.run(a, gate, m, None, {1: lie("mark", "w"), 5: lie("fetch", "w")}); named, late, seen_ = g.dispute(g.audit([log]), how={1: "fit", 5: "fit"}, agree=(1, 5))
say("two cheaters at once", named == {1, 5} and not late, f"accounts that end at zero: {[j for j, x in seen_.items() if x.zero]}")
a, gate, m = P7.take("sign"); log = g.run(a, gate, m, (1, 2, 3, 4, 5), {1: lie("low")}); one, two = g.dispute(log, {1: "plain"}, frame=(1, 7)), g.dispute(log, {1: "plain"}, frame=(1, 7), need=4)
say("false values", one[0] == {1, 7} and two[0] >= {2, 3, 4, 5}, f"two cheaters bend all honest accounts: named {sorted(one[0])}; on 2f values that fit in place of 2f + 1, {sorted(two[0])}")
one, two = g.dispute(log, {1: "fit"}, agree=(1, 7)), g.dispute(log, {1: "fit"}, agree=(1, 7), need=4)
say("a false account on 2f values", not one[2][1].zero and two[2][1].zero, "it is refused on 2f + 1 values, and cleared on 2f")
g.real = {j: mldsa.MLDSA87PrivateKey.generate() for j in g.all}; pks = {j: k.public_key() for j, k in g.real.items()}
named, _, seen_ = g.dispute(log, {1: "plain"}, frame=(1, 7)); cert = lambda x, who: {l: (x.got[l], g.claim(l, b"value", pack(l, x.sm.hash, x.got[l]))) for l in who}
x, y = seen_[1], seen_[2]; good = cert(x, (2, 3, 4, 5, 6)); size = len(x.sig) + sum(len(s) for _, s in good.values())
bad = [judge(pks, 2, 1, x.sm.hash, x.sig, cert(x, (2, 3, 4, 5))), judge(pks, 2, 2, y.sm.hash, y.sig, cert(y, g.all)), judge(pks, 2, 2, y.sm.hash, y.sig, cert(y, list(y.got)[:4])), judge(pks, 2, 2, x.sm.hash, y.sig, good), judge(pks, 2, 1, y.sm.hash, x.sig, good)]
say("a certificate on ML-DSA-87", named == {1, 7} and judge(pks, 2, 1, x.sm.hash, x.sig, good) and not any(bad), f"{size} bytes of signatures name the cheater; four values, an honest account with bent values, and signatures on another summary name nobody")
g.real = None

def both(name, rule, g, tries, attack, text):
    got = []
    for d in ((), (rule,)): g.drop = d; got.append(sum(attack() for _ in range(tries)))
    g.drop = (); say(name, got[0] == 0 and got[1] > 0, f"{text}: {got[0]} of {tries} under all rules, {got[1]} without")
g, pool = G4, P4      # party 1 and the coordinator are corrupt, unless said
def forged():
    a, gate, m = pool.take("z")
    def move(told, sent, places):
        for k in told:
            if k[0] == "mark": told[k] = 0 * told[k]
            if k == ("list", 2):
                e = told[k]; told[k] = e | {1: ({x: W_OF[x[2]].sub(v, W_OF[x[2]].total(np.concatenate([u[0][x] for u in e.values()]))) for x, v in e[1][0].items()}, e[1][1])}
    log = g.run(a, gate, m, move=move); return log.end == "end" and abs(log.o.z).max() >= G1 - BETA
both("the commitment", "commit", g, 2, forged, "a cheater that reveals last cancels the sum, and a refused z is released")

def twice(first, move, low=False):
    """Party 2 alone sends Low in a first run, and the same gate serves a second run without it."""
    def attack():
        (a, gate, m), (b, _, n) = pool.take("sign"), pool.take("sign"); old = {1: g.snapshot(1)}
        one = g.run(a, gate, m, first, move=move); two = g.run(b, gate, n, (1, 3, 4), move=lambda *x: None, mem=old)
        if two.end != "end" or (2, ("low", 0)) not in one.sent: return False
        o, ref = two.o, g.stock(a, m); u = lambda z, c, w1: (G2 - centre(g.mv(z) - times(c, (g.t1 << 13) + g.pub.t0, Q) - G * w1)).ravel()
        mask = np.concatenate([two.true["low", i] for i in range(3)]) - u(o.z, o.c, o.w1); V = one.true["low", 0]
        return bool(((V - mask[:len(V)]) % Q == u(ref.z, ref.c, g.true[a].w1.reshape(6, 256))[:len(V)]).all())
    return attack
keep = {}
def missing(told, sent, places):      # party 3 never gets the root, and the coordinator computes its value from the others
    if ("root", 1) in told: return {3: "cut"}
    if ("list", 1) in told:
        e = told["list", 1]; told["list", 1] = e | {3: ({x: W_OF[x[2]].sub(0 * v, W_OF[x[2]].add(v, e[2][0][x])) for x, v in e[1][0].items()}, b"")}
both("the salt in the commitment", "salt", g, 2, twice((1, 2, 3), missing), "a party passes though another never revealed, and a release then gives Az - ct of the first attempt on a third of the places")
spoil = lambda told, sent, places: dict.fromkeys((3, 4), {("list", 1): {}}) if ("list", 1) in told else None
both("the gate is spent with the reveal", "gate at reveal", g, 2, twice(g.all, spoil), "the same, where two parties are shown a failed tally")
marks = lambda told, sent, places: dict.fromkeys((3, 4), {("mark", "K"): told["mark", "K"] ^ 1}) if ("mark", "K") in told else None
both("no reveal after a mark", "close at a mark", g, 2, twice(g.all, marks), "the same, where two parties are shown a mark and still reveal check 1")

def outsider():      # party 4 is corrupt and offline, and reads the messages of the first level
    a, gate, m = pool.take("sign"); O = (1, 2, 3); log = g.run(a, gate, m, O); name = ("level", 1, 3, 0); case = log.case[0]
    places, mine = replay(g, Ev(g.keys, 4, 4, drop=g.drop), case); x = next(y for _, y in places if y.name == name); true = replay(g, Ev(g.keys, 0, None), case)[1]
    dots = lambda s, t: np.concatenate([W_.dot(u, v) for u, v in zip(s.log[name][0][t], s.log[name][1][t])])
    a1, r = slot(3, 1), {j: lag(3, 4, j, O) * pow(lag(3, 0, j, O), -1, p) % p for j in O}
    f0, f1 = (sum(r[j] * lag(3, a1, j, O) * j**i for j in O) % p for i in (0, 1)); be = (f1 - 4 * f0) * pow(a1 - 4, -1, p) % p; al = (f0 - be) % p
    rest = sum(r[j] * log.msgs[j][0, name] for j in O) - dots(mine, 0) + mine.log[name][2] - mine.word(name, W_, x.n, (0,), case.runs[0].tr.g[x.r - 1])() - al * dots(mine, 1)
    return bool((rest * pow(be, -1, p) % p == dots(true, 1)).all())
both("a word is zero inside O only", "zero inside O only", g, 2, outsider, "a corrupt holder outside O reads the part of a level in one slot, with no mask")

def audits():      # three online, and one attempt leads two audits
    logs = [g.run(*pool.take("low"), (1, 2, 3)) for _ in range(3)]; got, was = [], g.drop
    for pair in (logs[:2], logs[::2]):
        log = g.audit(pair)
        if ("open", "audit", 3) not in log.true: return False
        g.drop = was + ("last mask",); s = replay(g, Ev(g.keys, 0, None), log.case[0])[1]; g.drop = was; L, u = s.log["last", 3], W_.up(N_.at(1))
        for i, (b, z) in enumerate(zip(L.plan, L.coins)): u = W_.mul(u, basis(W_, b, z.tobytes())[L.at[0] // int(np.prod(L.plan[i + 1:], dtype=int)) % b])
        got.append((u, log.true["open", "audit", 3][:1], s.log["claim"][3][0][0]))
    (u1, x1, t1), (u2, x2, t2) = got
    return bool((W_.sub(W_.mul(u2, x1), W_.mul(u1, x2)) == W_.sub(W_.mul(u2, t1), W_.mul(u1, t2))).all())
both("one audit for an attempt", "one audit", g, 2, audits, "two openings under one last mask show a sum of hidden vectors with no mask")

case = Box(one=g.key.q1); name = (0, ("point",)); secret = int(g.s1.ravel()[0] % Q); weight_ = lambda sm: values(F, 1, None, "w", ("account", sm.h0), 0)
blank = lambda: Box(d={}, x={}); runs = iter(range(10**6))
def ask(j, signer_, sm): sig = g.claim(signer_, b"summary", sm.hash); return {l: answer(g, l, sm, sig) for l in (2, 3, 4)}
read = lambda v, w: F.mul(v, F.inv(w))      # the row is w (wire - message)
def bare_key():      # party 1 signs a false statement on a coefficient of the key
    e = next(runs); sm = summary(g, case, 1, {name: np.array([e])}, blank()); got = ask(1, 1, sm)
    return bool((read(at_point(got, (2, 3), 0)[2], weight_(sm)) == F.up(P.at((secret - e) % Q))).all())
both("the veil", "veil", g, 3, bare_key, "a corrupt prover has a coefficient of the key read")
def two_summaries():      # the same statement under other weights
    e = next(runs); sm = summary(g, case, 1, {name: np.array([e])}, blank()); q = Box(**vars(sm)); q.h0, q.d = H("other", sm.h0), {}
    q.c = delta(g, Ev(g.keys, 0, 1, pieces=False), case, q, {name: np.array([e])}); del q.d; q = sealed(q, g.drop); one, two = ask(1, 1, sm), ask(1, 1, q)
    diff = F.sub(at_point(one, (2, 3), 0)[2], at_point(two, (2, 3), 0)[2])
    return bool((read(diff, F.sub(weight_(sm), weight_(q))) == F.up(P.at((secret - e) % Q))).all())
both("the veil reads the summary", "summary in the veil", g, 3, two_summaries, "the same from two summaries of one statement")
def forged_summary():      # the coordinator names the honest party 2, under a signature of party 1
    e = next(runs); sm = summary(g, case, 2, {name: np.array([e])}, blank()); got = ask(2, 1, sm)
    if None in got.values(): return False
    point = (int(read(at_point(got, (3, 4), 2)[2], weight_(sm)).ravel()[0]) + e) % Q; own = int(Ev(g.keys, 1, 1).wire(case.one).ravel()[0])
    return (lag(2, 0, 1, (1, 2)) * own + lag(2, 0, 2, (1, 2)) * point) % Q == secret
both("the signature on the summary", "signature", g, 3, forged_summary, "a forged summary shows an honest point, and so a coefficient of the key")
def table():      # after an honest account the coordinator changes one reply of Shift, which fixes a table of Mark
    a, gate, m = pool.take("sign"); log = g.run(a, gate, m, cheat={1: lie("tally", 1, 3)}); pf = account(g, 2, log.case[2], log.msgs[2]); sm = summary(g, log.case[0], 2, log.msgs[2], pf)
    q = Box(**vars(sm)); q.case = copy.deepcopy(sm.case); v = q.case.runs[0].tr.fact["v", "w"]; v[0] = (v[0] + 1) % p; q = sealed(q, g.drop)
    one, two = answer(g, 3, sm, pf.sig), answer(g, 3, q, pf.sig)
    if two is None: return False
    bare_ = [delta(g, Ev(g.keys, 3, 2, 3, consts=False), x.case, x)[0] for x in (sm, q)]
    return bool((K.sub(one[0], two[0]) == K.sub(*bare_)).all() and K.sub(*bare_).any())
both("the summary holds the rows", "rows in the summary", g, 2, table, "two answers under one veil differ by a bare form in the vectors of a test slot")
def memory():      # party 1 names a ready nonce with the description of a constant, and party 4 holds no points
    a, _, _ = pool.take("low"); sm = summary(g, Box(one=Box(fam=2, label=None, shape=(1,), e=np.zeros(1, np.int64)), named=a), 1, {name: np.zeros(1, np.int64)}, blank())
    old = g.keys.mem[4].pop(a); got = ask(1, 1, sm); g.keys.mem[4][a] = old
    point = read(F.sub(got[2][2], through(F, {1: F.zero(1), 4: got[4][2]}, 2)), weight_(sm)); y = g.keys.mem[1][a].y; own, true = (int(Ev(g.keys, *x).wire(y).ravel()[0]) for x in ((1, 1), (0, None)))
    return (lag(2, 0, 1, (1, 2)) * own + lag(2, 0, 2, (1, 2)) * int(point.ravel()[0])) % Q == true
both("holders read the description", "description", g, 3, memory, "answers from memory beside one from the description show a coefficient of a ready nonce")
def kernel(M):      # a vector modulo p that the rows of M send to zero
    M, piv, r = M.copy() % p, [], 0
    for c in range(M.shape[1]):
        at = np.nonzero(M[r:, c])[0] if r < len(M) else []
        if len(at) == 0: continue
        M[[r, r + at[0]]] = M[[r + at[0], r]]; M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
        for i in range(len(M)):
            if i != r: M[i] = (M[i] - M[i, c] * M[r]) % p
        piv.append(c); r += 1
    v = g.rng.integers(1, p, M.shape[1]); v[piv] = 0; v[piv] = -(M[:r] @ v) % p
    return v
def joined():      # three online; errors at Shift in two later attempts cancel under the weights that the first one fixes
    O = (1, 2, 3)
    while True:
        first = g.run(*pool.take("low"), O); key_ = ("check", "audit", H("audit", first.case[0].runs[0].tr.g[-1]))
        d = kernel(np.concatenate([values(W_, 26, None, "w", key_, 4 * r + 2) for r in (1, 2)]).T)
        logs = [first] + [g.run(*pool.take("sign"), O, {1: lambda x, v, e=e: (v + e) % p if x == ("shift", "w") else v}) for e in (d[:26], d[26:])]
        if all(x.end == "mark w" for x in logs): return g.audit(logs).sums["audit"]
both("an audit reads all its runs", "all runs in the audit", g, 2, joined, "two attempts that would sign are refused, and the audit passes")
def cancel():
    a, gate, m = pool.take("sign"); return not serve(g, a, gate, m, None, {1: lie("shift", "w")}, how={1: "theta"}).named
both("the last coin reads x", "x in theta", g, 2, cancel, "a false account is cleared")
def slots_():      # Low from the honest panel (2, 3), read by party 1 as two slots and as points with no mask
    a, gate, m = pool.take("sign"); log = g.run(a, gate, m, move=lambda told, sent, places: "stop" if ("low", 1) in told else None)
    cut = slice(384, 768); u, _, m1 = (v[cut] for v in log.prog[1].log["low"]); aim = replay(g, Ev(g.keys, 0, None), log.case[0])[1].log["low"][0][cut]; A_, rest = [], []
    for j in (2, 3):
        w, at = [lag(2, slot(2, t), j, (2, 3)) for t in (0, 1)], [(0, 1), (slot(2, 1), 1)]
        A_.append([w[i] * lag(2, j, at[i][0], at[i]) % Q for i in (0, 1)])
        rest.append((log.sent[j, ("low", 1)] - sum(w[i] * lag(2, j, 1, at[i]) % Q * v for i, v in enumerate((u, m1)))) % Q)
    two = (A_[1][1] * rest[0] - A_[0][1] * rest[1]) % Q * pow((A_[0][0] * A_[1][1] - A_[0][1] * A_[1][0]) % Q, -1, Q) % Q
    bare_ = sum(lag(2, 0, j, (2, 3)) * log.sent[j, ("low", 1)] % Q for j in (2, 3)) % Q
    return bool((two == aim).all() or (bare_ == aim).all())
both("bare points read one slot", "slot of the gate", g, 2, slots_, "with the gate in another slot, Low shows Az - ct with no mask on a quarter of the places")
a, gate, m = pool.take("sign"); log = g.run(a, gate, m, cheat={1: lie("tally", 1, 3)}); one, two = g.dispute(log, {1: "plain"}), g.dispute(log, {1: "plain"}, only=lambda x: x[0] != "tally")
say("an account covers the tally", one[0] == {1} and not two[0], "a false value in a tally is named, and nobody is named if accounts leave tallies out")

stop = lambda *x: "stop"
def early():      # one honest approval shows part of w1, and the attempt signs another message
    a, gate, m, n = pool.take("sign", twice=True); old = {1: g.snapshot(1)}; log = g.run(a, gate, n, move=stop, approve=(1, 2)); x = log.prog[1].all[0]
    cut = lambda ev, t: np.bitwise_xor.reduce(EM[THETA, fill(B, ev.wire(old[1][a].w1, t), x.n * 5 * len(x.S)).reshape(x.n, -1, 5)[:, t]], 1)
    got, aim = log.sent[2, ("top",)] ^ Ev(g.keys, 1, 2).word(B, ("runword", a, "top", log.prog[1].tr.g[0]), x.n, g.all, x.S), 0
    for t in x.S:
        I, at = lag(0, 2, slot(0, t), tuple(slot(0, u) for u in x.S)), (slot(0, t), 1)
        got ^= EM[smul(0, I, lag(0, 2, 1, at)), cut(Ev(g.keys, 1, 1), t)]; aim ^= EM[smul(0, I, lag(0, 2, slot(0, t), at)), cut(Ev(g.keys, 0, None), t)]
    two = g.run(a, gate, m, (1, 3, 4), mem=old); return bool((got == aim).all() and two.end == "end" and g.verify(g.signature(two.o), m))
both("Top on T - 2f slots", "slots of Top", g, 2, early, "on T - f slots one honest approval shows a third of w1, and three parties then sign another message")
def split():      # no message has the approval of all, and Top opens
    a, gate, m, n = pool.take("sign", twice=True); one, two = g.run(a, gate, m, move=stop, approve=(1, 2)), g.run(a, gate, n, move=stop, approve=(3, 4)); got = one.sent | two.sent
    e = np.stack([np.bitwise_xor.reduce([EM[lag(0, slot(0, t), j, g.all), got[j, ("top",)]] for j in g.all]) for t in (0, 1)], 1)
    return bool((word((e[:, :, None] >> np.arange(5) & 1).ravel()[:6144].reshape(4, -1)) == g.true[a].w1).all())
both("words read the digest", "digest in words", g, 2, split, "w1 opens from parties that hold two requests")
G5 = Names(5, 1, 5); P5 = Pool(G5); solve = lambda c, d: centre(intt(ntt(d % Q) * P.power(ntt(c % Q), Q - 2) % Q))
def sets():
    a, gate, m, n = P5.take("sign", twice=True); old = {1: G5.snapshot(1)}; one = G5.run(a, gate, m, (1, 2, 3), move=lambda *x: None); two = G5.run(a, gate, n, (1, 4, 5), move=lambda *x: None, mem=old)
    return one.end == two.end == "end" and bool((solve(one.o.c - two.o.c, one.o.z - two.o.z) == G5.s1).all())
both("two online sets share f + 1 parties", "two sets", G5, 2, sets, "among five holders two sets of three release on one nonce, which gives s1")

def alone():      # O names party 2 many times, an even number that 1,021 divides, and its gate then serves a run without it
    a, gate, m = pool.take("sign"); O = (2,) * 2 * p
    def move(told, sent, places):
        if ("root", 1) in told: told["root", 1] = H("root", *[sent[2, ("root", 1)]] * len(O))
        if any(k[0] == "low" for k in told): return "stop"
    one = g.run(a, gate, m, O, move=move); low = sorted(k[1][1] for k in one.sent if k[1][0] == "low")
    if not low: return False
    two = g.run(a, gate, m, (1, 3, 4)); ev, mem, c = Ev(g.keys, 1, 1), g.keys.mem[1], sample_in_ball(one.prog[2].tr.fact["ct"]); inv = pow(16, -1, Q)
    y = np.concatenate([ev.wire(mem[mem[a].K].y), ev.wire(mem[a].y)]); x = ((Q - 1) // 2 - 16 * intt(mat(g.pub.A, ntt(y))).ravel()) % Q
    own = (x * inv + times(c, ev.wire(g.key.q2), Q).ravel() + ev.wire(mem[gate].m)) % Q
    V = (lag(2, 0, 1, (1, 2)) * own + lag(2, 0, 2, (1, 2)) * np.concatenate([one.sent[2, ("low", i)] for i in low])) % Q
    d = V - np.concatenate([two.true["low", i] for i in range(3)]) - two.o.w1.ravel() * inv
    return bool((solve(c - two.o.c, d.reshape(6, 256)) == g.s2).all())
both("the parties of O are distinct", "distinct parties", g, 1, alone, "one honest party passes check 1 alone and sends Low, and a second run gives s2")
sets_ = cycle(((1, 2, 3, 5), tuple(np.arange(1, 5, dtype=np.int32)), (True, 2, 3, 4)))
def stranger():
    try: return g.run(*pool.take("sign"), next(sets_)).end != "refused"
    except (KeyError, TypeError): return True
    finally: lag.cache_clear(); weight.cache_clear()
both("O lies among the holders", "distinct parties", g, 3, stranger, "a set with another name, or with names of another type, is not refused")

def hidden(a, gate, m, drop):      # replies of Band less q where c t0 is positive, at a bound of 30 hints
    old = lambda: {j: g.snapshot(j) for j in g.all}; ref = g.run(a, gate, m, omega=30, mem=old())
    if ref.end != "count at Band": return False
    fact = ref.prog[0].tr.fact; e0 = centre(times(sample_in_ball(fact["ct"]), g.pub.t0, Q).ravel())[fact["doubt"]]; n = len(e0)
    def move(told, sent, places):
        for i in range(4):
            if ("band", i) in told: told["band", i] = told["band", i] - Q * (e0[n * i // 4:n * (i + 1) // 4] > 0)
    g.drop = drop; log = g.run(a, gate, m, omega=30, move=move, mem=old()); g.drop = ()
    return any(j > 1 and x[0] == "z" for j, x in log.sent)
while not hidden(*(att := pool.take("hints", 30)), ("form of replies", "range at Band")): pass
say("the range of replies at Band", not any(hidden(*att, d) for d in ((), ("form of replies",), ("range at Band",))), "false replies hide hints, and z of a refused attempt is released without the test of form and the test of range; either test stops it")

def honest():      # an honest account of party 2
    log = g.run(*pool.take("sign"), cheat={1: lie("tally", 1, 3)}); pf = account(g, 2, log.case[2], log.msgs[2]); return pf.sig, summary(g, log.case[0], 2, log.msgs[2], pf)
def old_signature():      # a forged summary carries the digest of an honest one
    sig, old = honest(); e = next(runs); sm = summary(g, case, 2, {name: np.array([e])}, blank()); sm.hash = old.hash; got = {l: answer(g, l, sm, sig) for l in (3, 4)}
    if None in got.values(): return False
    point = (int(read(at_point(got, (3, 4), 2)[2], weight_(sm)).ravel()[0]) + e) % Q; own = int(Ev(g.keys, 1, 1).wire(case.one).ravel()[0])
    return (lag(2, 0, 1, (1, 2)) * own + lag(2, 0, 2, (1, 2)) * point) % Q == secret
both("a holder forms the digest itself", "own digest", g, 2, old_signature, "an old signature serves a forged summary, which shows a coefficient of the key")
def loose(x):      # a digest that leaves types out and trusts a stored one
    if isinstance(x, np.ndarray): return H("a", x.shape, x)
    if isinstance(x, Box): return x.hash if hasattr(x, "hash") else loose(vars(x))
    if isinstance(x, dict): return H("d", *[H(repr(k), loose(v)) for k, v in sorted(x.items(), key=lambda t: repr(t[0]))])
    return H("l", *map(loose, x)) if isinstance(x, (list, tuple)) else H("v", x)
v = np.arange(3); PAIRS = [([1], (1,)), (b"5", 5), (b"None", None), (v, v.view(">i8")), (v, v.view(np.uint64)), (Box(a=1), {"a": 1})]
say("a digest reads types", all(digest(a) != digest(b) and loose(a) == loose(b) for a, b in PAIRS), f"{len(PAIRS)} pairs of values with the same bytes have two digests, and one if types are left out")
def refused(x):
    try: digest(x)
    except Stop: return True
say("a digest refuses other types", all(map(refused, (np.int32(2), 2.0, np.zeros(2), np.array([None]), {2}))) and not refused([2, "2", b"2", None, True, v]), "floats, sets and numbers of fixed width have no digest")
readings = cycle(("stored", "type"))
def reading():      # the coordinator changes a reply of Shift or the label of a wire in an honest summary
    how = next(readings); _names.digest = loose if "one reading" in g.drop else digest
    sig, sm = honest(); q = copy.deepcopy(sm); d = q.case.runs[0]; v, w = d.tr.fact["v", "w"], d.it.att.w.zeta
    if how == "stored": q.case.hash = _names.digest(sm.case); v[0] = (v[0] + 1) % p
    else: w.label = (w.label[0], b"%d" % w.label[1])
    got = {l: answer(g, l, q, sig) for l in (1, 3, 4)}; _names.digest = digest
    return None not in got.values() and (base := decode(got, 1, 3)) is not None and any(v.any() for v in at_point(got, base, 2).values())
both("a summary has one reading", "one reading", g, 2, reading, "a stored digest of a part, or a number written as bytes, names an honest party")
def nobody():      # the summary names the point 0 as its prover, where no veil lies
    e = next(runs); sm = summary(g, case, 0, {name: np.array([e])}, blank()); got = ask(0, 0, sm)
    return None not in got.values() and bool((read(at_point(got, (2, 3), 0)[2], weight_(sm)) == F.up(P.at((secret - e) % Q))).all())
both("the prover is a holder", "key of a holder", g, 2, nobody, "a key outside the profile has a coefficient of the key read")
def other_ring():      # party 1 describes bits of w1 of a ready attempt as the gate, and has them read modulo q
    log = g.run(*pool.take("sign")); sm = summary(g, log.case[0], 1, log.msgs[1], account(g, 1, log.case[1], log.msgs[1])); w = g.keys.mem[1][pool.take("low")[0]].w1; n = 1536
    for i in range(8):
        q = copy.deepcopy(sm); d = q.case.runs[0]; d.it.gate.m = Box(fam=0, label=w.label, shape=(n,)); d.tr.fact |= {"doubt": np.array([i]), ("test", "count at Band"): True, ("test", "check 3"): True}
        d.tr.g += [b"pad"] * 8; q.sent, q.c = [(0, ("band", 3))], {2: F.zero(1)}; got = ask(1, 1, sealed(q))
        if None in got.values(): return False
        r = [int(read(F.sub(F.sc(vec(2, [l - 1]), got[2][2]), got[l][2]), weight_(q)).ravel()[0]) for l in (3, 4)]      # the veil is gone
        pt = lambda s, l: int(Ev(g.keys, 1, 1, l).draw(B, w.label, n)[i]) ^ smul(0, lag(0, l, 0, (0, 1)), s)
        mine = int(w.e[i]) ^ int(np.bitwise_xor.reduce([Ev(g.keys, 1, 1).piece(U, "B", n, w.label)[i] for U in g.keys.sets if 1 not in U]))
        if {mine ^ s for s in (0, 1) if all(((l - 1) * pt(s, 2) - pt(s, l)) % Q in (x, -x % Q) for l, x in zip((3, 4), r))} != {int(Ev(g.keys, 0, None).wire(w)[i])}: return False
    return True
both("a row reads wires of its ring", "rings of wires", g, 2, other_ring, "a corrupt prover reads eight bits of w1 of a ready attempt")
def overflow():      # a constant near 2^63 makes a sum wrap at half of the values
    sm = summary(g, case, 1, {name: np.array([next(runs)])}, blank()); big = 2**63 - Q // 2; sm.c = {2: np.full((1, 11), big)}; got = ask(1, 1, sealed(sm))
    if None in got.values(): return False
    own = int(Ev(g.keys, 1, 1, consts=False).wire(case.one).ravel()[0]); D = lambda x: F.mul(weight_(sm), F.up(P.at(x % Q))); gap = -2**64 % Q
    wrap = np.isin((got[3][2] - 2 * got[2][2] + D(own) + big % Q) % Q, (-2 * gap % Q, -gap % Q))
    return [s % Q for s in range(-4, 5) if ((D(2 * own - s + int(case.one.e.ravel()[0])) >= Q // 2) == wrap).all()] == [secret]
both("constants lie in their rings", "range of constants", g, 2, overflow, "a corrupt prover reads a coefficient of the key")
answers = cycle(("short", "listed"))
def short():
    log = g.run(*pool.take("sign"), cheat={1: lie("tally", 1, 3)})
    try: return g.dispute(log, {1: next(answers)})[:2] != ({1}, set())
    except Exception: return True
both("an answer holds all rings", "rings of answers", g, 2, short, "a prover that answers first and leaves a ring out is cleared, and an answer of another type stops the coordinator")

def extra():      # party 2 lies at Low and adds its true points to the reveal
    kept = {}
    def cheat(x, v):
        if x[0] == "low": kept[x] = v; return bump(v, 300)
        return (v[0] | kept, v[1]) if x == ("list", 2) else v
    r = serve(g, *pool.take("sign"), None, {2: cheat}); return (r.named, r.late) != ({2}, set())
both("a reveal holds its parts only", "parts of a reveal", g, 2, extra, "a check fails, and nobody is named or late")
def put(v, to): v = v.copy(); v[0] = to; return v
BAD = [(("top",), lambda v: put(v, 200)), (("mark", "w"), lambda v: put(v, 200)), (("shift", "w"), lambda v: v[:-1]), (("fetch", "K"), lambda v: put(v, p)), (("low",), lambda v: v.astype(float)),
       (("tally", 1, 3), lambda v: v[0]), (("list", 1), lambda v: ({}, v[1])), (("list", 2), lambda v: v[0]), (("level", 1, 3, 0), lambda v: list(v)), (("salt", "audit"), lambda v: v[:5]), (("z",), lambda v: v[1:])]
forms = cycle(BAD)
def malformed():
    x, bad = next(forms); a, gate, m = pool.take("low" if x[-1] == "audit" else "sign")
    try: r = serve(g, a, gate, m, (1, 2, 4) if x[0] == "level" else None, {2: lambda n, v: bad(v) if n[:len(x)] == x else v})
    except Exception: return True
    return r.named != {2} or bool(r.late) or x == ("z",) and r.sig != g.stock(a, m).sig
both("the form of a message", "form of messages", g, len(BAD), malformed, "a malformed message stops the coordinator or names nobody")
def cancel_(told, k):      # party 1 takes the entry that cancels the sum
    e = told[k]; told[k] = e | {1: ({x: W_OF[x[2]].sub(v, W_OF[x[2]].total(np.concatenate([u[0][x] for u in e.values()]))) for x, v in e[1][0].items()}, e[1][1])}
def released(move, cheat={}):      # whether honest parties send z of an attempt that the standard refuses
    return any(j > 1 and x[0] == "z" for j, x in g.run(*pool.take("z"), cheat=cheat, move=move).sent)
def reroot(told, sent, places):
    for k in list(told):
        if k[0] == "mark": told[k] = 0 * told[k]
        if k[0] == "list": cancel_(told, k); t = next(x for x in places if x.name == k).tally; told["root", k[1]] = H("root", *[seal(t, l, told[k][l]) for l in g.all])
both("one root for a tally", "one root", g, 3, lambda: released(reroot), "a new root comes beside the list, and a refused z is released")
def wide(v):      # a value near 2^63 that keeps the row of Shift true, and blanks the table of Mark when it is read as a float
    u = 2**63 + 2**20; u += (v + 2**64 - u) % p
    while min((int(float(u)) + d) % p for d in (-2048, 0, 2048, 4096)) < 393: u += p
    return u
def widen(told, sent, places):
    for k in told:
        if k[0] == "shift": told[k] = np.array([wide(int(v)) for v in told[k]], np.uint64)
both("the form of a reply", "form of replies", g, 2, lambda: released(widen), "replies of another type blank the tables of Mark, and a refused z is released")
def floats():      # the entry of party 1 is a list of floats, whose printed form hides the low digits
    own = {}
    def move(told, sent, places):
        for k in told:
            if k[0] == "shift" and k[1] != "w": told[k] = (told[k] + 500) % p
            if k[0] == "list" and (x := ("tally", k[1], 3)) in own:
                told[k][1][0][x][0][:] = own[x][0][:] = 1e13 + (-W_.total(np.concatenate([u[0][x] for j, u in told[k].items() if j != 1])).ravel() - 10**13) % p
    was = g.drop; g.drop += ("form of messages",)      # the coordinator leaves its own test out
    out = released(move, {1: lambda x, v: own.setdefault(x, [np.full(26, 1e13)]) if x[0] == "tally" and x[2] == 3 else v}); g.drop = was
    return out
both("the form of an entry in a list", "form of entries", g, 4, floats, "a cheater picks its committed value after the reveals, and a refused z is released")
lone = lambda label, shape: sealed(Box(case=Box(one=Box(fam=2, label=label, shape=shape)), j=1, sent=[name], st=H("st"), h0=H("h0"), coin={}, x={}, t={}, c={2: F.zero(1)}))
shapes = cycle(((10**5,), (-2, 2**63 - 50000)))
def large(): stream.cache_clear(); ask(1, 1, lone(("x",), next(shapes))); return stream.cache_info().currsize > 0
both("the cap on positions", "caps", g, 2, large, "a short summary has a holder draw 100,000 values")
both("no wire under the label of veils", "label veil", g, 1, lambda: ask(1, 1, lone((("veil", b""), 1), (1,)))[2] is not None, "such a summary is answered")
def lacking():
    sm = lone(("x",), (1,)); sig = g.claim(1, b"summary", sm.hash); del sm.coin
    try: return answer(g, 2, sm, sig) is not None
    except AttributeError: return True
both("the fields of a summary", "form of summaries", g, 1, lacking, "a missing field stops a holder")
torn = cycle(("torn", "more", "twice", "no d", "no sig"))
def account_form():
    try: r = serve(g, *pool.take("sign"), None, {2: lie("tally", 1, 3)}, how={2: next(torn)})
    except Exception: return True
    return r.named != {2} or bool(r.late)
both("the form of an account", "form of accounts", g, 5, account_form, "an account with short, extra, doubled or missing parts stops the coordinator")
low = lambda O=(1, 2, 3): g.run(*pool.take("low"), O)
lists = cycle((lambda: [low()] * 2, lambda: [low() for _ in range(6)], lambda: [low(), low(g.all)], lambda: [g.run(*pool.take("sign"), (1, 2, 3))]))
both("the list of an audit", "lists of audits", g, 4, lambda: bool(g.audit(next(lists)()).sent), "a repeat, six attempts, another O or a released attempt are audited")
def burnt():      # a refused list names an attempt on which party 1 lied at Mark
    x, y = low(), g.run(*pool.take("sign"), (1, 2, 3), {1: lie("mark", "w")}); g.audit([x]); g.audit([x, y]); log = g.audit([y])
    return bool(log.late) or g.dispute(log, {1: "plain"})[:2] != ({1}, set())
both("a refused list marks nothing", "marks on a refusal", g, 2, burnt, "a later audit finds honest parties late, and the cheater has no name")
both("the gate masks Low", "mask at Low", g, 2, slots_, "with no gate, the same reader gets Az - ct from the points of Low")
ran = cycle(((1, 2, 3), g.all))
def two_sets():      # the coordinator names the sets (1, 2) and (1, 3) for one attempt, and party 1 resets its own mark
    log, got = low(next(ran)), []
    for O in ((1, 2), (1, 3)):
        log.prog[1].live["att"].state = "closed"; one = g.audit([Box(**vars(log) | {"O": O})])
        if ("open", "audit", 3) not in one.true: return False
        ev, d = Ev(g.keys, 0, None), one.case[0].runs[0]; r = Prog(ev, d.O, g.N, d.label, d.tr); pump(signer(r, g.pub, d.req, d.it, g.key, d.omega), r)
        s = Prog(ev, O, g.N, (d.label, "audit"), one.case[0].audit, drop=("last mask",)); pump(auditor(s, r.rows), s); L, u = s.log["last", 3], W_.up(N_.at(1))
        for i, (b, z) in enumerate(zip(L.plan, L.coins)): u = W_.mul(u, basis(W_, b, z.tobytes())[L.at[0] // int(np.prod(L.plan[i + 1:], dtype=int)) % b])
        got.append((u, one.true["open", "audit", 3][:1], s.log["claim"][3][0][0]))
    (u1, x1, t1), (u2, x2, t2) = got; left = W_.sub(W_.mul(u2, x1), W_.mul(u1, x2))
    return bool((left == W_.sub(W_.mul(u2, t1), W_.mul(u1, t2))).all() and left.any())
both("an audit has the O of its run", "O of an audit", g, 2, two_sets, "one attempt is audited under two sets of the coordinator's choice, and two openings under one last mask show a sum of hidden vectors")
wrong = cycle(("part", "none"))
def other_kind():      # the request names a free kept part, or a name that nobody holds, as the gate
    x = pool.take("low"); g.run(*x); a, _, m = pool.take("sign"); k = g.keys.mem[2][x[0]].K
    states = lambda: [g.keys.mem[j][y].state for j in g.all for y in (a, k)]; was = states()
    try: end = g.run(a, k if next(wrong) == "part" else ("none",), m).end
    except (AttributeError, KeyError): end = None
    return end != "refused" or states() != was
both("a run names an attempt and a gate", "kinds of names", g, 2, other_kind, "a kept part is spent as a gate, or a name that is not held stops the parties")

g = G7; log = g.run(*P7.take("sign")); g.real = {j: mldsa.MLDSA87PrivateKey.generate() for j in g.all}; pks = {j: k.public_key() for j, k in g.real.items()}
def renamed():      # three honest values modulo q are read modulo 1,021, and parties 1 and 7 sign what fits
    x = g.dispute(log, only=lambda x: x[0] == "z")[2][2]; sign = lambda l, v: g.claim(l, b"value", pack(l, x.sm.hash, v, g.drop))
    got = {l: ({3: x.got[l][2]}, sign(l, x.got[l])) for l in (3, 4, 5)}
    for l in (1, 7): v = {3: through(W_, {h: x.got[h][2] for h in (3, 4, 5)}, l)}; got[l] = (v, sign(l, v))
    return judge(pks, 2, 2, x.sm.hash, x.sig, got, g.drop)
both("values are signed by ring", "rings of values", g, 1, renamed, "a certificate names an honest party")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
