"""Yedoma at full size for OpenSSL's ML-DSA-44 and ML-DSA-87 verifiers (proofs/other-sets-yedoma.md).

Run: python3 sets_yedoma_toy.py        (ML-DSA-87, under twenty minutes; sets_yedoma_toy44.py runs it on ML-DSA-44)
All steps after the message run on real points, seeds, pads, folds and Verdict, in GF(32), F_q and F_509 with their check fields.
Key generation and batches are ideal: they run their circuits on values (leaders; largest numbers, zeros and second names among the inputs), and deal the outputs.
The moves are those of a lying coordinator among three holders. They pick attempts and messages by their true values, in place of more runs.
Each move on replies runs twice on one attempt and message, under all rules and with the rule of its row dropped. The move on F is a request for a batch, which holders test on their records.
A close changes states and erases no wire, so this test alone keeps an F to one attempt here. The check weighs each lane apart, but in the last move, where Fetch is a dot over the field of degree 21.
"""
import sys
from collections import Counter

from _sets_yedoma_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
def change(place, f):
    def move(told, log):
        if place in told: told[place] = f(told[place])
    return move
listed = Runner.row
def row(s, kind, ring, name, *more):      # ("row", "mark", "w") drops the row of one place
    if ("row",) + name not in s.drop: listed(s, kind, ring, name, *more)
Runner.row = row


@njit
def lean_mul(a, b):
    n = max(len(a), len(b)); o, w = np.empty((n, 21), np.int64), np.empty(41, np.int64)
    for i in range(n):
        w[:] = 0
        for s in range(21):
            for t in range(21): w[s + t] += a[i % len(a), s] * b[i % len(b), t]
        for s in range(40, 20, -1): w[s - 20] += w[s] % 509; w[s - 21] += 89 * (w[s] % 509)
        o[i] = w[:21] % 509
    return o
class Lean(Nine):
    """The check field of the lean profile, with x^21 = x + 89."""
    def size(s, n): return 2 * (n * 21 * 65 // 64 + 60)
    def inv(s, a): return s.power(a, p**21 - 2)
    def values(s, raw, n, mod=None): v = np.frombuffer(raw, np.uint16).astype(np.int64) & 511; return v[v < p][:n * 21].reshape(n, 21)
LEAN = Lean("P", 3, p, (21,), np.int64, lean_mul, True); X = np.eye(21, dtype=np.int64)[1:2]; BASIS = [LEAN.power(X, c) for c in range(28)]
apart = Runner.weights
def weights(s, W, n):
    """Over this field Fetch is a dot, whose columns are the slots: column c of a row takes the weight of this row times x^c."""
    w, at = apart(s, W, n), 0
    for ring, name, _, lin, _ in [r for r in s.rows if r[0].fam == W.fam] if W is LEAN else ():
        if name[0] == "fetch":
            J, h, _ = Y.Par(44).shape(name[1]); size = J if "columns of a dot" in s.drop else -(-J // -(-J // 21)); part = w[at:at + J * h].reshape(J, h, 21)
            part[:] = [W.mul(part[j // size * size], BASIS[j % size]) for j in range(J)]
        at += len(lin)
    return w
Runner.weights = weights

say("the check field", field(), "x^29 - x - 165 is irreducible modulo 509")
for name in (globals().get("SET", 87),):
    for N, f, flat, sizes in ((3, 1, False, (16, 16)), (5, 2, False, (12, 12)), (4, 1, True, (16, 16))):
        g = Group(name, N, f, 10 * N + f + name); tally, agree, free, carried, afterF, band, gates, good, bent = Counter(), 0, [], 0, set(), 0, [], 0, 0
        counts = np.bincount(np.concatenate([g.s1.ravel(), g.s2.ravel()]) + 2)
        say(f"{name}, key, {N} holders", g.same and len(counts) == 5 and counts.min() > 0.85 * counts.mean(), "both sharings hold the same integers; counts on -2 .. 2: " + str(counts.tolist()))
        for size in sizes:
            atts, more = g.batch(size, size // 2, tuple(free)); gates += more; carried += len(free)
            for i, a in enumerate(atts):
                msg = b"message %d" % (sum(tally.values()) // 3); gate = next(x for x in gates if g.keys.mem[1][x].state == "free")
                out, log, r = g.run(a, gate, msg, S=tuple(sorted(g.all[(i + k) % N] for k in range(f + 1))), flat=flat); ref = g.stock(a, msg)
                ends = {o if isinstance(o, str) else "sign" for o in out.values()}; end = ends.pop() if len(ends) == 1 else "split"
                agree += end == ref.why and (end == "sign") == (ref.sig is not None) and (end != "sign" or g.signature(out[1]) == ref.sig); tally[end] += 1; band += any(k[0] == "band" for k in log)
                if end == "sign": sig = g.signature(out[1]); good += g.S.stock_verify(g.pub.pk, msg, sig); bent += g.S.stock_verify(g.pub.pk, msg, sig[:99] + bytes([sig[99] ^ 1]) + sig[100:])
                if end == "mark F" and all(g.keys.mem[j][g.true[a].K].state == "free" for j in g.all): afterF.add(a)
            free = [g.true[a].K for a in atts if g.keys.mem[1][g.true[a].K].state == "free"]
        n = sum(tally.values())
        say(f"{name}, {f + 1} of {N} approve" + ", no folds" * flat, agree == n and good == tally["sign"] > 0 and carried and not bent and len(afterF) == tally["mark F"],
            f"{n} attempts, {carried} on a carried part, {len(afterF)} parts freed after a mark of F: {dict(sorted(tally.items()))}; each ends as the standard's pass on its nonce; OpenSSL accepts {good}, and {bent} with one bit changed; Band ran {band} times")
        if N == 3: g3 = g
    g, P = g3, g3.P; stock, nk = [], P.parts["K"][0] // 256
    def refuses(a, m):
        """The parts on which the standard's pass fails."""
        S, ref = g.S, g.stock(a, m); r = (g.mv(g.true[a].y) - S.mul(ref.c, g.s2)) % Q; wide = lambda z: abs(z).max() >= S.G1 - S.BETA
        return "".join(x for x, bad in (("w", abs(S.low_bits(r)).max() >= S.G2 - S.BETA), ("F", wide(ref.z[nk:])), ("K", wide(ref.z[:nk]))) if bad)
    def take(why, **o):
        """A ready attempt, a gate and a message on which the pass ends so, and at a mark fails on this part alone."""
        while True:
            if not stock: a, b = g.batch(24, 24); stock.extend(zip(a, b))
            a, gate = stock.pop(); m = g.find(a, why, **o)
            if m and refuses(a, m) == why[5:] * why.startswith("mark"): return a, gate, m
    def both(title, rule, tries, why, text, stop, move=None, bound=None):
        """A try works if z opens as the response on the nonce of an attempt that the standard refuses. Under all rules the holders must stop at the test that is named."""
        won, ends = {(): 0, (rule,): 0}, Counter()
        for _ in range(tries):
            a, gate, m = take(why); e = bound and bound(a, m); ref = g.stock(a, m, bound=e)
            for drop in won:
                for x in (g.keys.mem[j] for j in g.all): x[a].state, x[gate].state, x[x[a].K].state = "ready", "free", "bound"
                out, log, _ = g.run(a, gate, m, drop=drop, move=move, bound=e)
                won[drop] += ref.why != "sign" and ("z", 0) in log and (centre(np.concatenate([log["z", i] for i in range(g.N)])) == ref.z.ravel()).all()
                if not drop: ends.update({str(o) for o in out.values()})
        say(f"{name}, {title}", won[()] == 0 < won[rule,] and ends[stop] >= won[rule,] and sum(ends.values()) == tries, f"{text}: {won[()]} of {tries} under all rules, where the holders stop at {dict(sorted(ends.items()))}, and {won[rule,]} without")
    low = {87: 52, 44: 62}[name]; res = []
    for _ in range(14):      # a lower bound makes the count and Band decide often
        a, gate, m = take("sign", omega=999); out, log, _ = g.run(a, gate, m, omega=low); ref = g.stock(a, m, low)
        res.append((ref.why == out[1] if isinstance(out[1], str) else ref.why == "sign" and (out[1].z == ref.z).all(), ref.why, any(k[0] == "band" for k in log)))
    say(f"{name}, the count at a bound of {low} hints", all(x[0] for x in res) and len({x[1] for x in res}) == 2, f"14 passes of both norm tests end as they must: {dict(Counter(x[1] for x in res))}; Band ran {sum(x[2] for x in res)} times")
    J, C = P.parts["w"][1], P.S.CELLS
    def plant(x):      # the lone point; one near place too many; as many as there are slots
        x = x.reshape(-1, P.nw).copy(); x[:3] = C * 60000 + 3; x[0, 5] = Q - 1; step = P.nw // (J + 1); x[1, 7:7 + step * (J + 1):step] = Q - 1 - C * 250; x[2, 7:7 + step * J:step] = Q - 1 - C * 250
        return x.ravel()
    atts, gates = g.batch(3, 1, plant=plant); marks = [g.run(a, gates[0], b"planted", rounds=5)[1]["mark", "w"] for a in atts]
    say(f"{name}, planted values of x", marks[0].sum() == 1 and marks[1].tolist() == [1] + [0] * (J - 1) and not marks[2].any(), f"the lone point has a mark, {J + 1} near places give one mark in the first slot, and {J} give none")
    for x in "wFK": both(f"row of Mark, part {x}", ("row", "mark", x), 2, "mark " + x, "false marks release a response that the standard refuses", "check 1", change(("mark", x), lambda e: 0 * e))
    both("row of Shift, part F", ("row", "shift", "F"), 4, "mark F", "a shift of 250 releases a refused z", "check 1", change(("shift", "F"), lambda e: (e + 250) % p))
    a, gate, m = take("mark w"); one = g.run(a, gate, m)[1]
    def second(fresh, drop=()):
        """A batch on the F of the attempt 'fresh', or on a new F. Gives the slots in which two Shifts on F differ by the coefficient of (c - c')s1 at the place of the slot."""
        if "a taken F" not in drop and any(fresh in g.keys.mem[j] for j in g.all): return None      # a holder refuses an F that an attempt in its records has taken
        b = g.batch(1, 0, fresh=fresh)[0][0]; two = g.run(b, gate, b"other", rounds=4)[1]; d = times(g.stock(a, m).c - g.stock(b, b"other").c, g.s1[nk:], p).ravel()
        return int(((one["shift", "F"] - two["shift", "F"]) % p == d[g.true[a].F.place]).sum())
    kept, new, lost, J = second(a), second(None), second(a, ("a taken F",)), P.parts["F"][1]
    say(f"{name}, an F serves one attempt", kept is None and new < 2 and lost == J, f"after a mark of w the holders refuse a batch on this F; without the rule a second Shift differs by a coefficient of (c - c')s1 in {lost} of {J} slots, and on a new F in {new}")
    if name == 44:
        both("the test on c t0, at a lowered bound", "test on c t0", 2, "sign", "a response that fails the test is released", "ct0", bound=lambda a, m: abs(g.S.mul(g.stock(a, m).c, g.pub.t0)).max())
        a, gate, m = take("sign"); e = abs(g.S.mul(g.stock(a, m).c, g.pub.t0)).max(); out = g.run(a, gate, m, bound=e)[0]
        say("44, a close at this test", set(out.values()) == {"ct0"} and all(g.keys.mem[j][g.true[a].K].state == "free" for j in g.all), "all close after Top, and the kept part is free")
        a, gate, m = take("sign"); spare = g.pub.names.index(-1)
        def unnamed(told, log):
            if ("top",) in told: told["top",] = told["top",].copy(); told["top",].reshape(6, -1)[2:, 0] = [spare >> i & 1 for i in range(4)]
        say("44, a reply to Top with no name", set(g.run(a, gate, m, move=unnamed)[0].values()) == {"no name"}, "all close")
        unit = lambda v: v.any() and (LEAN.mul(v, LEAN.inv(v)) == LEAN.power(X, 0)).all()
        say("the check field of degree 21", (LEAN.power(X, p**21) == X).all() and all(unit(LEAN.sub(LEAN.power(X, p**d), X)) for d in (3, 7)), "x^21 - x - 89 is irreducible modulo 509")
        SE.CHECK = SF.CHECK = SF.CHECK[:3] + (LEAN,); true = []
        for drop in ((), ("columns of a dot",)): a, gate, m = take("sign"); o = g.run(a, gate, m, drop=drop)[0][1]; true.append(not isinstance(o, str) and g.signature(o) == g.stock(a, m).sig)
        say("44, true replies over this field", all(true), "a run signs with Fetch on w as two dots of 14 columns, and as one of 28")
        u = min(range(p), key=lambda u: max(abs(u - 254), abs(89 * u % p - 254))); err = np.zeros((28, 1), np.int64); err[[0, 1, 21], 0] = 11 * u * np.array([89, 1, -1])      # the values of slots 0 and 1 move by 89u and u
        both("at most d columns in a dot", "columns of a dot", 8, "mark w", "three errors in each row of Fetch on w cancel in check 1, and a refused z is released", "check 1", change(("fetch", "w"), lambda e: ((e.reshape(28, -1) + err) % p).ravel()))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
