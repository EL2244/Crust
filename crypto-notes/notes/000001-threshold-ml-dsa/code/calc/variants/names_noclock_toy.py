"""Yedoma with no clock at the sizes of ML-DSA-65, for OpenSSL's verifier (proofs/exact-no-clock.md: Lemmas 1 and 2).

Run: python3 names_noclock_toy.py        (a few minutes)
Real: seeds, points, sharings of zero, tags, both checks, tested openings, audits and accounts of a run, on tagged and numbered links. Each attempt is compared with one pass of FIPS 204 on its nonce.
Ideal: the key and full batches, which come from circuits on values, as masks from the seeds plus public values. A small batch runs on points, with ties modulo q only.
The coordinator is honest. A slow party misses rounds and takes their messages in order when it is next asked, at the latest before a check and before its echo.
A message that would wait is refused, so caps, queues and waits have no part here. Plays read true values to pick attempts and to judge the result.
"""
import sys

from _names_noclock_plays import *

done = []
def say(name, good, text): done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)

for N, f in ((4, 1), (7, 2)):      # the hidden part of a sharing of zero modulo q, on the honest points
    g = base(N, f)
    def dims(n, terms, C):
        M = np.array([[np.prod([j + s for s in range(n)]) * j**t * lag(2, j, 0, (0,) + U) % Q for j in g.all if j not in C] for U in g.keys.sets if set(C) <= set(U) for t in range(terms)] or [[0]])
        return solve(M, np.zeros(len(M), np.int64), Q)[1]
    sets = [C for c in range(g.f + 1) for C in combinations(g.all, c)]
    say(f"zeros among {g.N}", all(dims(n, g.f, C) == 2 * g.f - len(C) > dims(n, g.f - 1, C) for n in range(g.f + 2) for C in sets), f"modulo q, on 0 to {g.f + 1} slots, they hide 2f - c honest points for all {len(sets)} corrupt sets, and fewer with one term less")

for N, rate, silent, most, sizes_ in ((4, 0, (), 1, (16, 16)), (4, 0.35, (), 2, (16, 12)), (4, 0.35, (3,), 1, (12,)), (7, 0, (), 2, (12, 10)), (7, 0.2, (), 1, (12, 10)), (7, 0.3, (2, 6), 2, (12,))):
    net = Net(len(done)); w = World(net, N, N // 3, bad=(), start=48 * len(done)); g = Co(w, 1, rate, len(done), silent); k = 1 if silent else w.f + 1; ends, agree, good, free, carried, audits, gates, runs = Counter(), 0, 0, [], 0, True, [], 0
    mem = w.h[0].items      # the record of the coordinator
    for size in sizes_:
        atts, more = w.fill(size, size, k, carry=free); gates += more; carried += len(free); Ks = [mem[a].K for a in atts]
        while atts:
            now, atts, msg = atts[:most], atts[most:], b"message %d" % (runs // 2); runs += 1
            some = []; [some.append(next(x for x in gates if x in mem and mem[x].state == "free" and mem[x].slot == mem[a].slot and x not in some)) for a in now]
            end, sig = g.serve(now, some, msg)
            for i, e in end.items(): ref = w.stock(now[i], msg); ends[e] += 1; agree += e == ref.why and (e != "sign" or sig == ref.sig); good += e == "sign" and w.g.verify(sig, msg)
            audits &= g.audit(1 if not rate else 5)
        free = [a for a in Ks if mem[a].state == "free"]
    audits &= g.audit(); n, s = sum(ends.values()), g.stat
    say(f"{N} parties, a share {rate} slow in each round, {len(silent)} silent, {most} at once", agree == n and good == ends["sign"] > 0 and audits and not (g.named or g.owe or s["left behind"] or net.refused),
        f"{n} attempts, {carried} on a carried part: {dict(sorted(ends.items()))}; each ends as the standard's pass; OpenSSL accepts {good}; rounds on 1, 2, 3 slots {[s['slots %d' % i] for i in (1, 2, 3)]}, {s['timers']} timers, {s['late']} catch-ups, checks by all {s['by all']}, by folds {s['by folds']}; no message is refused")

net = Net(9); w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1); lives = dict(w.h[2].life); w.h[2].restart(); old = w.request(parts=[("K", 0)], lives=tuple(lives[w.kid] if j == 2 else w.h[j].life[w.kid] for j in w.all))
told = w.ask(2, old); w.h[2].approve(kid=w.kid, message=m); lost = w.say(2, "run", M=m, attempts=(a,), gates=(gate,)); one = Co(w).serve((a,), (gate,), m)[1]; b, gate, n = w.fit("sign", gates=1, co=2); two = Co(w, 2)
say("a restart and a second coordinator", told == dict(life=w.h[2].life[w.kid], serial=old["serial"]) and lost is None and w.g.verify(one, m) and w.g.verify(two.serve((b,), (gate,), n)[1], n) and two.stat["by all"] == 1,
    "the new process announces its life and holds no attempt, the others sign without it, and under a second coordinator all four sign again")

def plays(N, bad, other, cases):
    """One kind of lie in each play, and cheaters answer first. An accomplice sends zeros on accounts of cheaters. Then the group signs on."""
    res, moves = Counter(), ("plain", "level", "silent", "tags", "no tags")
    for i, (why, move, lost) in enumerate(cases):
        om, k = 38 if why == "band" else 55, 1 + i % (N // 3 + 1); w = World(Net(i), N, N // 3, (bad,) + other, omega=om); a, b, gate, spare, m = w.fit(banded(w) if why == "band" else why, "sign", gates=2, k=k, at=k - 1, n=20)
        g = Co(w, 1, 0.2 * (i % 2), i, (), {bad: move} | {j: lambda x, m, *a: m for j in other}, dict.fromkeys((bad,) + other, moves[i % 5]))
        end, sig = g.serve((a,), (gate,), m); g.audit(); ref = w.stock(a, m); true = end[0] == ref.why and (om < 55 or sig == ref.sig)
        out = bad in g.named | g.owe; wrong = not (g.named | g.owe) <= set(g.cheat) or g.stat["left behind"] or (not out if lost else not true) or sig not in (None, ref.sig) and om == 55 or bad in g.owe and moves[i % 5] != "silent" or why == "band" and not g.stat["band"]
        res["named" if bad in g.named else "owing" if out else "no loss"] += 1
        wrong |= g.serve((b,), (spare,), m)[1] != w.stock(b, m).sig or not (g.named | g.owe) <= set(g.cheat); res["wrong"] += bool(wrong)
        if wrong: print("   play", i, why, end, g.named, g.owe)
    say(f"lies among {N}", not res.pop("wrong"), f"{len(cases)} plays: {dict(sorted(res.items()))}; no honest party is named or left owing, a false prover owes only if it is silent, and the next attempt signs")
PL = [("sign", lie(*x), True) for x in (("top",), ("fetch", "w"), ("shift", "w"), ("mark", "w"), ("fetch", "K"), ("shift", "F"), ("mark", "K"))]
LV = [("sign", both_(FOLD, lie("level", *x)), True) for x in ((3, 0), (3, 3), (0, 1))] + [("low", both_(points("all"), lie("level", 3, 1)), True)]
NAME = [("sign", x, True) for x in (both_(FOLD, points("ends")), lie("low"), points("test"), lie("z"))] + [("band", lie("band"), True)]
NONE = [("sign", x, False) for x in (points("all"), tags("all"), FOLD, both_(FOLD, tags("echo")), both_(FOLD, tags("ends")), tags("test"))]
plays(4, 2, (), PL + LV + NAME + NONE); plays(7, 5, (1,), PL[::2] + LV[1:3] + NAME[:4] + NONE[1::2])

for N in (4, 7):
    out, most, older, f = [], 0, 0, N // 3
    for i in range(8): ok, true, g = small(Net(i), 1 + i % (f + 1), N=N, rate=0.45, seed=i, silent=(1,) * (i % 4 == 3)); out.append(ok and true and not (g.named or g.owe or g.stat["left behind"])); most, older = max(most, g.stat["most lists"]), older + g.stat["older list"]
    say(f"a small batch among {N}", all(out) and 1 < most <= f + 1 and older, f"8 batches on a carried part pass with true sums; at most {most} lists open, and {older} times an older list is whole first")
    cases = [lie("diff"), lie("carry", 0, 3), lie("digit"), both_(FOLD, lie("level", 0, 0)), fitted, lambda x, m, *a: bump(m) if x == "e" else m, lambda x, m, *a: [bump(m[0]), m[1]] if x == "tree" and a[0].at == 5 else m,
             both_(lie("carry", 0, 9), lambda x, m, *a: {W: bump(v) for W, v in m.items()} if x[0] == "row" else m), next_number]
    res = Counter()
    for i, c in enumerate(cases):
        ok, _, g = small(Net(i), 1 + i % (f + 1), {1: c}, ("plain", "level", "tags")[i % 3], N, 0.2, i); res["named" if g.named == {1} else "owing" if g.owe == {1} else "wrong"] += 1; res["wrong"] += ok or not (g.named | g.owe) <= {1}
    say(f"lies in a batch among {N}", not res.pop("wrong"), f"false differences, carries, digits, levels, bits, notes, trees, rows and numbers: {dict(sorted(res.items()))}")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
