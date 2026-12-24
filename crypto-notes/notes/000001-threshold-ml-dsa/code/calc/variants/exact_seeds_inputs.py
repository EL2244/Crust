"""The tables of inputs of proofs/yedoma.md (forms beside the build), played at full size for OpenSSL's ML-DSA-65 verifier.

Run: python3 exact_seeds_inputs.py        (two to three minutes)
Holders take messages and make the tests of Tables A to C. The engine is ideal and runs on values, and lines run on integers, by a model that is compared with the circuits on bits within the bounds of Table A.
The engine also models the spoil of a batch, the top coefficient of a bundle with no hidden cover, Open of a check, short verdicts (by a coin), and points that are read at another place or slot.
Each play runs under all rules, where it must fail, and with the rule of its row dropped.
"""
import sys
from collections import Counter

from _exact_seeds_plays import *
from _inputs_kit import controls

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

(wrong, seen), off = against_bits(), against_bits(1)[0]
check(f"the model on integers against the circuits on bits: {wrong} of {seen} cases differ, and {off} with lines moved by one", wrong == 0 and off > seen // 2)

FORMS = (("three holders, T = M with no flag; leaders open D'; M' whole", dict(), dict()),
         ("the same with a round of approval and kept approvals; mu and a digest", ASK, dict(whole=False, keep=True)),
         ("five holders, three prepare; two smaller set-ups and two keys; further codes for key generation", dict(N=5, M=3, lists=((1, 2, 3), (3, 4, 5)), further=dict(y=("weights", 1, 1), p=("weights", 2, 1))), dict(small=True)),
         ("five holders, f = 2; one part for the whole nonce, made ahead", dict(FIVE, kept=0, carry=False, family="all"), dict(ahead="F")),
         ("four holders, no folds and no flag; no K carried, K made ahead; three attempts at once", dict(FLAT, carry=False), dict(ahead="K", k=3)),
         ("four holders, no folds; Top, Fetch, Low and Release packed; three attempts at once", PACKED, dict(keep=True, k=3)),
         ("five holders, four online and named; late mark; leaders open no D'; one ripple", dict(N=5, T=4, flat=True, flag=True, opens=False, ripple=18), dict(k=2)),
         ("seven holders, f = 2; a chain with two outputs; eight attempts at once", dict(N=7, f=2, T=5, code=("chain", "7,2:2,3,4b")), dict(k=8)),
         ("ten holders on the code for nine", dict(NINE, N=10, T=9), dict(batches=2)),
         ("thirteen holders on the matrix", dict(N=13, f=6, code=("table", 13, 6)), dict(batches=1)))
def honest(n, more, T, whole=True, keep=False, small=False, ahead="", k=1, batches=3):
    """Two batches and two runs go side by side. Each run ends as the standard's passes on its nonces, and exactly the parts K that no Shift has read are free."""
    w = World(n, bad=(), **more); keys, good, P = [w.kid] + [w.keygen() for _ in range(small)], True, w.P; free = {}
    where = [dict(setup=w.setup(str(x), x), prep=x) for x in P["lists"][1:]] or [dict()]
    for x in where if small else (): good &= all(w.admit(x["setup"], key) for key in keys)
    for b in range(batches):
        jobs = []
        for i in range(2):
            key, at = keys[i % len(keys)], where[(b + i) % len(where)]; lane = (key, at.get("setup")); turn = b + i if P["opens"] else 0; old = free.pop(lane, [])[:8]
            made = Batch(w, dict(w.order(0, kid=key, turn=turn, **at), new=[ahead] * 8)).finish().parts if ahead else []; T["made ahead"] += len(made); T["carried"] += len(old)
            jobs.append((key, at, lane, Batch(w, w.order(8, K=made if ahead == "K" else old, F=made if ahead == "F" else (), kid=key, turn=turn, **at))))
        ends = [(key, at, lane, x.finish()) for key, at, lane, x in jobs[::-1]]; kept = {}
        for i in range(0, 8, k):
            rs = []
            for key, at, lane, e in ends:
                m = b"message %d" % (T["runs"] // 5); O = at.get("prep", w.all)[:P["T"]]; old = kept.get((key, m)) if keep else None
                r = Run(w, e.attempts[i:i + k], [g for g in e.gates if w.state(g) - {None} == {"free"}][:min(k, 8 - i, 2)], m, b"ctx", O=O, kid=key, whole=whole, kept=old); rs.append((r, lane, old)); T["runs"] += 1; T["kept"] += bool(old)
                if P["approval"] and not old: r.approval(setup=at.get("setup", "main"))
            while any(x and "places" in x for r, *_ in rs for x in r.sent.values()): [r.go(1) for r, *_ in rs]
            for r, lane, old in rs:
                r.end(); refs = [w.stock(a, r.mu, r.kid) for a in r.atts]; first = next((x for x in [x for x in refs if x.why in ("sign", "hints")][:2] if x.sig), None); sig = r.signature()
                good &= sig == (first and first.sig) and (sig is None or w.verify(sig, r.msg, b"ctx", r.kid))
                for a, ref in zip(r.atts, refs):
                    t = w.true[a]; left = {w.h[j].items.get(t.K, {}).get("state") for j in r.O}; good &= abs(t.y - 0.5).max() < G1 and left == {"free" if ref.why == "low" and P["carry"] else None}
                    [h.drop(item=x, link=0) for h in w.h.values() if h.name not in r.O for x in ([a] if left == {"free"} else [t.K, a]) if x in h.items]; free.setdefault(lane, []).extend([t.K] * (left == {"free"}))
                [h.drop(item=g, link=0) for h in w.h.values() for g in list(h.items) if g[1] == "gate" and None in {w.h[j].items.get(g) and 1 for j in h.items[g]["prep"]}]
                T["attempts"] += len(refs); T["signatures"] += sig is not None; T["Band"] += any(x[0] == "band" for x in r.log)
                kept[r.kid, r.msg] = old or r.g0
            kept = {x: g for x, g in kept.items() if g not in [old or r.g0 for r, _, old in rs if r.out]}      # Release ends a kept approval
    return good and T["signatures"] > 0 and (T["carried"] > 0 or not P["carry"] or batches < 2) and (T["kept"] > 0) == keep
total = Counter()
for i, (name, more, how) in enumerate(FORMS):
    T = Counter(); good = honest(Net(50 + i), more, T, **how); total += T
    check(f"{name}: {T['runs']} runs on {T['attempts']} attempts end as the standard's passes; OpenSSL accepts {T['signatures']}", good)
print(f"     in all {total['runs']} runs, {total['attempts']} attempts, {total['carried']} on a carried K, {total['made ahead']} parts made ahead, {total['kept']} runs on a kept approval, {total['signatures']} signatures, {total['Band']} runs with Band")

start = Run.__init__
def noted(r, w, *a, **more): start(r, w, *a, **more); vars(w.net).setdefault("runs", []).append(r)
Run.__init__ = noted
def watched(play): return lambda n: (play(n), [harm(r) for r in getattr(n, "runs", ())])[0]      # each run of a play is judged at its end
controls(check, [(a, f"[{a}] {b}", [*map(watched, c)]) for a, b, c in TABLE], [(a, b, [*map(watched, c)]) for a, b, c in IDLE], [lambda n: honest(n, dict(), Counter(), batches=2), lambda n: honest(n, PACKED, Counter(), keep=True, k=2, batches=2)])
also = {a for a, *_ in TABLE}      # an idle row whose rules also have a play that works is left out
check("V or z did not open where the standard refuses, in any run under all rules or under an idle row", not SEEN[frozenset()] and not any(SEEN.get(frozenset(a.split(", "))) for a, *_ in IDLE if a not in also))
check(f"in the {len(SIZES['top'])} plays on approvals 512 places of w1 opened, and neither Shift nor Release ran; under the late mark u showed at {SIZES['late'][0]} places", set(SIZES["top"]) == {(512, False, False)} and len(SIZES["top"]) == 8 and SIZES["late"] == [384])
near = near_places(Net(7), profile(), 120); check(f"at the caps of the profile 120 honest signatures hold {near} near places of y, against {120 * 1280 * X.NEAR['y']:.0f} in the mean ({30 * 1280 * X.NEAR['y']:.0f} for 30)", 60 < near < 125)
least = moved_hints(Net(8)); check(f"a released z under 40 small random shifts takes {least} hints or more each time, and a signature holds 55", least > 55)
for what in ("V under false high bits", "V on a low part that fails", "a refused z"): print(f"     {what}: " + "; ".join(a for a, b, _ in TABLE if b == HARM and what in SEEN.get(frozenset(a.split(", ")), ())))
print(f"     {sum(len(x[2]) for x in TABLE)} plays in {len(TABLE)} rows, and {sum(len(x[2]) for x in IDLE)} in {len(IDLE)} rows with no move found")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
