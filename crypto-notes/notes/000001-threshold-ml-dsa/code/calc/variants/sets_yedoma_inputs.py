"""The tables of inputs of proofs/other-sets-yedoma.md (section 7) and the moves of Table 3 there, played at full size for OpenSSL's verifiers of the three parameter sets.

Run: python3 sets_yedoma_inputs.py        (about three minutes)
Holders take messages and make the tests of the rows that the plays name. The engine, with its audits and accounts, is ideal and runs on values, on one slot. Folds, roundings and trims run the circuits on bits.
Each play runs under all rules, where it must fail, and with the rules of its row dropped. A play is on ML-DSA-44 unless it names another set.
Plays on the test on c t0 lower its bound to 50,000, and sets_yedoma_third_test.py plays them at the bound of the standard.
"""
import sys
from collections import Counter

from _inputs_kit import controls
from _sets_yedoma_plays import *

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

L = ("leaders", 1)
FORMS = (("three holders", dict(), 1), ("five holders, f = 2, one ripple", dict(N=5, f=2, ripple=16), 1), ("four holders, no folds", FLAT, 1), ("four holders, no folds, three attempts at once", FLAT, 3), ("three holders, four attempts at once", dict(), 4),
         ("three holders, Q+ of 16 in roundings and 12 modulo p", dict(codes=dict(x=weights(16, 1), p=weights(12, 1))), 1), ("robust, four holders, no folds", dict(FIRM, flat=True), 1),
         ("robust, three or four prepare on two codes, two attempts at once", dict(FIRM, by_M={3: dict(y=L, x=weights(16, 1), p=L)}), 2), ("a lowered bound on c t0, three attempts at once, robust", dict(FIRM, **LOW), 3))
def honest(n, name, more, k, T, batches=4, bad=()):
    """A holder in bad makes no test, has a seat among the dealers of key generation and of each batch, and enters second names where it can. Each run ends as the standard's passes on its nonces,
    exactly the parts K that no Shift has read are free, and in the robust form all holders take the story of each run and clear each honest party."""
    w = world(n, name=name, bad=bad, **more); T["keys"] += w.second > 0 and name != 65; good, free = (w.K.p1 == w.K.s1 % w.p).all() and (w.K.p2 == w.K.s2 % w.p).all(), {}
    for b in range(batches):
        prep = w.all[:sorted(w.R["codes"])[b % len(w.R["codes"])]]; old = free.pop(prep, [])[:12]; seats = max(form(c, Q).seats for c in w.R["codes"][len(prep)].values())
        e = w.batch(12, K=old, prep=prep, turn=-(b // len(w.R["codes"]) % seats)); T["carried"] += len(old); O = prep if not w.R["robust"] or w.R["flat"] else prep[:3]
        for i in range(0, len(e.attempts), k):
            atts, m = e.attempts[i:i + k], b"message %d" % T["runs"]; gates = [g for g in e.gates if {w.h[j].items.get(g, {}).get("state") for j in O if j in w.h} == {"free"}][:min(len(atts), 2)]
            r = Run(w, atts, gates, m, O=O).all(); refs = [w.stock(a, m) for a in atts]; first = next((x for x in [x for x in refs if x.why in ("sign", "hints")][:2] if x.why == "sign"), None); sig = r.signature()
            good &= (sig is not None) == (first is not None) and (not first or (r.z == first.z).all()) and not (w.R["robust"] and (r.audits(True) or r.late)) and not harm(r)
            for a, ref in zip(atts, refs):
                left = {w.h[j].items.get(w.true[a].K, {}).get("state") for j in O if j in w.h}; good &= left == {"free" if ref.why in ("third", "low", "F") else None}; free.setdefault(prep, []).extend([w.true[a].K] * (left == {"free"})); T[ref.why] += 1
            T["runs"] += 1; T["attempts"] += len(atts); T["signatures"] += sig is not None; T["beside"] += sig is not None and w.true[r.out].second; T["stories"] += w.R["robust"]; T["Band"] += any(x[0] == "band" for x in r.log)
    return good and T["signatures"] > 0 and T["carried"] > 0
total = Counter()
for name in (44, 87, 65):
    for i, (text, more, k) in enumerate(FORMS if name == 44 else FORMS[:-1] if name == 87 else FORMS[:5]):
        T = Counter(); good = honest(Net(name + 100 * i), name, more, k, T, bad=(1,) * (i % 2)); total += T; total[name] += T["signatures"]
        check(f"{name}, {text}: {T['runs']} runs on {T['attempts']} attempts end as the standard's passes; OpenSSL accepts {T['signatures']}", good)
print(f"     in all {total['runs']} runs, {total['attempts']} attempts, {total['carried']} on a carried K, {total['F']} refused on F with K free, {total['third']} at the third test, {total['Band']} runs with Band; signatures {total[44]}, {total[87]} and {total[65]} on 44, 87 and 65, of which {total['beside']} from a batch in which a holder entered second names; it did so in the key generation of {total['keys']} forms; accounts on {total['stories']} runs of the robust form")

controls(check, [(a, f"[{a}] {b}", c) for a, b, c in TABLE], IDLE, [lambda n: honest(n, 44, dict(), 1, Counter(), 2), lambda n: honest(n, 87, FLAT, 2, Counter(), 2)])
check("under all rules and under an idle row, V opened under no false top and beside no w or F that fails, and no refused z opened", not SEEN.get(frozenset()) and not any(SEEN.get(frozenset(a.split(", "))) for a, *_ in IDLE))
check(f"under all rules the cheater alone is named, and no holder is late, in {sum(NAMED)} of {len(NAMED)} plays of the robust form", all(NAMED) and len(NAMED) == 10)
check("under all rules the plays on the constants of Fetch and Mark ran their picks against the holders: " + ", ".join(f"{a} {k}" for a, k in PICKS.items()), len(PICKS) == 5)
check(f"under all rules a spoil showed K, and the holders refused the next batch on it, in {sum(SPOILS)} of {len(SPOILS)} tries", all(SPOILS) and len(SPOILS) > 0)
check("the play on two Shifts on K fails while the test at the first round on K is kept, with the other two rules dropped", not again(K_twice, 30)(Net(0, ["a drop frees nothing", "own bindings"])))
check("the moves on b and on a short verdict fail on the values of the profile, with their tests dropped", not any(open_gate(x, par(x).b)(Net(0, ["bits of a gate"])) for x in (44, 87)) and not short_check(Net(0, ["least coordinates"]), 136))
flat, folds = ([late_K(Net(x), x, **more) for x in (44, 87, 65)] for more in (FLAT, {}))
check(f"under all rules, after false marks on a K that fails, V opens in {sum(v for v, _ in flat)} of 3 runs among four with no folds and in {sum(v for v, _ in folds)} of 3 with folds, and z opens in {sum(z for _, z in flat + folds)}", flat == [(True, False)] * 3 and folds == [(False, False)] * 3)
print(f"     under the caps of the profile 30 honest signatures hold {near_places(Net(0), profile())} near places of y")
print("     lean of the marks, in deviations, under the trim and with none: %.1f, %.1f, each on %d attempts with %d slots" % (LEAN[0][0], *LEAN[1]))
for what in ("V under false high bits", "V on a low part that fails", "V beside an F that fails", "a refused z"): print(f"     {what}: " + "; ".join(a for a, *_ in TABLE if what in SEEN.get(frozenset(a.split(", ")), ())))
print(f"     {sum(len(x[2]) for x in TABLE)} plays in {len(TABLE)} rows, and {sum(len(x[2]) for x in IDLE)} in {len(IDLE)} rows with no move found")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
