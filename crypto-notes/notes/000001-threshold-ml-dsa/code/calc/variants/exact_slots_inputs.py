"""The tables of inputs of proofs/exact-on-slots.md, played on real points at full size for OpenSSL's ML-DSA-65 verifier.

Run: python3 exact_slots_inputs.py        (about nine minutes)
Holders take messages and make the tests of Tables A to C. Runs lie on real seeds, slots, covers, pads, folds and Verdict. So do the places of key generation and batches that read a slot:
the squares and cubes for trits, further sharings of the key, w1 and x, the difference, the digits of w1, the squares of digits, one opening on each test slot of w, gates and ties.
Circuits on bits, the link, rho, t, the first sharing of the key modulo p, the spread y, the wires of test slots and the keys of a set-up are ideal.
Each play runs under all rules, where it must fail, and with the rules of its row dropped. Plays read true values to pick attempts and messages, in place of many more runs.
"""
import sys

from _inputs_kit import controls
from _slots_inputs_plays_c import *

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)

RANGES = dict(LOW, x=(0, 700), m=(0, 700), y=(0, 600), w1=(0, 900), cut=SHORT)
FORMS = (("four on two slots; Top and Fetch packed, late mark, kept approvals", (4, 1, 2), {}, {}),
         ("the same with levers (a) to (c), on uneven ranges, and a restart", (4, 1, 2), RANGES, dict(restart=True)),
         ("the same with no lever, four attempts at once", (4, 1, 2), {}, dict(k=4)),
         ("seven on three slots, two corrupt", (7, 2, 3), {}, dict(size=12)),
         ("the same with levers (b) and (c), four at once", (7, 2, 3), dict(LOW, cut=SHORT), dict(size=12, k=4)),
         ("six on two slots, two corrupt; folds in batches and runs, Top and Fetch packed", (6, 2, 2), dict(tight=True), dict(size=12)),
         ("any three of four; folds over two slots, key from the same pieces", (4, 1, 2), dict(FEW, again=False), {}),
         ("any five of seven; folds, all wires of test slots spread, short verdicts", (7, 2, 3), dict(T=5, tests="spread", wide=True, tight=True, cut=SHORT), dict(size=12)),
         ("four of five holders prepare, in turns, and all four are online; lever (b)", (5, 1, 2), dict(LOW, M=4), dict(turns=True)),
         ("five prepare unpacked, and four named ones are online; approval, Top on panels, late mark", (5, 1, 2), dict(T=4, flag=True, approve=True, unpacked=True), dict(form="unpacked", named=True)),
         ("four with lever (b), eight at once, at a bound of 38 hints", (4, 1, 2), LOW, dict(size=32, k=8, omega=38)),
         ("four with no approval; Top from S, Fetch packed", (4, 1, 2), dict(approve=False, packs=("fetch",)), dict(size=10)),
         ("four with no flag; the gate is marked at Verdict", (4, 1, 2), dict(flag=False), dict(size=10)),
         ("four with no packed place in runs", (4, 1, 2), dict(approve=False, packs=()), dict(size=10)),
         ("four, with test slots in the slot of their bits", (4, 1, 2), dict(tests="home"), dict(size=10)),
         ("six with folds and lever (b), four at once", (6, 2, 2), LOW, dict(size=12, k=4)),
         ("any three of four, all wires of test slots spread, four at once", (4, 1, 2), dict(FEW, tests="spread", wide=True), dict(size=12, k=4)),
         ("four of five holders prepare twice; levers (a) to (c)", (5, 1, 2), dict(LOW, M=4, cut=SHORT), dict(size=10, sub=True)),
         ("five of six holders prepare, and any four are online; folds", (6, 1, 2), dict(M=5, T=4, flat=False), dict(size=10, sub=True)),
         ("the same, unpacked, with four named ones; Top from S, late mark", (6, 1, 2), dict(M=5, T=4, flag=True, unpacked=True), dict(size=10, sub=True, named=True, form="unpacked")),
         ("four with lever (b) in the schedule for one attempt", (4, 1, 2), dict(packs=("top", "fetch", "low"), again=False), dict(size=10)))
END, total = {"mark w": "low", "mark KF": "z", "count": "hints"}, Counter()
def honest(n, shape, prof, start, size=16, k=1, omega=55, restart=False, turns=False, named=False, form="packed", sub=False):
    """Two batches, the second on free parts K. Each run ends as the standard's passes on its nonces."""
    n.omega = omega; w = World(n, profile(*shape, **prof), (), form, start=start); p_, t, free, gates, at = w.p, Counter(), [], [], 0
    for b in range(2):
        prep = tuple(j for j in w.all if j != 1 + 4 * b) if turns else w.all[-p_.M:] if sub else w.all; fixed = prep[:p_.T] if named else None
        if turns or restart and b: free, gates = [], []; [h.restart() for h in w.h.values()]
        atts, more = w.batch(size, size // 2 + 2, free, prep=prep, O=fixed); gates += more; t["carried"] += len(free)
        for i in range(0, size, k):
            now, m = atts[i:i + k], b"message %d" % at; turn = 0 if p_.approve else i // k; O = fixed or tuple(sorted(prep[(turn + x) % p_.M] for x in range(p_.T))); S = tuple(sorted(O[(at + x) % p_.T] for x in range(p_.nS)))
            gs = [g for g in gates if all(g in w.h[j].mem for j in prep)][:min(k, 2)]; old = w.h[O[0]].kept; old = old[0] if old and old[3] == H("message", m) and old[4] == sorted(O) else None; n.refused.clear()
            c = w.run(now, gs, m, O=O, S=S, approval=old); ref = [w.stock(a, m, omega) for a in now]; far = [r for r in ref if r.why in ("hints", "sign")][:len(gs)]
            want = next((r for r in far if r.why == "sign"), None) or Box(why="hints" if far else "z" if any(r.why == "z" for r in ref) else "low")
            end = "sign" if c.z else {END.get(r, r) for _, _, r in n.refused}.pop(); good = end == want.why and (end != "sign" or (c.z.z == want.z).all() and signed(w, c, m) and (omega < 55 or w.g.signature(c.z) == want.sig))
            t.update(runs=1, attempts=len(now), good=good, signatures=end == "sign", kept=bool(old), band=any(x[0] == "band" for x in c.log)); at += end == "sign"
            for g in gs:      # preparers outside O drop what the run has used
                if g not in w.h[O[0]].mem: [w.h[j].mem.pop(g, None) for j in prep]
        free = [x for x in [w.true[a].K for a in atts] if all(x in w.h[j].mem for j in prep)]
    total.update(t)
    return t
runs = []
for i, (text, shape, prof, more) in enumerate(FORMS):
    def one(n, text=text, shape=shape, prof=prof, more=more, i=i):
        t = honest(n, shape, prof, 100 * (i + 1), **more)
        check(f"{text}: {t['runs']} runs on {t['attempts']} attempts, {t['carried']} on a carried K, end as the standard's passes; OpenSSL accepts {t['signatures']}", t["good"] == t["runs"] and t["signatures"] > 0)
        return done[-1]
    runs.append(one)
controls(check, [(r, f"[{r}] {t}", x) for r, t, x in TABLE_AB + TABLE_C], IDLE_AB + IDLE_C, runs, Net)
check("without its bar a packed Band was sent, and took these replies: " + ", ".join(f"{k} {bands[k]}" for k in ("zeros", "largest", "fitted", "true")), len(+bands) == 4)
t = luck(); check(f"the guess of the factors of Mark from public values was right for K in {t['K']}, for F in {t['F']} and for w in {t['w']} of {t['all']} passes that the standard refuses on K alone", t["K"] > 0)
def barred(rule, by, size=(4, 1, 2), prof={}, **more):
    """Honest holders take the profile with this rule dropped, and each of them refuses each run by the other rule."""
    n = Net(0, (rule,)); pl = Pool(n, size, prof, world=dict(bad=()), **more); runs = [pl.w.run([a], [gate], m, O=more.get("O")) for a, gate, m in (pl.take(x) for x in ("sign", "low", "z"))]
    return all(c.z is None for c in runs) and Counter(r for *_, r in n.refused) == {by: 3 * pl.w.p.T}
check("without T = M in A3, approval for Top or the bar on Shift, the profile is taken, and C2, C4 or C5 refuses three honest runs at each holder",
      barred("packed only among all", "O holds all preparers", **FOUR) and barred("approval for Top", "own test of approval", prof=dict(approve=False)) and barred("Shift not packed", "degree two in a bundle", prof=dict(packs=("top", "fetch", "shift"))))
print("in all:", {x: total[x] for x in ("runs", "attempts", "carried", "signatures", "kept", "band")}, "; rows:", len(TABLE_AB + TABLE_C), "; plays:", sum(len(r[2]) for r in TABLE_AB + TABLE_C), "; rows with no move:", len(IDLE_AB + IDLE_C))
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
