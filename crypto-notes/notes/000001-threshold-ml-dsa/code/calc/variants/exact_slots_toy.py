"""Yedoma on slots at full size (proofs/exact-on-slots.md), for OpenSSL's ML-DSA-65 verifier.

Run: python3 exact_slots_toy.py        (about two minutes)
All steps after the message run on real seeds, points in slots, covers, pads, folds and Verdict. Key generation and batches run their circuits on values,
with leaders and with the digits of w1 as kept places, and deal each output in its slots from one set of pieces. The keys for covers are dealt too.
Points of bits lie in GF(32), and spread vectors take the slots in turn. The lies at the end read true values to pick the attempt, the message and the false bit of Top.
"""
import sys

from _exact_slots_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
END = {"mark w": "low", "mark KF": "z", "count": "hints"}
FEW = dict(flat=False, packed=False, approve=False, late=False)


def expect(g, atts, gates, msg, omega):
    ref = [g.stock(a, msg, omega) for a in atts]
    both = [r for r in ref if r.why in ("hints", "sign")][:gates]
    return next((r for r in both if r.why == "sign"), None) or Box(why="hints" if both else "z" if any(r.why == "z" for r in ref) else "low")


def signs(name, N, f, kappa, sizes, k=1, omega=55, **prof):
    g = Slots(N, f, kappa, 100 * N + 10 * k + len(prof), **prof); T, mem = g.prof.T, g.keys.mem
    tally, agree, good, carried, band, kept, free, gates, rounds, used, n = Counter(), 0, 0, 0, 0, 0, [], [], set(), set(), 0
    for size in sizes:
        atts, more = g.batch(size, size // 2 + 2, tuple(free)); gates += more; carried += len(free)
        for i in range(0, size, k):
            now, msg = atts[i:i + k], b"message %d" % n; O = tuple(sorted(g.all[(i // k + t) % N] for t in range(T))); S = tuple(sorted(O[(n + t) % T] for t in range(f + 1)))
            gs = [x for x in gates if all(mem[j][x].state == "free" for j in g.all)][:min(k, 2)]
            old = mem[O[0]].get("kept"); old = dict(kept=old[0]) if old and old[1][1] == msg else {}; kept += bool(old)
            out, log = g.run(now, gs, msg, O=O, S=S, omega=omega, **old); ref = expect(g, now, len(gs), msg, omega)
            ends = {END.get(o, o) if isinstance(o, str) else "sign" for o in out.values()}; end, o = ends.pop() if len(ends) == 1 else "split", out[O[0]]
            agree += end == ref.why and (end != "sign" or (g.signature(o) == ref.sig if omega == 55 else (o.z == ref.z).all()))
            good += end == "sign" and g.verify(g.signature(o), msg); tally[end] += 1; band += any(x[0] == "band" for x in log if isinstance(x, tuple)); n += end == "sign"
            used |= {(g.true[a].sb, g.true[a].sr, g.true[g.true[a].K].sb) for a in now}
            if end == "sign": rounds.add(o.rounds)
            for j in set(g.all) - set(O):      # preparers outside O close the attempt when a batch carries its part
                for a in now: close(mem[j], mem[j][a])
        free = [g.true[a].K for a in atts if all(mem[j][g.true[a].K].state == "free" for j in g.all)]
    runs = sum(tally.values())
    say(name, agree == runs and good == tally["sign"] > 0 and carried and len(used) > 1, f"{runs} runs on {sum(sizes)} attempts, {carried} on a carried part, {len(used)} layouts: {dict(sorted(tally.items()))}; each ends as the standard's passes; OpenSSL accepts {good}"
        + f"; Band ran {band} times" + (f"; {kept} runs on a kept approval" if g.prof.approve else "") + (f"; a release takes {min(rounds)} rounds" if g.prof.flat else ""))
    return tally, good


x = np.concatenate([np.arange(9000), Q - 1 - np.arange(9000), np.random.default_rng(1).integers(0, Q, 20000)]); ok = []
for f in (1, 2):
    g = Box(code=X.leaders(f)); XG.rng = np.random.default_rng(f)
    for fault in (None, "digit"):
        c, T = Group.line(g, x, Q, plus=f == 1); got, size = [], [sum(c.count.values())]
        for make in (X.rounding, rounding):
            c.fault = fault; got.append([number(c, t if isinstance(t, list) else [t], len(x)) for t in make(c, T, f == 1)]); size.append(sum(c.count.values()))
        ok.append(all((u == v).all() for u, v in zip(*got)) and size[1] - size[0] == size[2] - size[1])
say("the digits of w1 as kept places", ok == [True, False, True, False], "the same high bits, flags and payloads on all edges, with as many places and products; a planted fault differs (control)")

total = Counter()
for row in (("4 online, 1 corrupt, 2 slots", 4, 1, 2, (20, 20), 1, {}),
            ("the same, check 1 after the last Mark, Low and Release packed, short verdicts", 4, 1, 2, (16, 16), 1, dict(multi=True, lowpack=True, short=True)),
            ("the same, four attempts at once", 4, 1, 2, (16, 16), 4, dict(multi=True)),
            ("7 online, 2 corrupt, 3 slots", 7, 2, 3, (15, 15), 1, {}),
            ("the same, four at once, Low and Release packed, short verdicts", 7, 2, 3, (12, 12), 4, dict(multi=True, lowpack=True, short=True)),
            ("6 online, 2 corrupt, 2 slots, folds, Top and Fetch packed", 6, 2, 2, (12, 12), 1, dict(late=False)),
            ("any 3 of 4, folds, K and the rest in their slots", 4, 1, 2, (16, 16), 1, dict(T=3, spread=False, **FEW)),
            ("any 5 of 7, folds, all wires of test slots spread", 7, 2, 3, (12, 12), 1, dict(T=5, wide=True, **FEW)),
            ("any 5 of 7, four at once", 7, 2, 3, (8, 8), 4, dict(T=5, spread=False, multi=True, **FEW))):
    tally, good = signs(*row[:5], k=row[5], **row[6]); total["attempts"] += sum(row[4]); total["signatures"] += good
print("in all:", dict(total))
signs("the count, at a bound of 38 hints, eight at once among 4", 4, 1, 2, (32, 32), k=8, omega=38, multi=True, lowpack=True)

g = Slots(4, 1, 2, 9); atts, gates = g.batch(12, 4); a = next(a for a in atts if g.find(a, "sign")); m = g.find(a, "sign")
def marks_pass(i):
    """Both tests hold on the challenge that follows if bit i of Top is false, so that only a check can stop the lie."""
    t = g.true[a]; w1 = t.w1.copy(); w1[i % 1536] ^= 1 << i // 1536
    c = sample_in_ball(challenge(message_rep(g.pub.pk, m), w1)); r = (g.mv(t.y) - times(c, g.s2, Q)) % Q
    return abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(t.y + centre(times(c, g.s1, Q))).max() < G1 - BETA
def ends(name, at, mod, drop=()):
    old = {j: g.snapshot(j) for j in g.all}
    for x in old.values(): x["approved"].add(m)
    def move(told, log):
        if name in told: told[name][at] = (told[name][at] + 1) % mod
    return {o if isinstance(o, str) else "release" for o in g.run([a], gates[:1], m, mem=old, move=move, drop=drop)[0].values()}
lies = ((("top", 0), next(filter(marks_pass, range(6144))), 2, 1), (("fetch", "w", 0), -1, p, 1), (("shift", "w", 0), -1, p, 1), (("fetch", "K", 0), -1, p, 2), (("shift", "F", 0), -1, p, 2), (("low", 0, 0), -1, Q, 2))
say("one false value in a reply", all(ends(*x[:3]) == {f"check {x[3]}"} for x in lies), "to Top, or to Fetch or Shift for w, stops all parties at check 1, and to Fetch for K, Shift for F or Low at check 2")
out = [ends(*x[:3], (("row", x[0][0]),)) for x in lies]
say("  control", out == [{"range"}] + [{"release"}] * 5, "with the rows of its place left out of the checks each lie passes: Low opens after a false Top, and the other five runs release")
out = g.run([a], gates[:1], m)[0]
say("  control", g.signature(out[1]) == g.stock(a, m).sig, "the same attempt signs on true replies")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
