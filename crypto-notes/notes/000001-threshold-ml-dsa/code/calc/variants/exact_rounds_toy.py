"""Yedoma in fewer rounds at full size (proofs/exact-fewer-rounds.md, section 2), for OpenSSL's ML-DSA-65 verifier.

Run: python3 exact_rounds_toy.py        (about two minutes)
All parties and the coordinator follow the protocol. All steps after the message run on real points, seeds, pads, keys, blinds and locks, on all seeds and with no packing.
Key generation and batches are ideal: their circuits run on values, and their outputs are dealt.
After a run the judge takes each sum of a lock as a key, also where the lock fails, and compares what then opens with the true Tops, marks and low parts.
"""
import sys
from collections import Counter

from _exact_rounds import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)

FORMS = (("four parties, f = 1, two eager of four, chain, Top rides", 4, 1, "", False, 4, {"no fold": True, "eager": 2, "chain": True, "ride": True}, (4, 5, 2)),
         ("four parties, f = 1, blocks of three, no chain", 4, 1, "", False, 3, {"no fold": True}, (5, 5, 3)),
         ("three parties, f = 1, blocks of three, a short check", 3, 1, "w", False, 3, {}, (8, 8, 4)),
         ("five parties, f = 2, a full turn, two eager of four, chain, Top rides", 5, 2, "wKF", True, 4, {"turned": True, "eager": 2, "chain": True, "ride": True}, (4, 5, 2)))
def forced(log, keep):
    """What each place shows if the sum of each lock serves as its key."""
    out = {}
    for r in log["sums"]:
        x, v = r.x, r.total
        for j in keep if not r.whole else ():
            if j in x.senders: v = plus(x.ring, v, stream(x.ring, x.n, x.g, x.name, j, [log["held"].get((n, j), out.get((n, j))) for n in x.needs]), None, -1)
        out[x.name] = v
    return out
def truth(g, a, gate, msg):
    """The true Top, marks on K and F, and low part."""
    t, ref = g.true[a], g.stock(a, msg); bad = (abs(ref.z) >= G1 - BETA).ravel()
    return {"top": bits(t.w1, 4).ravel(), "mark y": np.concatenate([t.Kmask.A.any(1) & bad[:768][t.Kmask.place], t.F.A.any(1) & bad[768:][t.F.place]]),
            "low": ((G2 - centre(g.mv(t.y) - G * t.w1.reshape(6, 256)) + times(ref.c, g.s2, Q)).ravel() + g.true[gate]) % Q}
def play(N, f, hot, turn, k, fix, count, runs=6, drop=()):
    """The number of runs that end as they must, and a tally."""
    fast, slow, miss = count
    g = Locked(N, f, 7 * N + k); ready, gates, free, again, tally, good = [], [], [], set(), Counter(), 0
    for n in range(runs):
        if len(ready) < 4 * k:
            a, b = g.batch(4 * k, 3, tuple(free), hot, turn); ready += a; gates += b; tally["carried"] += len(free); again |= set(a[:len(free)]); free = []
        msg, blocks = b"message %d" % n, tuple(tuple(ready[i * k:i * k + k]) for i in range(4))
        gate, S = gates.pop(), tuple(sorted(g.all[(n + i) % N] for i in range(f + 1)))
        out, log, r, o = g.sign(blocks, gate, msg, S=S, drop=drop, **fix)
        ref = [g.stock(a, msg) for b in blocks for a in b]; at = next((i for i, x in enumerate(ref) if x.why in ("sign", "hints")), None)
        if at is None or ref[at].why != "sign": tally["no signature"] += o is None; ok = o is None
        else:
            band = o is not None and ("band", o.a) in log; want = miss * (at // k) + (fast if at % k < fix.get("eager", 0) else slow) + band
            ok = o is not None and g.signature(o) == ref[at].sig and g.verify(g.signature(o), msg) and r == want; tally["signed"] += ok; tally["rounds"] += r
        used = [a for b in blocks for a in b if g.state(a) != {"ready"}]; tally["attempts"] += len(used); ready = [a for a in ready if a not in used]
        seen = forced(log, S); shows = lambda use, some: [a for a in some if (use, a) in seen and np.array_equal(seen[use, a], truth(g, a, gate, msg)[use])]
        kept = [a for a in used if g.state(g.true[a].K) == {"free"}]; free += [g.true[a].K for a in kept]; marked = shows("mark y", used)
        lows, tops = shows("low", used), shows("top", [a for b in blocks for a in b if a not in used])
        ok = ok and used == [a for b in blocks[:4 if at is None else at // k + 1] for a in b] and kept == [a for a in used if a not in marked] and len(lows) == (at is not None) and not tops
        tally["carried and run"] += len(again & set(used)); tally["parts freed"] += len(kept); tally["low parts"] += len(lows); good += bool(ok)
        tally["freed after their marks"] += len(set(kept) & set(marked)); tally["freed after their Top"] += len(tops); tally["second low parts"] += len(lows[1:])
    return good, Counter({x: int(v) for x, v in tally.items() if v})
total = Counter()
for name, *form in FORMS:
    good, tally = play(*form); total += tally
    say(name, good == 6 and tally["signed"] > 2 and tally["carried and run"], f"{good} of 6 runs end as they must; {dict(tally)}")
say("all forms", all(done), f"{total['signed']} signatures on {total['attempts']} attempts, each the standard's on the first attempt that passes, in the counted rounds; batches carry {total['carried']} parts, and runs take {total['carried and run']} of them; "
    f"each run with a pass opens one low part; the kept parts that are freed ({total['parts freed']}) are exactly those whose marks stayed shut, and no attempt that is freed has shown its Top")
for rule in ("wrap", "wire of wrap"):
    good, tally = play(*FORMS[1][1:], runs=2, drop=(rule,))
    say("  control", good < 2 and tally["freed after their marks"], f"with no {rule}, {tally['freed after their marks']} of {tally['parts freed']} freed parts have shown their marks, and {good} of 2 runs end as they must")
good, tally = play(*FORMS[0][1:], drop=("chain",))
say("  control", good < 6 and tally["freed after their Top"] and tally["second low parts"], f"with no links in the lists, {tally['freed after their Top']} freed attempts have shown their Top, {tally['second low parts']} second low parts open, and {good} of 6 runs end as they must")

g = Locked(3, 1, 2); atts, gates = g.batch(40, 40, (), "wKF", True); res = []
for a, gate in zip(atts, gates):      # a lower bound makes the count and Band decide often
    m = g.find(a, "sign", 99)
    if m is None: continue
    out, log, r, o = g.sign(((a,),), gate, m, omega=38, turned=True, eager=1); ref, band = g.stock(a, m, 38), ("band", a) in log
    res.append(((o is not None and g.signature(o) == ref.sig and r == 4 + band) if ref.why == "sign" else ("z", a) not in forced(log, g.all[:2]), ref.why, band))
say("the count, at a bound of 38 hints", all(x[0] for x in res) and any(x[2] for x in res) and len({x[1] for x in res}) == 2, f"{len(res)} passes of both norm tests end as they must: {dict(Counter(x[1] for x in res))}; Band ran {sum(x[2] for x in res)} times")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
