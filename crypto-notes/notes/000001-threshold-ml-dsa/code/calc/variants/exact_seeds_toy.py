"""The exact signer on seeds at full size (proofs/yedoma.md), for OpenSSL's ML-DSA-65 verifier.

Run: python3 exact_seeds_toy.py        (a few minutes)
All steps after the message run on real points, seeds, pads, folds and Verdict, in GF(32), F_q and F_1021 with their check fields.
Key generation and batches run their circuits on values (leaders; largest numbers, zeros and second names among the inputs), and deal the outputs.
"""
import sys
from collections import Counter

from _exact_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
END, other = {"mark w": "low", "mark KF": "z", "count": "hints"}, []

say("the check field", field(), "x^26 - x - 9 is irreducible modulo 1,021")
for N, f, flat, sizes in ((3, 1, False, (24, 24, 24)), (5, 2, False, (16, 16)), (4, 1, True, (16, 16))):
    g = Group(N, f, 10 * N + f); name = f"{f + 1} of {N} approve, all online" + ", no folds" * flat
    say(f"key, {N} holders", g.same and np.bincount(g.s2.ravel() + 4).min() > 120, "both sharings hold the same integers; counts of s2 on -4 .. 4: " + str(np.bincount(g.s2.ravel() + 4).tolist()))
    tally, agree, free, carried, band, gates, good = Counter(), 0, [], 0, 0, [], 0
    for size in sizes:
        atts, more = g.batch(size, size // 2, tuple(free)); gates += more; carried += len(free)
        for i, a in enumerate(atts):
            msg = b"message %d" % (sum(tally.values()) // 3); gate = next(x for x in gates if g.keys.mem[1][x].state == "free")
            out, log, _ = g.run(a, gate, msg, S=tuple(sorted(g.all[(i + k) % N] for k in range(f + 1))), flat=flat); ref = g.stock(a, msg)
            ends = {END.get(o, o) if isinstance(o, str) else "sign" for o in out.values()}; end = ends.pop() if len(ends) == 1 else "split"
            same = end == ref.why and (end != "sign" or g.signature(out[1]) == ref.sig)
            good += end == "sign" and g.verify(g.signature(out[1]), msg); agree += same; tally[end] += 1; band += ("band", 0) in log
            if end == "sign": other.append((g.verify(ref.sig, msg + b"!"), g.stock(a, msg + b"!").sig == ref.sig))
        free = [g.true[a].K for a in atts if g.keys.mem[1][g.true[a].K].state == "free"]
    n = sum(tally.values())
    say(name, agree == n and good == tally["sign"] > 0 and carried, f"{n} attempts, {carried} on a carried part: {dict(sorted(tally.items()))}; each ends as the standard's pass on its nonce; OpenSSL accepts {good}; Band ran {band} times")
    if N == 3: g3 = g
say("control", other and not np.any(other), f"on another message OpenSSL refuses each of these {len(other)} signatures, and none equals the standard's")

g = g3
atts, gates = g.batch(48, 48); res = []
for a, gate in zip(atts, gates):      # a lower bound makes the count and Band decide often
    m = g.find(a, "sign", 99)
    if m is None: continue
    out, log, _ = g.run(a, gate, m, omega=38); ref = g.stock(a, m, 38)
    res.append((ref.why == END.get(out[1], out[1]) if isinstance(out[1], str) else ref.why == "sign" and (out[1].z == ref.z).all(), ref.why, ("band", 0) in log))
say("the count, at a bound of 38 hints", all(x[0] for x in res) and any(x[2] for x in res) and len({x[1] for x in res}) == 2, f"{len(res)} passes of both norm tests end as they must: {dict(Counter(x[1] for x in res))}; Band ran {sum(x[2] for x in res)} times")

def plant(x):      # attempt 0 holds the lone point, attempt 1 has 27 near places that all pass, attempt 2 has 26
    x = x.reshape(-1, 1536).copy(); x[:3] = 16 * 200000 + 3; x[0, 5] = Q - 1; x[1, 7:1536:57] = 16 * 500; x[2, 7:1480:57] = 16 * 500
    return x.ravel()
atts, gates = g.batch(3, 1, plant=plant); marks = [g.run(a, gates[0], b"planted", rounds=5)[1]["mark", "w"] for a in atts]
say("planted values of x", g.true[atts[0]].w1[5] == 15 and marks[0].sum() == 1 and marks[1].tolist() == [1] + [0] * 25 and not marks[2].any(), "the lone point has high bits 15 and a mark, 27 near places give one mark in the first slot, and 26 give none")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
