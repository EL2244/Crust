"""Copies, stops and panels in Yedoma in fewer rounds (proofs/exact-fewer-rounds.md, section 5 and the limits in section 6).

Run: python3 exact_rounds_limits.py        (under a minute)
The parties are those of exact_rounds_inputs.py. They take messages, and all steps after the message run on real points at full size. Batches and key generation are ideal.
Party 1 is corrupt beside the coordinator. A copy lies outside the model: the memory of one honest party is set back to an earlier state, and all rules stay on.
One check runs the base (proofs/yedoma.md, section 4) on the parties of exact_seeds_toy.py. Only the play on panels drops a rule. Plays draw nonces until the standard's pass ends as they need, and judges compare what the coordinator computes with the true key.
"""
import sys

from _exact_group import Group
from _exact_rounds_inputs import *

done, m, m2 = [], b"m", b"other"
def say(name, good, text): done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
def at(stage, **new):
    def change(b):
        if b.stage == stage: vars(b).update(new)
    return change
def told(t, a): return word(np.concatenate([t.told[k] for k in sorted(k for k in t.told if k[:2] == ("top", a))]).reshape(4, -1))
def chal(t, a): return sample_in_ball(challenge(t.mu, told(t, a)))
def divide(d, c): return centre(intt(ntt(d % Q) * np.array([pow(int(v), -1, Q) for v in ntt(c % Q)]) % Q))
def save(h): return copy.deepcopy(h.items), {g: Box(**vars(R) | dict(own=dict(R.own), sent=set(R.sent))) for g, R in h.runs.items() if R.closed}
def back(h, state): h.items, h.runs = copy.deepcopy(state[0]), dict(state[1])
def states(n, x): return [getattr(n.h[j].items.get(x), "state", "gone") for j in n.h if j not in n.C]


def again(copied, first="sign", S=(1, 2), N=4, f=1, C=(1,), keep=(1, 2), **c):
    """A true run, then the same message to the cheaters and one more party, with a false reply to Top. Gives what the coordinator then holds: the second Low and Release, s1 and s2."""
    n = Rig(1).group(N, f, C, nS=f + 1, **c); a, gate, _ = n.pool(m, first); j = copied or keep[-1]; state = save(n.h[j])
    t = Talk(n, ((a,),), gate, m, S=keep).until().close()
    if copied: back(n.h[j], state)
    u = Talk(n, ((a,),), gate, m, S=S, to=(*C, j)); u.fix = dict(t.held)
    def lie(b):
        if b.stage == "top": b.vals["top", a] = np.zeros(6144, np.uint8)
        if b.stage == "three": b.then = ("pick", (0, 0))
        if b.stage in ("three", "low"): b.vals["low", a] = np.full(1536, G2)
    u.until(change=lie); key, out = n.key(), []
    if ("low", a) in u.log and (u.log["low", a] == n.low(a, gate, chal(u, a), told(u, a))).all(): out.append("Low")
    if u.z(a) is not None and (u.z(a) == n.true[a]["y"] + centre(times(chal(u, a), key.s1, Q))).all(): out.append("Release")
    if t.z(a) is not None and u.z(a) is not None and (divide(t.z(a) - u.z(a), chal(t, a) - chal(u, a)) == key.s1).all(): out.append("s1")
    if ("low", a) in t.log and ("low", a) in u.log:
        d = t.log["low", a] - u.log["low", a] + (told(t, a) - told(u, a)) * pow(16, -1, Q)
        if (divide(d.reshape(6, 256), chal(t, a) - chal(u, a)) == key.s2).all(): out.append("s2")
    return out
got = [again(2, E=1), again(2), again(3, S=(1, 2, 3), N=5, f=2, C=(1, 2), keep=(1, 2, 3), E=1, turn=2, hot="wKF")]
say("a keeper that is set back", got == [["Low", "Release", "s1", "s2"]] * 3, "after one true run, on one approved message, it sends Low and Release on a second challenge, and the two pairs give s1 and s2 (eager and lazy among four; among five beside two cheaters)")
say("  control", not again(None, E=1), "with no copy the keeper has erased the attempt, and nothing opens")
say("  control", not again(3, E=1) and not again(3, S=(1, 3), E=1), "a copy of a party that was no keeper opens nothing, as a helper or as a keeper of the second request")
say("  control", not again(2, "low", E=1) and not again(2, "z", E=1), "after a run on an attempt that fails, the key of lock 1 in K has not shown, and nothing opens")
def base(*copied):
    """The base among four, after a release: a second approved message goes to all, and the marks are told as 0. Gives where party 2 ends, and whether two responses give s1."""
    g = Group(4, 1, 5); atts, (gate,) = g.batch(12, 1); a, x, y = next(t for a in atts for t in [(a, g.find(a, "sign"), g.find(a, "sign", start=50))] if all(t))
    for j in (1, 2): g.keys.mem[j]["approved"] |= {x, y}
    state = {j: g.snapshot(j) for j in (1, *copied)}; one = g.run(a, gate, x, S=(1, 2))[0][2]
    two = g.run(a, gate, y, S=(1, 2), mem=state, move=lambda told, log: told.update({k: 0 * v for k, v in told.items() if k[0] == "mark"}))[0][2]
    return (two, False) if isinstance(two, str) else ("release", (divide(one.z - two.z, one.c - two.c) == g.s1).all())
say("  the base", [base(2), base(2, 3), base(2, 3, 4)] == [("check 1", False)] * 2 + [("release", True)], "copies of one or two honest parties stop at the check before Low, and copies of all three give s1")


def part(copied, proof=True):
    """K is freed on a true refusal, serves an attempt in which its marks show, and is named in a further batch."""
    n = Rig(2).group(4, nS=2); a, gate, g2 = n.pool(m, lambda s: s.why == "low" and (abs(s.y[:3]) > G1 - 300).sum() == 1, edge=True); Kn = n.true[a]["K"]
    t = Talk(n, ((a,),), gate, m).until("three").close(); state = save(n.h[2]); t.prove(Kn, ("refused", a))
    (b,), _ = n.batch([Kn], 0, [(m2, lambda s: s.why == "z" and s.K and not s.F)]); u = Talk(n, ((b,),), g2, m2).until("three").close()
    bad = (abs(n.stock(b, m2).z[:3]) >= G1 - BETA).ravel(); place = n.true[Kn]["a", "K"].argmax(1) * 32 + n.true[Kn]["b", "K"].argmax(1)
    shown = np.array_equal(u.log["mark", b, "y"][:17], bad[place] & n.true[b]["A", "K"].any(1)) and bad.any()
    if copied: back(n.h[2], state)
    if proof:
        t.prove(Kn, ("refused", a))
    return shown, n.first([Kn], 0).out is not None
def ride(copied):
    """An attempt rides behind a pass and is freed, rides behind a refusal so that its Top opens, and is named for another message."""
    n = Rig(3).group(4, nS=2, E=1, chain=True, ride=True); a, x, b, gate, g2, g3 = n.pool(m, "sign", "low", "sign", gates=3); lock = ("lock 1", a, "K")
    t = Talk(n, ((a,), (b,)), gate, m).until().close(); state = save(n.h[2]); t.prove(b, lock)
    u = Talk(n, ((x,), (b,)), g2, m).until("three").close(); shown = np.array_equal(u.log.get(("top", b)), n.true[b]["w1", "w"])
    if copied: back(n.h[2], state)
    t.prove(b, lock); other = next(y for y in (b"n%d" % i for i in range(999)) if n.stock(b, y).why == "sign")
    return shown, bool(Talk(n, ((b,),), g3, other).until().signature())
say("a copied keeper frees items twice", part(True) == ride(True) == (True, True), "one proof counts twice: a K whose marks have shown joins a further batch, and an attempt whose Top has opened signs another message")
say("  control", part(False) == part(True, False) == ride(False) == (True, False), "neither happens with no copy, and K stays shut if the copy is not shown the proof again")


def stop(stage):
    n = Rig(4).group(4, nS=2); a, b, d, gate, _ = n.pool(m, "sign", "low", "z"); Talk(n, ((a, b), (d,)), gate, m).until(stage).close()
    return [states(n, x) for x in (a, b, gate, n.true[a]["K"], n.true[b]["K"], d)]
say("a stop after round 2", stop("shift") == [["gone"] * 3] * 3 + [["waits", "free", "free"]] * 2 + [["ready"] * 3], "the block and the gate are erased, its kept parts wait at the honest keeper, and the next block stays ready")
say("  control", stop("top") == [["gone"] * 3] * 2 + [["free"] * 3] * 3 + [["ready"] * 3], "a stop after round 1 leaves the gate and the kept parts free")
def lone(**c):
    n = Rig(5).group(4, nS=2, **c); *atts, gate, _ = n.pool(m, *[None] * 6); t = Talk(n, tuple(zip(atts[::2], atts[1::2])), gate, m2, to=(1, 4), approve=False)
    t.until(change=at("three", then=("next",))).close()
    return [states(n, x) for x in (*atts, gate)]
say("one request to one honest party", lone() == [["ready", "ready", "gone"]] * 6 + [["free", "free", "gone"]], "with no approval a helper spends all three blocks of the request and the gate")
say("  control", lone(approval=True) == [["ready"] * 3] * 6 + [["free"] * 3], "with a round of approval it spends nothing")
class Spoils(Talk):
    def hear(t, sent):
        for y in (sent.get(1) or {}).get("places", ()) if t.error else ():
            if y["kind"] == "back" and y["name"][1] == 2 and "moved" not in y: y["val"], y["moved"] = y["val"] ^ np.uint64(1), True
        return super().hear(sent)
def false_proof(error):
    n = Rig(6).group(4, nS=2); a, gate, _ = n.pool(m, "low"); Spoils.error = error; t = Spoils(n, ((a,),), gate, m, lies=False).until("three").close(); t.prove(n.true[a]["K"], ("refused", a))
    return states(n, n.true[a]["K"])
say("a false proof from an honest coordinator", false_proof(True) == ["gone", "free", "free"], "the cheater adds an error to its message in the reverse lock toward the honest keeper, who then drops K")
say("  control", false_proof(False) == ["free"] * 3, "with no error the proof frees K")


def panels(*drop):
    """Three parties in the form of section 5. Each honest party gets a request of its own as a helper, and sends round 2 once."""
    n = Rig(7, drop).group(3, nS=2, form="three", panels=True, turn=2, hot="wKF"); got = {}
    for i, a in enumerate(n.pool(m, None, None, None, gates=0)):
        t, u = (Talk(n, ((a,),), None, x, S=S, to=to, approve=False, panel=(k - i) % 3).until("three") for x, S, to, k in ((m, (1, 3), (1, 2), 0), (m2, (1, 2), (1, 3), 2)))
        for k in range(3):
            if ("T", a, k) in t.log and ("T", a, k) in u.log:
                d = (t.log["T", a, k] - u.log["T", a, k] + (told(t, a) - told(u, a))[512 * k:512 * k + 512]) * pow(16, -1, Q)
                got |= {2 * k + l: x for l, x in enumerate(divide(d.reshape(2, 256), chal(t, a) - chal(u, a))) if (x == n.key().s2[2 * k + l]).all()}
    return len(got)
say("panels that read the request", panels("panels") == 6, "among three, three attempts give all six polynomials of s2, with no approval")
say("  control", panels() == 0, "with panels from the index of the attempt they give none")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
