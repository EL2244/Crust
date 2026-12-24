#!/usr/bin/env python3
"""Sessions of proofs/glaze-lasting-samples.md at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_samples_run.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; 12 to 25 minutes on one thread)

Random sets of 17 among 25 make coins from one dealt store, test them and prove their scores on samples, with 20 columns toward each of 16 verifiers.
_lasting_samples_full.py and _lasting_whole.py say what is dealt or cut. Controls go on from a copy of an honest session, and three parties judge them.
Six of them run again with the test that refused dropped, where the three must send the next message. The three lines before the last repeat three controls with their rules dropped.
"""
import itertools
import sys

import _lasting_samples as model
from _lasting_samples_full import *

below = lambda v, top: 0 <= min(v.flat) and max(v.flat) < top


class Tabled(Holder):
    """Tests of Tables 4 and 6 that the shared parties leave out, and c~ in the statement. A control names in off the rules that it drops."""
    off = ()

    def tag(s, j, h, *x):
        listed = [s.ys["top"] if j == s.i else s.tops[j]] if x[0] == 1 and "listed samples" not in s.off else []
        return Holder.tag(s, j, h, *x, *listed)

    @step("ct", "cm", "hand", "more")
    def toss1(s, ct, cm, hand, more):
        bits, count = 176 - CUT[s.f.Q], 3 + 10 * s.G
        s.need(counts=set(more) == set(s.S) and set(hand) == set(s.o) and all(len(more[j][1]) == s.f.m and len(x[0]) == count and x[1][0].shape == (COLS, -(-(s.f.m + count) // CHUNK)) for j, x in hand.items()))
        s.need(ranges=all(below(more[j][1], 1 << bits) and below(x[0], 1 << bits) and below(x[1][0], SHIFTS) for j, x in hand.items()))
        own = {} if "listed samples" in s.off else {s.i: (more[s.i][0], s.ys["top"])}
        return Holder.toss1.__wrapped__(s, ct, cm, hand, more | own)

    def public(s, j, link):
        st, name = Holder.public(s, j, link)
        return st, name if "c~" in s.off else flow(64, name, s.content[s.call["b"]][2][s.call["k"]])

    def formed(s, j, pub, y):
        s.need(ranges=all(below(v, 1 << 59) for v in (pub[0], pub[3], pub[5], y[0])) and below(y[1][0], SHIFTS) and below(y[2], P) and below(y[3], P), width_of_z=rel.in_width(pub[4]))
        return Holder.formed(s, j, pub, y)

    def verify(s, e, hand, target, field):
        s.need(ranges=all(below(x[0], s.f.Q) and below(x[1], s.f.Q) for x in hand.values()))
        return Holder.verify(s, e, hand, target, field)

    def accept(s, hand, more=()):
        s.need(ranges=all(below(x[0], s.f.Q) for x in hand.values()))
        return Holder.accept(s, hand, more)


whole.Signer = Tabled
w, tally = world("late 256", 5), Counter()
w[0].samples, w[0].trials = Samples(w[1]), []
while tally["signed"] < (int(sys.argv[1]) if sys.argv[1:] else 2) and tally["sessions"] < 8:
    y = honest(w, ("late", 19, 2, 2), tally)
    x = y if y.called is not None else None
ok = report(w, tally, 1) and not any(p.marks for p in x.p.values())
print("trials of the test of shortness, in the mean over %d proofs: %.2f" % (len(w[0].trials), np.mean(w[0].trials)))
sent, calls = {k: np.mean([p.sent[k] for p in x.p.values()]) for k in x.p[x.S[0]].sent}, round(x.p[x.S[0]].sent["check"] / model.check(T, 5)[0])
want = {"listed samples, handed samples": model.upload(T, 2, 5)[0], "early test": model.early(T)[0], "check": calls * model.check(T, 5)[0],
        "proof, listed": calls * (model.proof(557, 4)[0] + 59 * 25 / 8 + 294), "proof, handed": calls * 16 * model.proof(557, 4)[1]}
sent["listed samples, handed samples"] = sent.pop("listed samples") + sent.pop("handed samples")
print("bytes sent in the last session, with %d call: counted in the mean; by the count of the file:" % calls, ", ".join("%s %.0f; %.0f" % (k, sent[k], v) for k, v in want.items()))
ok &= all(abs(sent[k] / v - 1) < 0.01 for k, v in want.items())
judge, cheat, group = x.S[:3], x.S[-1], max(x.ready.p[x.S[0]].groups)


def play(marks=False, change=None, **lies):
    """The call on a copy. A pass, or another list of marks than the one named, counts as a success of the play."""
    y = x.ready.branch({k: functools.partial(f, lambda: y) for k, f in lies.items()}, judge)
    y.p[cheat].corrupt = True
    (change or (lambda y: None))(y)
    return y.call(x.called, group) or [y.p[h].marks for h in judge] != [{cheat} if marks else set()] * 3


def moved(tagged):
    def lie(y, got):
        new = {h: (bump(0, 1, x.f.Q)(m[0]), m[1]) for h, m in got[cheat].items()}
        return {**got, cheat: {h: (*m, y().p[cheat].tag(cheat, h, "check", y().p[cheat].ck, *m) if tagged else got[cheat][h][2]) for h, m in new.items()}}
    return lie


def score(y): y.o[x.called][cheat] = (y.o[x.called][cheat] - 2 * ROW.slack) % P
def lies_on(**k): return lambda y: setattr(y.p[cheat], "lie", k)


def other_leaf(y):
    p = y.p[cheat]
    p.dirs = p.dirs | {x.called: (-p.dirs[x.called][0], p.dirs[x.called][1])}
    p.leaf = p.leaf | {x.called: (p.leaf_of(x.called), p.leaf[x.called][1])}


def counter(y, got):
    got[x.S[5]]["hand"][judge[0]][1][0][3, 2] += 100
    return got


def marked(y): return any(y.p[h].marks for h in judge)


def shifted(projected):
    """One entry of the sum of samples moves by 9/8 of X_0. With projected it moves by a quarter of X_0, and the sum of projections moves with it and still fits its bits."""
    by, r = (x.f.r["X0"] // 4 if projected else x.f.r["X0"] * 9 // 8) >> x.f.t, x.f.r

    def move(z):
        z = z + obj(y.p[cheat].gm[:, 5]) * (by << x.f.t)
        assert max(abs(z)) < T << r["zbits"] - 1
        return z
    y = x.uploaded.branch({"ct": bump(5, by), **({"z": move} if projected else {})}, judge)
    return y.multiply()


def changed_counter():
    y = x.ready.branch({"proofs": functools.partial(counter, None)}, judge)
    return y.call(x.called, group) or marked(y)


def listed_sample(off=()):
    """The coordinator alone changes a listed sample of an honest party, in the reply to all. With the two rules dropped the session starts again, since its tags were made under them."""
    y = x.uploaded.branch({}, judge)
    if off:
        y = Called(w, x.S, x.task)
        for p in y.p.values():
            p.off = off
        y.upload()
        y = y.branch({}, judge)
    j, y.up = judge[1], {i: dict(m) for i, m in y.up.items()}
    y.up[j]["more"] = y.up[j]["more"][0], bump(0, 1 << 20)(y.up[j]["more"][1])
    return y.multiply() or marked(y)


def other_block():
    """A copy of the session up to Score on its second block, where the coordinator alone gives one party other cells and their c~ on all attempts. A further try stands for a further session."""
    y, h = x.saved.branch({}, judge), judge[0]
    y.cells = dict(y.cells)
    for p in y.p.values():
        p.nonces = dict(p.nonces)
    y.program()
    got = y.each("commit_block", b=1)
    cells = [{k: sum(m[k] for m in got.values()) + 1000 * e for k in got[h]} for e in (0, 1)]
    ctilde = [{k: whole._steer.steer(y.grp.steer, whole._mldsa.message_hash(y.grp.pk, b"", y.msg), (v * 4092 + len(y.S) * 2046) % q)[2] for k, v in c.items()} for c in cells]
    out = y.each("score", b=1, msg=y.msg, ctilde=lambda i: ctilde[i == h])
    y.o.update({k: {j: out[j][k] for j in y.S} for k in got[h]})
    y.cells.update({k: functools.partial(lambda k, i: cells[i == h][k], k) for k in got[h]})
    return y


def other_challenge(off=()):
    y = scored.branch({}, judge)
    for v in y.p.values():
        v.off = off
    return y.call(y.passing(1)[0], group) or marked(y)


def last_opening():
    """The coordinator moves the last opening of an attempt that lies outside the window into it, and calls this attempt."""
    y, true = x.saved.branch({}, judge), x.saved.branch({}, judge)
    true.program()
    k, lead = next(k for k in range(x.task[1]) if k not in true.passing(0)), y.p[y.S[0]]

    def sums(v):
        names = list(lead.wait)
        return bump(names.index((k, MASKS)), LEVEL + 9 - sum(y.o[k].values()) - v[names.index((k, MASKS))], P)(v) if (k, MASKS) in names else v
    y.lies["sums"] = sums
    return y.program() and y.call(k, group)


def dropped(play, *rules):
    w[0].drop = set(rules)
    out = play()
    w[0].drop = set()
    return out


good = bool(x.ready.branch({}, judge).call(x.called, group))
print("ok  " if good else "FAIL", "a copy with no change answers", flush=True)
ok &= good
tries, scored = next((n, y) for n in itertools.count(1) for y in [other_block()] if y.passing(1))
print("with another c~ at one party on all attempts of a block, a sum lay in the window at try %d, in %d of 19 attempts" % (tries, len(scored.passing(1))), flush=True)
for n, (text, f, rules) in enumerate((
        ("a sum of samples shifted by more than X_0", lambda: shifted(False), ["K4"]),
        ("a shift by a quarter of X_0 with its true projection, which fits the bits of z", lambda: shifted(True), ["K3"]),
        ("a last opening that is moved into the window", last_opening, ["K9 class"]),
        ("a false difference at the call", lambda: play(eps=lambda y, v: bump(7, 1, P)(v)), ["K9 class"]),
        ("a moved claim under a valid tag marks its prover", lambda: play(True, check=moved(True)), ["column test"]),
        ("a moved claim under the old tag marks nobody", lambda: play(check=moved(False)), ["tag on opening"]),
        ("a score past the slack marks its prover", lambda: play(True, score), ["column test"]),
        ("a false high part of the cut marks its prover", lambda: play(True, lies_on(n1=lambda t: t + 1)), ["column test"]),
        ("samples of another direction mark nobody", lambda: play(False, other_leaf), ["path"]),
        ("a changed counter of an honest prover marks nobody", changed_counter, ["tag on the proof"]),
        ("a changed listed sample of an honest party marks nobody", listed_sample, ["tag on differences"]),
        ("another c~ at one party marks nobody", other_challenge, ["tag on the proof"]))):
    ok &= control(w, text, f, rules)
    if n in (0, 1, 2, 3, 6, 7):
        good = isinstance(dropped(f, *rules), dict)
        print("ok  " if good else "FAIL", "the same goes through with this test dropped", flush=True)
        ok &= good
for text, f in (("c~ in the statement", lambda: other_challenge(["c~"])), ("the tag on listed samples and the own place", lambda: listed_sample(["listed samples"])),
                ("the tag on the proof", lambda: dropped(changed_counter, "tag on the proof"))):
    before = len(w[0].refused)
    good = f() is True and {r for _, _, r in w[0].refused[before:]} == {"column test"}
    print("ok  " if good else "FAIL", "the same play with %s dropped has honest provers marked" % text, flush=True)
    ok &= good
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
