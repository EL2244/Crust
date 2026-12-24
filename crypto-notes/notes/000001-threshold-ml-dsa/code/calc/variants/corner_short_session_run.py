#!/usr/bin/env python3
"""Short sessions (proofs/glaze-samples-short.md) at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 corner_short_session_run.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about twenty minutes on two threads)

Random sets of 17 among 25 take nonces from a stock and run class A' on one dealt store, at a chain of 14 and a comb of 128 points. _lasting_levers_full.py says what is dealt or ideal.
Forms: the test in two rounds or in one, on two blocks of 20 coins, where block 2 opens on a word; the test in one round with early differences, on one block of 10 coins.
"""
import contextlib
import io
import sys
from multiprocessing import Pool

from _corner_short_full import *

FORMS = {"two rounds of test": (20, 2, 2, 0, 0, 9), "one round of test": (20, 2, 2, 1, 0, 8), "one round of test, early differences": (10, 1, 1, 1, 1, 7)}


def sign(x, b, tally):
    tally["attempts"] += x.task[1]
    tally["in the window"] += len(x.passing(b))
    for k in x.passing(b)[:1]:
        msg, before = x.lead.content[b][1], x.rounds
        z = x.call(k, b)
        x.path = x.ready + x.rounds - before
        tally["calls"] += 1
        sig = z and x.sign(k, list(z.values()))
        if sig:
            tally["signed"] += 1
            tally["signed on block 2"] += b == 1
            tally["verified"] += whole._mldsa.stock_verify(ps, keys.pk, b"", msg, sig)
            tally["forged"] += whole._mldsa.stock_verify(ps, keys.pk, b"", msg + b"x", sig)
            tally["signed with one response left out"] += bool(x.sign(k, list(z.values())[1:]))


def session(name, tally):
    x, before = Shorts(w, sorted(net.rng.choice(N, T, replace=False).tolist()), (name, *FORMS[name][:5])), len(net.refused)
    tally["sessions"] += 1
    ok = x.upload()
    x.uploaded = x.branch({})
    ok = ok and x.tested(net.rng.bytes(16))
    x.multiplied = x.branch({})
    ok = ok and x.carried()
    if ok:
        x.ready, x.path = x.rounds - 1, None      # the reply to the last openings comes with the call
        sign(x, 0, tally)
    if ok and x.task[2] > 1:
        got = x.opens(1)
        x.scored(1, net.rng.bytes(16))
        ok = x.finish(got)
        if ok:
            sign(x, 1, tally)
    if ok:
        tally["slots of products"] += 256 * len(x.lead.prods)
        tally["false slots"] += x.false
        tally["coins"] += len(x.lead.coins)
        tally["true coins"] += sum(a == b for a, b in map(x.coin, x.lead.coins))
        if x.path is not None:
            tally["paths of %d rounds" % x.path] += 1
    tally.update("refused at " + r for r in {r for _, _, r in net.refused[before:]})
    return x


def counted(x, name):
    f, (K, B, G, one, soon, path), o = x.f, FORMS[name], T - 1
    n, prods, last, slots = short.layout(CHAIN, POINTS, K * B, 4 * (K * B if soon else B), (6 * K * B if soon else 5 * G) * (NQ + 1))
    sent, (t, check) = {k: np.mean([p.sent[k] for p in x.p.values()]) for k in x.lead.sent}, lev.tests(T, G, 5, f.m, 1)
    calls, smp = sent.get("check", 0) / check, lev.sampled
    tests = smp.sample("Q", 2 * f.m) + 16.5 * f.m + o * (smp.sample("Q", 2 + 10 * G) + smp.counters("Q", 2 * f.m + 2 + 10 * G) + 33 + 128) if one else t[0] + f.m * f.r["zbits"] / 8
    seen = dict(samples=sent["samples"], tests=sent["listed samples"] + sent["handed samples"] + sent["early test"] + sent.get("projections", 0), products=sent["products"], openings=sent["openings"], sums=x.down["samples"])
    want = dict(samples=32 * n * (132 - f.t), tests=tests, products=32 * prods * (bt(T) - 43), openings=5.5 * (K * B * (NQ + 1 + soon * (6 * (NQ + 1) + 4)) + (not soon) * 5 * (G + calls * NQ)),
                sums=32 * (n * (132 - f.t) + last * 5 + (n - last) * 5 / T))
    print("layout: %d slots, %d samples, %d products; by the count %d, %d, %d" % (len(x.lead.place), x.lead.n // 256, len(x.lead.prods), slots, n, prods))
    print("bytes with %d calls, counted; by the count:" % round(calls), ", ".join("%s %.0f; %.0f" % (k, seen[k], v) for k, v in want.items()), flush=True)
    return all(abs(seen[k] / v - 1) < 0.01 for k, v in want.items()) and (len(x.lead.place), x.lead.n // 256, len(x.lead.prods)) == (slots, n, prods)


def into_window(y):
    """The last opening of coin 1 is moved into the window."""
    def sums(v):
        names = list(y.lead.wait)
        at = names.index((1, ("u",))) if (1, ("u",)) in names else None
        return v if at is None else bump(at, LEVEL + 9 - sum(y.o[1].values()) - v[at], P)(v)
    y.lies["sums"] = sums
    return y.carried() and y.call(1, 0)


def lying(y, name=None):
    """The opening under this name is false. The last opening of coin 1 stays as summed, and a party that does not judge moves its score into the window. With no other lie the call ends at the proofs, after Check."""
    told = []

    def sums(v):
        names = list(y.lead.wait)
        told.append(name in names)
        return bump(names.index(name), 1, P)(v) if told[-1] else v
    y.lies["sums"] = sums
    if not y.carried():
        return None
    if sum(told) != (name is not None):
        return True      # a name that is no opening fails the control
    move_score(y, 1, y.lead.known[1]["u",])
    return y.call(1, 0)


def ended(y, proved):
    """All parties refuse a square of block 2 at C7, before or after Prove on block 1. Then the call on the moved score goes on."""
    bad = next(a for a in range(2, 99) if not residue(a))
    y.lies["squares"] = lambda v: bump(0, (bad - 1) * v[0], P)(v)
    if not y.carried():
        return True
    move_score(y, 1, y.lead.known[1]["u",])
    if not proved:
        return y.opens(1) or y.call(1, 0)
    got = y.each("prove", k=1, group=0, scores=y.o[1], cells=y.cells[1])
    return not got or y.opens(1) or y.each("weigh_call", links={j: m["link"] for j, m in got.items()}, eps=sum(m["eps"] for m in got.values()) % P)


def rows(at, by): return lambda v: np.array([bump(3, by * (e == at))(r) for e, r in enumerate(v)], object)


def carry(x, judge, a, b):
    y = x.multiplied.branch({}, judge)
    e, cb = y.lead.product(("x", (1, a), (1, b)))[0], bt(T) - 43
    now = (2 * sum(m[0] for m in y.made.values()) + T + (1 << cb) >> cb + 1)[e][3]
    y.lies["cy"] = rows(e, 1 if now == 0 else -1)
    return lying(y)


def shifted(x, judge, cheat=False, moved=False):
    """The sum of samples moves by a long value. With cheat a party takes it out of its list, and with moved the coordinator does."""
    y = x.uploaded.branch(dict(ct=bump(5, 1 << 60)), judge)
    undo = lambda c: (c - (obj(y.p[y.S[-1]].gm[:, 5]) << 60 + y.f.t)) % y.f.Q
    if cheat:
        y.p[y.S[-1]].bend = undo
    if moved:
        y.lies["cs"] = lambda cs: {j: undo(c) if j == y.S[-1] else c for j, c in cs.items()}
    return y.tested()


def twice(y): return y.carried() and y.finish(y.opens(1)) and group_twice(y, ("u",))


def replayed(y):
    """On a ready pool one party gets Multiply again, with echoes of its partners on its present digest, and then Prove. The move works if the weights of a link change or Prove answers."""
    if not y.carried():
        return True
    p = y.lead
    old, got = list(p.lw[1]), {j: (m.rnd[0], m.secret, m.tag(j, p.i, "toss", 0, p.dg, m.rnd[0], m.secret)) for j, m in y.p.items()}
    p.multiply(hand=None, got=got, cs={j: y.p[j].c for j in p.o})
    move_score(y, 1, p.known[1]["u",])
    return list(p.lw[1]) != old or p.prove(k=1, group=0, scores=y.o[1], cells=y.cells[1])


def case(name):
    global net, disk, keys, w
    one, soon, path = FORMS[name][3:]
    cls, net = dict(lev.CLASSES[3], m=72 if one else 70), Net(12)
    net.nodes, net.theta, net.room, tally = {}, {}, {}, Counter()
    disk, keys = Disk(form(cls), net, T, N), Group(net.rng)
    net.samples, w = Samples(disk), (net, disk, keys)
    print(name)
    while tally["sessions"] < 2 or tally["signed"] < 2 and tally["sessions"] < 5:
        x = session(name, tally)
    ok = report(w, tally, 1) and not any(p.marks for p in x.p.values()) and {k for k, v in tally.items() if k.startswith("paths") and v} == {"paths of %d rounds" % path}
    ok &= counted(x, name)
    judge, again, head = x.S[:3], lambda: x.multiplied.branch({}, x.S[:3]), lambda e: ("m", "head", e)
    size = len(SRC_) + len(MASKS_[0])
    plays = [("a nonce that was spent", lambda: x.uploaded.branch({}).each("upload", S=x.S, task=x.task, nonces=x.kept), ["own nonce"]),
             ("a false last opening", lambda: into_window(again()), ["K9 class"]), ("a moved score and no other lie", lambda: lying(again()), ["proofs"]),
             ("a false wire, beside this score", lambda: lying(again(), (1, head("W"))), ["K9 class"])]
    if one:
        plays += [("a shifted sum of samples", lambda: shifted(x, judge), ["K3"]), ("the same, taken out of a cheater's list", lambda: shifted(x, judge, True), ["column test"]),
                  ("the same, taken out of an honest list", lambda: shifted(x, judge, moved=True), ["tag on opening"])]
    if soon:
        plays += [("a false difference, beside a moved score", lambda: lying(again(), ("d", 1, 5, 7)), ["K9 class"]), ("a false link, beside this score", lambda: lying(again(), ("l", 1, 2)), ["link sum"]),
                  ("a false spare sum, beside this score", lambda: lying(again(), ("c", 1, 0)), ["K9 class"])]
    else:
        plays += [("a false opening of a pair, beside a moved score", lambda: lying(x.multiplied.branch(dict(first=bump(size + len(SRC_) + 2, 1, P)), judge)), ["K9 class"]),
                  ("a false carry on a cross of masks, beside this score", lambda: carry(x, judge, head("X"), head("W")), ["K9 class"]),
                  ("a second Prove on a called group", lambda: twice(again()), ["group"]),
                  ("a call on block 1 after a refusal on block 2", lambda: ended(again(), False), ["C7", "ready"]), ("the same, with the refusal after Prove", lambda: ended(again(), True), ["C7", "ready"])]
    if one:
        plays += [("a second Multiply, and Prove after it", lambda: replayed(again()), ["order", "ready"])]
    return all([ok] + [control(w, text, play, rules) for text, play, rules in plays])


def told(name):
    with contextlib.redirect_stdout(io.StringIO()) as out:
        ok = case(name)
    return ok, out.getvalue()


if __name__ == "__main__":
    with Pool(2) as pool:
        got = pool.map(told, list(FORMS)[::-1], 1)[::-1]
    print("".join(text for _, text in got) + ("all checks and controls hold" if all(ok for ok, _ in got) else "FAILED"))
    sys.exit(0 if all(ok for ok, _ in got) else 1)
