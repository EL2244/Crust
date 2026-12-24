#!/usr/bin/env python3
"""Sessions with the levers of proofs/glaze-lasting-levers.md at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_levers_run.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; eight to ten minutes on two threads)

Random sets of 17 among 25 make three blocks of 20 coins and three groups from one dealt store. Blocks 1 and 2 open after Multiply, and block 3 opens on a word, beside the call on block 2.
Each block that has an attempt in the window signs a message of its own. _lasting_levers_full.py says what is dealt or ideal. Controls go on from copies, and three parties judge them.
The shifted sum moves by a quarter of X_0, so that its true projection fits the bits of z. After the controls of a class most moves run again with the named tests dropped,
where the three must send the next message: product shares, or responses on an attempt that lay outside the window.
"""
import contextlib
import io
import sys
from multiprocessing import Pool

from _lasting_levers_full import *

K, B, G = 20, 3, 3


def sign(x, b, tally):
    tally["attempts"] += K
    tally["in the window"] += len(x.passing(b))
    for k in x.passing(b)[:1]:
        msg, z = x.lead.content[b][1], x.call(k, b)
        tally["calls"] += 1
        sig = z and x.sign(k, list(z.values()))
        if z and not sig:
            offset, w1, _, c = x.picks[k]
            total = whole._steer.centred((offset + sum(z.values())) % q)
            r = (whole._mldsa.mat_vec(keys.ahat, total, ZETAS) - whole._mldsa.times(c, keys.t1 << 13)) % q
            h = whole._mldsa.decompose(ps, r)[0] != w1
            print("a call on block %d missed the format: largest entry %d of %d, %d hints of %d, %d places that no hint mends" % (
                b + 1, abs(total).max(), ps.gamma1 - ps.beta, h.sum(), ps.omega, (whole._mldsa.use_hint(ps, h, r) != w1).sum()))
        if sig:
            tally["signed"] += 1
            tally["signed on block 3"] += b == 2
            tally["verified"] += whole._mldsa.stock_verify(ps, keys.pk, b"", msg, sig)
            tally["forged"] += whole._mldsa.stock_verify(ps, keys.pk, b"", msg + b"x", sig)
            tally["signed with one response left out"] += bool(x.sign(k, list(z.values())[1:]))


def session(name, tally):
    x, before = Levers(w, sorted(net.rng.choice(N, T, replace=False).tolist()), (name, K, B, G)), len(net.refused)
    tally["sessions"] += 1
    ok = x.upload()
    x.uploaded = x.branch({})
    ok = ok and x.tested(net.rng.bytes(16))
    x.multiplied = x.branch({})
    ok = ok and x.carried()
    if ok:
        x.first, x.two = x.rounds + 2, x.branch({})  # the reply to the last openings comes with the call
        sign(x, 0, tally)
        x.scored(1, net.rng.bytes(16))
        got = x.opens(2)
        sign(x, 1, tally)
        x.scored(2, net.rng.bytes(16))
        ok = x.finish(got)
    if ok:
        sign(x, 2, tally)
        tally["slots of products"] += 256 * len(x.lead.prods)
        tally["false slots"] += x.false
        tally["coins"] += K * B
        tally["true coins"] += sum(a == b for a, b in map(x.coin, x.lead.coins))
    tally.update("refused at " + r for r in {r for _, _, r in net.refused[before:]})
    return x


def counted(x):
    """The bytes that a party sent, in the mean, and those that it got for sums and carries, against the count of lasting_samples_levers.py."""
    f, (slots, c, prods, opened, openings) = x.f, lev.layout(SimpleNamespace(chain=CHAIN, comb=POINTS, k=K), B, G, True, True, 5)
    sent, (t, check) = {k: np.mean([p.sent[k] for p in x.p.values()]) for k in x.lead.sent}, lev.tests(T, G, 5, f.m, 1)
    calls, whole_ = sent.get("check", 0) / check, 256 * -(-B * (K + 4) // 256)
    seen = dict(samples=sent["samples"], tests=sent["listed samples"] + sent["handed samples"] + sent["early test"], tosses=sent["tosses"], projections=sent["projections"], products=sent["products"],
                openings=sent["openings"], sums=x.down["samples"], carries=x.down["carries"])
    want = dict(samples=32 * c * (132 - f.t), tests=t[0], tosses=192 + 32 * (T - 1), projections=f.m * f.r["zbits"] / 8, products=32 * prods * (bt(T) - 43),
                openings=5.5 * (opened + openings + calls * 5 * (SQ + MQ)), sums=(256 * c * (132 - f.t) + whole_ * 5 + (256 * c - whole_) * 5 / T) / 8, carries=32 * prods * 5 / T)
    print("layout: %d slots, %d samples, %d products; by the count %d, %d, %d; rounds if the first block signs %d, by the count %d" % (
        len(x.lead.place), x.lead.n // 256, len(x.lead.prods), slots, c, prods, x.first, 8 - 1 - f.hashed + 3 + 3))
    print("bytes with %d calls, counted; by the count:" % round(calls), ", ".join("%s %.0f; %.0f" % (k, seen[k], v) for k, v in want.items()), flush=True)
    return all(abs(seen[k] / v - 1) < 0.01 for k, v in want.items()) and (len(x.lead.place), x.lead.n // 256, len(x.lead.prods), x.first) == (slots, c, prods, 13 - f.hashed)


def into_window(y, k):
    def sums(v):
        names = list(y.lead.wait)
        if (k, MQ) not in names:
            return v
        at = names.index((k, MQ))
        assert not inside(v[at] + sum(y.o[k].values()))
        return bump(at, LEVEL + 9 - sum(y.o[k].values()) - v[at], P)(v)
    y.lies["sums"] = sums


def moved_score(y, k):
    """The last opening stays as summed, and a party that does not judge moves its score into the window. With no other lie the call ends at the proofs, after Check."""
    assert k not in y.passing(k // K)
    move_score(y, k, y.lead.known[k][MQ])
    return y.call(k, k // K)


def rows(at, by): return lambda v: np.array([bump(3, by * (e == at))(r) for e, r in enumerate(v)], object)


def early(x, judge, move=0, call=False, **lies):
    """A lie in the reply to Upload. With move, the sum of projections follows a shift of this size at one coefficient."""
    y = x.uploaded.branch(lies, judge)

    def follow(z):
        z = z + obj(y.lead.gm[:, move[0]]) * move[1]
        assert max(abs(z)) < T << x.f.r["zbits"] - 1
        return z
    y.lies.update({"z": follow} if move else {})
    got = y.tested(b"control" if call else None)
    return y.carried() and moved_score(y, 1) if got and call else got


def carry(x, judge, pair=None, by=1):
    y = x.multiplied.branch({}, judge)
    if pair:
        e, cb = y.lead.prods.index(pair), bt(T) - 43
        now = (2 * sum(m[0] for m in y.made.values()) + T + (1 << cb) >> cb + 1)[e][3]
        y.lies["cy"] = rows(e, by if by > 1 or now == 0 else -1)
    return y.carried() and moved_score(y, 1)


def later(x, judge, square=False, word=2, last=False):
    y, k = x.two.branch({"squares": (lambda v: bump(SQ + 2, 3 * v[SQ + 2], P)(v))} if square else {}, judge), 2 * K + 1
    y.scored(2, b"control")
    if last:
        into_window(y, k)
    return y.finish(y.opens(word)) and (y.call(k, 2) if last else moved_score(y, k))


def after(x, judge):
    """All parties refuse a word for a block that is open. Then block 2 is called on a moved score."""
    y = x.two.branch({}, judge)
    y.scored(1, b"control")
    return y.opens(1) or moved_score(y, K + 1)


def through(text, play, drop):
    net.drop = set(drop)
    went = isinstance(play(), dict)
    net.drop = set()
    print("ok  " if went else "FAIL", "%s goes through with these tests dropped: %s" % (text.split(",")[0], ", ".join(drop)), flush=True)
    return went


def case(name, drops=False):
    global net, disk, keys, w
    cls, net = lev.CLASSES[3 * (name != "A")], Net(11)
    net.nodes, net.theta, net.room, tally = {}, {}, {}, Counter()
    disk, keys = Disk(form(cls), net, T, N), Group(net.rng)
    net.samples, w = Samples(disk), (net, disk, keys)
    print("class %s, %s" % (name, "hashed projections" if cls["hashed"] else "hashed weights"))
    goal = "signed on block 3" if name == "A" else "signed"
    while tally["sessions"] < 2 + (name != "A") or not tally[goal] and tally["sessions"] < 3:
        x = session(name, tally)
    ok = report(w, tally, 1) and tally[goal] > 0 and not any(p.marks for p in x.p.values())
    ok &= counted(x)
    judge, mask, at, by = x.S[:3], x.lead.place["m", 1, 0] // 256, 256 * 2 + 3, cls["X0"] // 4 >> x.f.t
    plays = [("a shifted sum of samples", lambda: early(x, judge, ct=bump(5, by)), ["K4"]),
             ("the same with its true projection", lambda: early(x, judge, (5, by << x.f.t), ct=bump(5, by)), ["K3"]),
             ("a quotient past its range", lambda: early(x, judge, qu=rows(2, 1 << 40)), ["quotient"])]
    if name == "A":
        plays += [("a false quotient", lambda: early(x, judge, qu=rows(2, 1)), ["K4"]),
                  ("a moved score and no other lie", lambda: early(x, judge, call=True), ["proofs"]),
                  ("a false quotient with the projection moved back, beside this score", lambda: early(x, judge, (at, (1 << 132) - x.f.Q), True, qu=rows(2, 1)), ["K9 class"])]
    else:
        plays += [("a moved score and no other lie", lambda: carry(x, judge), ["proofs"]),
                  ("a false carry on a square, beside this score", lambda: carry(x, judge, (mask, mask)), ["K9 class"]),
                  ("a false carry on a cross, beside this score", lambda: carry(x, judge, (0, 1)), ["K9 class"]),
                  ("a carry past its range", lambda: carry(x, judge, (0, 1), 99), ["carries"]),
                  ("a false last opening in block 3", lambda: later(x, judge, last=True), ["K9 class"]),
                  ("a moved score in block 3 and no other lie", lambda: later(x, judge), ["proofs"]),
                  ("a false square in block 3, beside this score", lambda: later(x, judge, True), ["K9 class"]),
                  ("a word for a block that is open", lambda: later(x, judge, word=1), ["word"]),
                  ("a call on a ready block after this refusal", lambda: after(x, judge), ["word", "ready"]),
                  ("a call on block 3 before its word", lambda: (lambda y: (y.scored(2, b"control"), y.call(2 * K, 2))[1])(x.two.branch({}, judge)), ["ready"]),
                  ("a second Prove on a called group", lambda: group_twice(x.two.branch({}, judge), MQ), ["group"])]
    ok = all([ok] + [control(w, text, play, rules) for text, play, rules in plays])
    again = [(text, play, rules + ["proofs"] * ("beside this score" in text)) for text, play, rules in plays if drops and rules[0] in ("K3", "K4", "K9 class", "proofs", "group")]
    return all([ok] + [through(*y) for y in again])


def told(name):
    with contextlib.redirect_stdout(io.StringIO()) as out:
        ok = case(name, True)
    return ok, out.getvalue()


if __name__ == "__main__":
    with Pool(2) as pool:
        got = pool.map(told, ["A", "A'"])
    print("".join(text for _, text in got) + ("all checks and controls hold" if all(ok for ok, _ in got) else "FAILED"))
    sys.exit(0 if all(ok for ok, _ in got) else 1)
