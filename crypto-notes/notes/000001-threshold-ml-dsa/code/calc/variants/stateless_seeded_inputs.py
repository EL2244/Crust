"""The stateless signer on checked seeds, on messages (proofs/stateless-seeded.md, Tables A to C).

Run:  python3 stateless_seeded_inputs.py   (about eight minutes)

Seven parties, two corrupt, five seeds. Part 1 signs at full size, and a stock verifier judges. Part 2 runs the same code on two coefficients and a field of degree 2. It plays moves of a lying
coordinator beside two cheaters. Each must fail under all rules and work with the rules of its row dropped. Part 3 lists the drops for which no play was found, or none is written. SHAKE256 stands for all hashes.
"""
import sys

from _seeded_last import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def full():
    n, good, changed, same, tried = World(0, full=True).born(yes=()), 0, 0, 0, 0
    for k in range(4):
        ctx, msg = b"context"[:3 * k], b"message %d" % k
        [x.approve(n.key["kid"], ctx, msg) for x in n.P.values()]
        sig, a, runs = sign(n, msg, ctx)
        good, changed, tried = good + n.valid(msg, sig, ctx), changed + n.valid(msg + b"!", sig, ctx), tried + a + 1
        [x.restart() for x in n.P.values()]
        r = Run(n, msg, a, ctx)      # the last attempt once more, on another history
        r.rej = runs[-1].rej
        c = n.P[6]
        lift = lambda j: np.append(zeros(c.rows(0)) + 1, zeros(n.p.e)) * lag((7, 1, 2), j)[2] % Q
        c.lie = {(0, "mask"): lift}
        give = lambda j, b: dict(b, corr={**b["corr"], 6: ([], 0, dict(mask=lift(2)))}) if j == 2 else b
        same += r.end({1: dict(deliver=give)}) == sig and not np.array_equal(r.vals[2], runs[-1].vals[2])
        c.lie = {}
        [x.restart() for x in n.P.values()]
    check("full size: the stock verifier accepts %d of 4 signatures, after %d attempts" % (good, tried), good == 4)
    check("control: it accepts %d of them on another message" % changed, changed == 0)
    check("after a restart of all, and a second dealing of a cheater, the same signature: %d of 4" % same, same == 4)


def calm(n): return n.valid(M, sign(n.born(), lead=Party(n, "coordinator"))[0]) and not n.refused
def lost(n): return n.valid(M, sig := sign(n.born())[0]) and sig == sign(n, forget=0.2)[0] and not n.refused


def blank(n): return n.valid(M, sign(n.born(), forget=1)[0]) and not n.refused      # no memory at all, and no tags behind a cookie


def told(n):
    """Attempts run from the last to the first, and transcripts or states stand for the cookies."""
    sig, a, _ = passing(n.born())
    [x.restart() for x in n.P.values()]
    runs = {b: Run(n, a=b) for b in range(a + 2, -1, -1)}
    [r.to(32) for r in runs.values()]
    runs[a].rej = {j: {b: dict(start=None, rounds=runs[b].back[j], cookie=None) if j % 2 else dict(start=runs[b].known[j][1], rounds=runs[b].back[j][31:], cookie=None) for b in range(a)} for j in ALL}
    runs[a].long = {j: {b: dict(start=None, rounds=runs[b].back[j], cookie=runs[b].cook[32][j]) for b in range(a)} for j in ALL}
    ok = runs[a].end() == sig
    [x.restart() for x in n.P.values()]
    return ok and runs[a].end() == sig and not n.refused


def void(n):
    """With no spare slot, a first attempt that the circuit voids on true values."""
    n.p = Size(False, 0)
    n.born(yes=[b"%d" % t for t in range(3000)])
    for t in range(3000):
        c = dict(n.P[1].disk[n.key["kid"]][0], seeds=n.key["seeds"], ver=G("ver", ONE, COVER), mu=n.p.mu(n.p.pk(n.key["rho"], n.key["t"]), b"", b"%d" % t))
        a = sum(n.P[1].fixed(c, 0).values()) % Q
        if ((a[:23 * n.p.ns] < HALF).reshape(-1, 23) @ (1 << np.arange(23)) >= Q).any():
            sig, _, runs = sign(n, b"%d" % t)
            return runs[0].at == 13 and n.valid(b"%d" % t, sig) and not n.refused


def planted(n, trits):
    """Four inputs of the first attempt are zero, so squares or cubes leave too few values."""
    n.plant = 1 - np.isin(np.arange(n.p.inputs), n.p.bits * trits + np.arange(4))
    sig, _, runs = sign(n.born())
    return runs[0].at == 7 + 3 * trits and n.valid(M, sig) and not n.refused


def two(f, *a): return [lambda n: f(n, *a)] * 2


K, S2 = "the key", "a second signature"
TABLE = [("dealer", "the link of the dealer: no signature comes", two(stalls, "stranger")), ("form kid", "the name is formed: the same", two(stalls, "first")),
         ("form kid, new kid", "with the refusal of a held name, against a late deal: the same", two(stalls, "late")),
         ("new kid", "the refusal of a held name, against a handing that comes again after the first rejection: none comes in this signing, and a new signing signs", two(stalls, "again")),
         ("kid dealer", "the name hashes the dealer: no signature comes", two(stalls, "first")), ("kid salt", "the name hashes the salt: a mask of a failed attempt opens", two(mixed)),
         ("own list", "blocks from the caller: " + K, two(seeds, "list")), ("blocks cover", "the blocks cover: " + K, two(seeds, "cover")), ("blocks size", "the size of a block: no signature comes", two(stalls, "size")),
         ("digest", "the digest of the store: " + K, two(wiped)), ("cookie kid, cookie key", "cookies name the record, under a key of the record: " + S2, two(again, "record")),
         ("approved", "an approval: a forgery", two(forged, "none")), ("approval kid", "it names the record: a forgery", two(forged, "kid")), ("context", "the length of a context: a forgery", two(forged, "context")),
         ("mu", "mu is formed: a forgery", two(forged, "mu")), ("version", "the own version: " + S2, two(again, "say")), ("attempt low", "no attempt below 0: " + S2, two(again, "low")),
         ("memory attempt", "a state under its attempt: " + S2, two(again, "memory")), ("memory attempt", "the same in a rejection: " + S2, two(again, "state")),
         ("memory kid", "a state under its record: " + K, two(crossed, "kid")), ("memory ver", "its version: " + K, two(crossed, "ver")), ("memory mu", "its message: " + K, two(crossed, "mu")), ("keep tested", "a state is kept after its tests: " + K, two(behind, "kept")), ("step", "the step is formed: " + K, two(moved, "skip")),
         ("cookie mac", "the tag of a cookie: " + K, two(behind, "mac")), ("cookie history", "its history: " + K, two(behind, "history")), ("cookie first", "it is tested before a round is read, against a refusal that names its test: " + K, two(named)), ("cookie first", "against a state that is kept behind it: " + K, two(behind, "behind")),
         ("cookie first, path ends", "with the end of a path, where the path ends before the step of the cookie: " + S2, two(falsely, "padded")), ("tests in turn", "all tests of a round come before the next round: " + K, two(named, False)), ("cookie step", "it ends at its step: " + K, two(behind, "step")),
         ("cookie corrections", "it stands for no correction: " + K, two(shifted, "any")), ("E again", "an old list of E is tested: " + K, two(challenge2, "again"))]
TABLE += [("label " + k, "labels read %s: %s" % (k, K), two(twice, h)) for k, h in (("ver", "code"), ("mu", "msg"))] + [("label attempt", "labels read the attempt: no signature comes", two(stalls, "label"))]
TABLE += [("V " + k, "the history reads %s: %s" % (k, K), two(twice, h)) for k, h in (("ver", "code"), ("kid", "salt"), ("mu", "msg"), ("attempt", "a"))]
TABLE += [("V values", "it reads announced values: " + K, two(moved, "kernel")), ("V headers", "it reads headers: " + K, two(shifted, "header")), ("V E", "it reads the points of E: " + K, two(challenge2, "cookie")),
          ("stream V", "streams read the history: " + K, two(twice, "a")), ("stream ends", "both ends in order: " + K, two(streams, "ends")), ("stream row", "the row: " + K, two(streams, "row")),
          ("stream role", "the role: values of the carry", two(streams, "kind")), ("receivers", "receivers are formed: the same", two(sets)), ("masking mask", "a masking polynomial: the same", two(second, "none", 25)),
          ("mask late", "masks follow their values: differences in the carry", two(early)), ("masking zero", "a masking zero: the zero of a check", two(second, "none", 3, "zero")),
          ("list whole", "a list is whole: " + K, two(lists, "whole")), ("order, matrix", "in order, with the matrix on numbers: " + K, two(lists, "order")), ("own H", "the own header: " + K, two(second, "own")),
          ("tags H", "tags on headers: " + K, two(second, "tags")), ("tag body", "a tag covers the item: " + K, two(second, "body")), ("tag V", "the history: " + K, two(second, "V")),
          ("tag ends", "both ends: values of the carry", two(second, "ends", 25)),
          ("correction due", "a correction is due: " + K, two(shifted, "absent")), ("entry hash", "its hash: " + K, two(shifted, "any")), ("entry whole", "it covers the masking polynomial: " + K, two(untested, lambda j: (), True)), ("entry whole", "it covers the masking zero: " + K, two(moved, "gamma")), ("entry place", "its place: " + K, two(shifted, "place")),
          ("own gamma", "a challenge for each dealer: " + K, two(second, "joint")), ("gamma header", "it reads the header: " + K, two(moved, "gamma")), ("theta headers", "theta reads all headers: " + K, two(moved, "theta")),
          ("groups, group size", "groups are formed, against small ones: " + K, two(pads, "small")), ("groups, pad group", "against two of full size, with pads that omit them: " + K, two(pads, "pair")),
          ("pad V", "pads read the history: " + K, two(pads, "V")), ("pad place", "the place: " + K, two(pads, "place")),
          ("range", "the range of D: " + K, two(challenge2, "range")), ("range", "the range of psi: " + S2, two(falsely, "range")),
          ("T fits", "the test of a dealing: " + K, two(untested, lambda j: ())), ("own T, tags T", "its own point and tags: " + K, two(untested, lambda j: ALL)),
          ("tags T, V points", "its tags, with points in the history: " + K, two(untested, None)),
          ("phase", "the values of a phase: " + K, two(moved, "phase")), ("gamma first", "gamma precedes the headers: " + K, two(replays, "headers")), ("zero late", "zeros follow the values: " + K, two(replays, "values")),
          ("zero", "a zero: " + K, two(replays, "none"))]
TABLE += [(r, "%s: %s" % (r, K), two(moved, h)) for r, h in (("Q fits", "Q"), ("Q zero", "none"), ("W fits", "W"), ("W zero", "zero"), ("check 1", "none"))]
TABLE += [(r.replace("Q", "C").replace("W", "C"), "%s: %s" % (r, S2), two(falsely, r)) for r in ("own Q", "tags Q", "own W", "tags W", "check 2", "check 3", "check 4", "check 6")]
TABLE += [("check 2", "check 2: the inputs for trits", two(cubes)), ("check 3", "check 3: a factor of each range test", two(tests_)), ("check 4", "check 4: differences of slots", two(slots_)),
          ("check 5", "check 5: " + K, two(challenge2, "D")), ("check 6", "check 6: a mask of a failed attempt opens", two(opened, "psi")), ("void checked", "a void waits for its check: " + S2, two(falsely, "void")),
          ("E fits", "E fits: " + K, two(challenge2, "E")), ("tags E", "tags on E: " + K, two(challenge2, "tags")), ("verdict", "the verdict is formed: a mask of a failed attempt opens", two(opened, "say"))]
TABLE += [(r, "%s: %s" % (r, S2), two(again, h)) for r, h in (("rejections", "none"), ("rejection mac", "mac"), ("rejection read", "transcript"), ("cookie fact", "fact"), ("cookie attempt", "attempt"), ("cookie mu", "mu"), ("cookie ver", "ver"))]
TABLE += [("verify", "the coordinator verifies: a triple that Verify refuses leaves, at a size where the bound on hints cannot bind", two(spoiled))]
IDLE = [("path ends", "the end of a path alone", two(falsely, "padded") + two(longer)), ("cookie kid", "the record in a cookie alone", two(again, "record")),
        ("cookie key", "a key for each record alone", two(again, "record")), ("attempt high", "the cap on attempts", two(again, "high")), ("label kid", "the record in labels", two(twice, "salt")),
        ("groups", "formed groups, among those of full size", two(pads, "pair")), ("pad group", "the group in a pad alone", two(pads, "pair")),
        ("order", "the order of a list alone", two(lists, "order")), ("matrix", "the matrix on numbers alone", two(lists, "order")), ("own T", "the own point of a test alone", two(untested, lambda j: ALL)), ("tags T", "its tags alone", two(untested, None)),
        ("V points", "points of tests and checks in the history", two(untested, None) + two(repointed)), ("own E", "the own point of E", two(challenge2, "own"))]
NONE = [(r, t + " (none is written)", []) for r, t in (("pad step", "the step in a pad"), ("tag step", "the step in a tag"), ("tag kind", "the kind in a tag"))]      # V changes in each round, and a round has one kind of list

full()
controls(check, TABLE, IDLE + NONE, [calm, calm, lost, lost, told, told, blank, void, lambda n: planted(n, 0), lambda n: planted(n, 1)], World)
print("rows %d, plays %d, idle rows %d, and %d named rules with no play" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(NONE)))
sys.exit(bool(bad))
