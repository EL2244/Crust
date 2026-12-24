"""Nunatak beside second committees: machines take words and messages and make the tests of Table 10a in proofs/second-committees.md.

Run: python3 second_nunatak_inputs.py
Models: the machines of nunatak_refresh_inputs.py, with gate keys, approvals of moves, lists, jobs, the run digest, imports, relayed runs, words and the tests at a store.
The tests of the base stay in force, but where a row names one, and the test on other places also stands for the duty of the base on a second share. KEM, signatures, hashes, tags and the rounds of key generation after its run digest are ideal.
A judge counts approvals and exposed places as Theorem 10.2 does, and a play wins only inside this count. A place counts during its life, as in the model of proofs/adaptive-mobile.md,
so a read does not count for a key that an erased place has left, but in one line. Plays on loss lose one machine at most, and one of them also a false share.
Outside the random schedules the key is lost if the machines that are left hold no sharing together, and their state with all messages fixes no value of it. Values are linear forms over a small field:
a forgery is a released sum that, less its nonces, equals the challenge times the key, on a message with no word for the key, and the rank of the view decides whether the key shows.
Seven plays on words and memory, marked *, and three honest runs use hosts under (a) alone: the keys of a list last, and a generation or import makes no test of (n) or on noted orders.
These hosts keep a second share under one public key, which the specification bars as a duty of the caller. Two of the seven need the loss of one stored share that the host does not notice.
Three lines run the rows on words, memory and (n) with this duty kept.
Not modelled: orders of an owner, reports, coins of signatures, bytes of a description, the authentication of the store, the adder, the check and stock signatures.
"""
import sys
from functools import partial as P

from _second_nunatak_plays import *

NUMBERS, REPAIRS = (None, 0, 1, 2), [(v, a) for v in range(3) for a in others(v)]
clean = lambda K, m: m.done() and not K.false(m.hosts) and not K.early() and bool(K.fit()) and not K.net.fixes()
new = lambda net, m, v: fresh(net, m, v) if v is not None else None


def plain_move(net, v, job):
    K, hs = scene(net, job=job)
    m = Move(K, 1, v, new(net, K, v)).run().end()
    return clean(K, m) and all(len(h.disk["places"]) == 1 for h in m.hosts) and all(signs(m, r, "m%d" % r[0]) for r in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))


def chain(net, first):
    """Five moves. One number of each committee is read, and all machines start again between approval and run."""
    m, hs = scene(net)
    K, ok = m, True
    for o, v in enumerate((None, first, None, (first + 1) % 3, None)):
        m.hosts[(o + first) % 3].read()
        ok &= signs(m, (o % 3, (o + 1) % 3, (o + 2) % 3))
        m = Move(m, o + 1, v, new(net, m, v))
        [h.restart() for h in m.hosts]
        ok &= clean(K, m.run().end())
    return ok and signs(m)


def cut(net, point, i, v):
    """The power fails at one point. A retry or a further move ends."""
    K, hs = scene(net)
    to = new(net, K, v) or hs
    to[i].cut = point
    m = Move(K, 1, v, to)
    m.ok = m.ok or point == "take"
    m.run()
    [h.ask(at=a) for h, a in zip(to, m.at)] if m.ok else None
    m.end()
    if point == "take":
        return clean(K, m) and signs(m)
    [h.tick(now=100) for h in to]
    src = m if m.ok and all(h.named(m.sid) for h in to) else K
    n = Move(src, 2, v, new(net, src, v), deadline=200).run().end()
    return clean(K, n) and signs(n)


def retry(net, v):
    K, hs = scene(net)
    m = Move(K, 1, v, new(net, K, v)).run(1, 2)
    [h.restart() for h in m.hosts[:2]]
    return clean(K, m.run(2).end()) and signs(m)


def own_repair(net, v):
    """A first place that kept nothing is dropped, and its machine is the newcomer of its repair."""
    K, hs = scene(net, late=(v,))
    hs[v].drop(at=K.at[v])
    m = Move(K, 1, v, hs).run().end()
    return clean(K, m) and signs(m)


def beside(net, how):
    """A host under (a) alone holds a second share, and signs on words for the first."""
    K, hs = spec(net, ())
    Key(net, hs, at=K.first) if how == "key" else impostor(net, K, how, 1, hs[1])
    named = batch(K, (2, 0, 1))
    [hs[i].word(msg="m", **name(K, i)) for i in (0, 1)]
    return sign(K, (2, 0, 1), named, "m") and not K.forged("m") and not net.fixes()


honest = ([P(plain_move, v=v, job=j) for v in NUMBERS for j in ("generation", "import")] + [P(chain, first=v) for v in range(3)] + [P(retry, v=v) for v in NUMBERS] + [P(own_repair, v=v) for v in range(3)]
          + [P(cut, point=p, i=i, v=v) for p in ("birth", "take", "key", "share", "ack", "trigger") for i in range(3) for v in (None, 0, 2)] + [P(beside, how=h) for h in ("key", "import", "generation")])
below = ([P(refresh.cheat, c=c, v=v, lie=l) for c in range(3) for v in NUMBERS for l in (refresh.none, refresh.parts, refresh.false_hash)]
         + [P(refresh.cheat, c=c, v=v, lie=l) for v, c in REPAIRS for l in (refresh.piece, refresh.salt, refresh.low, refresh.stranger)]
         + [P(refresh.epochs, a=a, b=b) for a, b in ((0, 1), (1, 2), (2, 0))] + [P(refresh.repaired, v=v, a=a, **k) for v, a in REPAIRS for k in ({}, dict(then=refresh.alone(), shown=False), dict(then=refresh.stalled("new")))]
         + [P(refresh.foreign, v=v, how=h) for v in range(3) for h in ("birth", "run")] + [P(refresh.trigger, how=h) for h in ("twice", "false", "unstored", "order")]
         + [refresh.other_key, refresh.early, refresh.half_stored, refresh.mixed, refresh.older, refresh.outlives, refresh.source])
schedules = [P(schedule, seed=s) for s in range(600)]

both = lambda how: [P(pieces, how=how)] + [P(tester, how=how, v=v) for v in (None, 0, 2)]
ways = (blank, target, sent, own, again, asked, leaked)
gone = [P(left, how=h) for h in ("clock", "word", "birth", "start")]
false = [P(false_share, how=h) for h in ("newcomer", "import", "generation")] + [race, outlived]
words = [P(crossed, how=h) for h in ("import", "generation", "refused", "told")] + [sibling, retried, relayed]
strong = [
    ("word list", "the word names the list: a forgery, by a word for a share that the host refused", words[3:4]),
    ("word sid", "the word names sid: a forgery, by a word for another key of the list, or for a run that nobody kept (* for one)", [sibling, retried]),
    ("word list, word sid", "both: a forgery, by a word for a false share (* for two)", words[:3]),
    ("word list, word number", "list and number: a forgery, by a word for a relayed share*", [relayed]),
    ("keep clears", "a kept share ends what a lost one has left: a forgery*", [swapped]),
    ("own memory", "a memory for each share: the key, beside a false share or after its loss*", [P(memory, lost=x) for x in (False, True)]),
    ("own memory", "the same, with a batch of the old place after a refresh: the key", [carried]),
    ("gate fresh", "a gate key from fresh coins: the key, or its loss", both(leaked)),
    ("gate apart", "coins of its own: the key", [P(apart, v=v, a=a) for v, a in REPAIRS]),
    ("gate in digest", "gate keys in the run digest: the key", [P(split, how="two")]),
    ("gate formed", "a gate key signs only on taking a description: the key, or its loss", both(asked)),
    ("gate names h", "the hash of the target in the string: the same", both(again)),
    ("gate old", "the signature at an old place: the same", both(blank)),
    ("gate other", "not its own number: the same", both(own)),
    ("gate keys stored", "keys from the stored description of the source: the same", both(target)),
    ("gate keys stored, stored source", "this and the hash of the stored description: the same", both(sent)),
    ("gate signs", "a tag under a pair key in place of the signature: the key is lost", both(tagged)[1:]),
    ("gate signs, gate names h", "such a tag with no hash of the target: the key", both(again)[:1]),
    ("gate signs, gate number", "such a tag with no number: the key", both(mirror)[:1]),
    ("gate goes waiting", "the gate key goes with a place that has not stored: the key is lost", gone),
    ("gate goes stored", "the gate key goes in step 5: the key is lost", [retired]),
    ("n birth, n store", "no birth as newcomer beside a share, and the test in step 4: the key is lost", false[:1]),
    ("n alone", "no other place, in an import: the key is lost", false[1:2]),
    ("n alone, none noted", "no other place and no noted order, in a generation: the key is lost", false[2:3]),
    ("n alone, none noted, n store", "these and the test in step 4: the key is lost in a race", [race]),
    ("n trigger, none noted", "no trigger and no noted order: the key is lost", [outlived]),
    ("gate old", "control of the random schedules, with no test of the signature at an old place", schedules[:100]),
    ("gate both", "control of the random schedules, with no test at a newcomer that both survivors signed", schedules[:100]),
    ("n alone", "control of the random schedules, with false imports", schedules[:100]),
]
steps = [
    ("gate new", "the signatures at a newcomer", [P(newcomer, how="none")]),
    ("source hash", "the hash of the description that a newcomer is sent", [P(newcomer, how="source")]),
    ("gate both", "one signature for each survivor", [P(newcomer, how="twice")]),
    ("stored source", "the hash of the stored description", [ahead, outsider]),
    ("gate goes stored", "the gate key goes in step 5, for a late newcomer", [late]),
    ("job", "one job for a first place", [job]),
    ("newcomer mute, gate not v, n birth", "a newcomer signs nothing, not the number v, and no birth beside a share", [role]),
]
outside = [
    ("own pair", "the own gate key in a list", [P(split, how="all")]),
    ("own gate", "the own gate key in a description", [P(split, how="move")]),
    ("gate number", "the number in the string", [copied]),
    ("empty goes", "erasing a place with no share and no link key at a start", gone[3:]),
]
idle = outside + [
    ("word number", "the number in a word alone", words),
    ("gate signs", "the signature, for the key, if a tag reads the hash of the target and the number", [P(pieces, how=h) for h in (tagged, again, mirror)]),
    ("gate not v", "the test on the number v alone", [removed, role] + schedules[:100]),
    ("newcomer mute", "the rule that a newcomer signs nothing alone", [role] + schedules[:100]),
    ("n birth", "the test at a birth alone", false + [role] + schedules[:100]),
    ("n store", "the test in step 4 alone", false + schedules[:100]),
    ("n trigger", "the test on triggers alone", false + schedules[:100]),
    ("none noted", "the test on noted orders alone", false + schedules[:100]),
    ("n birth, n store, n alone, n trigger", "(n), for the key, a forgery or the gate",
     [p for how in ways for p in both(how)[:1]] + [P(newcomer, how=h) for h in ("none", "source", "twice")] + [ahead, outsider, late, job, role, words[2], words[3]] + [P(schedule, seed=s, loss=False) for s in range(200)]),
]

fails, ends, told = [], [], []
NEW = {"gate new", "source hash"}


class Variant(Land):
    """The tests at a store stay on in the plays marked *."""
    spec = property(lambda n: False, lambda n, v: None)


class Dutiful(Land):
    duty = True


class Lasting(Land):
    lasting = True


def marked(p):
    n = Land(0)
    p(n)
    return n.spec


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


print("honest runs %d, plays of the base %d, random schedules %d; rows %d, rows on a step of the proof %d, idle rows %d" % (len(honest), len(below), len(schedules), len(strong) - 3, len(steps), len(idle)))
controls(check, strong + [(r, "[a clean place joins with no agreement] " + t, p) for r, t, p in steps], idle, honest + [lambda n, p=p: not p(n) for p in below] + [lambda n, p=p: not p(n) and not ends.append(hasattr(n, "inside")) and not told.extend(r for _, _, r in n.refused if r in NEW) for p in schedules], Land)
print("random schedules that stayed inside the count to their end: %d of %d" % (sum(ends), len(ends)))
check("no schedule sends a newcomer a signature or a source that fails its test: these two tests refused in %d, and with them dropped %d of 100 won" % (len(told), x := sum(bool(p(Land(i, NEW))) for i, p in enumerate(schedules[:100]))), not told and not x)
check("hosts under (a) alone serve %d plays of the rows, %d on steps and %d honest runs" % (x := (sum(marked(p) for _, _, ps in strong[:-3] for p in ps), sum(marked(p) for _, _, ps in steps for p in ps), sum(map(marked, honest + below)))), x == (7, 0, 3))
alone, more = ([[bool(p(Variant(0, r.split(", ") + x))) for p in ps] for r, _, ps in strong[2:6]] for x in ([], ["n alone", "none noted"]))
check("on hosts of the variant, with the rules of the row dropped, both gives %s, and list and number, a kept share and memory give %s, or %s with the tests on other places and noted orders dropped too"
      % (alone[0], sum(alone[1:], []), sum(more[1:], [])), alone == [[True] * 3, [False], [False], [False] * 2] and more[1:] == [[True], [True], [True] * 2])
check("on hosts of the variant these plays fail under all rules", not any(p(Variant(0)) for _, _, ps in strong[2:6] for p in ps))
duty = [[bool(p(Dutiful(0, r.split(", ")))) for p in ps] for r, _, ps in strong[1:6]]
check("on hosts that keep no second share under one public key, with the rules of the row dropped, sid gives %s, both %s (each by a word for a refused share), list and number %s (the relayed share), a kept share %s and memory %s" % tuple(duty),
      duty == [[True] * 2, [True] * 3, [False], [True], [False, True]])
check("on these hosts the plays fail under all rules", not any(p(Dutiful(0)) for _, _, ps in strong[1:6] for p in ps))
duty = [bool(p(Dutiful(0, r.split(", ")))) for r, _, ps in strong[-8:-3] for p in ps]
check("on these hosts the five rows on (n) give %s" % duty, duty == [True, False, False, True, True])
check("with tags in place of signatures honest moves end well", all(plain_move(Land(0, ["gate signs"]), v, "generation") for v in NUMBERS))
check("with no test on other places, the test on noted orders still refuses a false generation", not false_share(n := Land(0, ["n alone"]), "generation") and any(r == "none noted" for _, _, r in n.refused))
for rules, text, plays in outside:
    nets = [Land(i, rules.split(", ")) for i in range(len(plays))]
    check("without %s the move works outside the count" % text, all(not p(n) and n.outside for p, n in zip(plays, nets)))
nets = [(p, Lasting(0, [r])) for r, ps in (("gate goes waiting", gone), ("gate goes stored", [retired, late])) for p in ps]
check("if a place counts for as long as its gate key is left, the %d plays on a gate key that stays lie outside the count" % len(nets), all(not p(n) and not n.keys[0].fit() for p, n in nets))
check("[limit] two births at the top order end batches and moves, under all rules", births(Land(0)))
check("[limit] a false share bars its machine as newcomer, under all rules", barred(Land(0)))
sys.exit(bool(fails))
