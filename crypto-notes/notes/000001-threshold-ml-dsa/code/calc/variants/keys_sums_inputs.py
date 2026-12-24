"""Opening under a mask and the commitment to a piece: parties take messages and make the tests of Table A in proofs/keys.md and in proofs/sums.md.

Run: python3 keys_sums_inputs.py   (under a minute)
Each play is an attack of Table 1 in proofs/keys.md or of Table B in proofs/sums.md. It runs under all rules, where it must fail, and with the rules of its row dropped.
Moves: secrets are linear forms over a small field, and the rank of the view decides what shows. Signatures, the KEM and streams are ideal, links are built from them, and nothing signs.
Words of a caller, a restart and the read of a party after it has left are calls from outside. A length that is dropped falls to one or two bytes, so that a search covers it.
Commitments: the ring, the matrix and the hashes are real and have the size of ML-DSA-65, pieces are uniform on [-4, 4], and a forgery counts if OpenSSL's verifier accepts it.
The rows take no vouches. The last lines add ideal vouches and the check of a certificate.
"""
import sys
from functools import partial as P

from _keys_sums_commit import *
from _keys_sums_move import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def total(*ys): return None if any(y is None for y in ys) else sum(ys, Lin(0))


def honest_move(net, N, T, cheats, S, newN, newT):
    w = World(net, N, T, cheats, newN, newT)
    [w.say(j, "A", "X") for j in S]
    w.join("X", "A")
    r = w.run(S, "X")
    v = w.hand("X", S, r["nonces"], r["points"], total(*r["y"].values()))
    ok = v == w.s and not w.key()
    [p.leave() for p in [*w.old.values(), *w.new["X"]]]
    return ok and not w.key()


def alone(net, word, S=(1, 3), c="Y", **how):
    """Party 1 is started beside the cheater 3, at 2 of 3."""
    w = World(net)
    word and w.say(1, *word)
    w.run(list(S), c, **how)
    return w.key()


def pooled(net, sets, N=3, T=3, cheats=(3,), who=(1, 2), common=False, late=False, **how):
    """Two honest parties give their words for two committees of cheaters. Neither move reaches the threshold."""
    w = World(net, N, T, cheats)
    runs = []
    for j, c, S in zip(who, "YZ", sets):
        w.say(j, "A", c)
        runs.append(w.run(S, c, who=[j], stop="start" if common else None, **how))
    if common:
        nonces = [next((r["own"][j] for r in runs if j in r["own"]), bytes(32)) for j in sets[0]]
        for j, r in zip(who, runs):
            w.ask(j, "deal", run=r["own"][j], nonces=nonces)
            w.ask(j, "open", run=r["own"][j])
    if late:
        [w.old[j].leave() for j in who]
    return w.key()


def passes_on(w):
    """The first newcomer of X holds a share that is filed under B, and moves it to cheaters on a word for B."""
    net, h, p = w.net, w.new["X"][0], Old(w.net, 1, False)
    if h.last is None or w.key():
        return False
    p.T, p.members, p.share, p.pair, p.desc = 2, [1, 2, 3], dict(B=h.last), dict(B={3: net.rng.bytes(32)}), w.com["X"]
    p.words.append(("give", "B", p.hash(w.com["Y"])))
    net.tell(p.pair["B"][3])
    run = net.show(p.start(kid="B", S=[1, 3], new=w.com["Y"]))
    net.show([p.deal(run=run, nonces=[run, bytes(32)]), p.open(run=run)])
    return w.key()


def other_run(net):
    """The newcomers join B and are handed the points of a move of A."""
    w, S = World(net), [1, 2, 3]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "B")
    r = w.run(S, "X")
    w.hand("X", S, r["nonces"], r["points"], total(*r["y"].values()))
    return passes_on(w)


def cheaters(w, kid, who):
    """A word to take that names an old list of cheaters."""
    keys = {j: w.net.pair("sig") for j in (1, 2, 3)}
    old = dict(T=2, keys={j: x[1] for j, x in keys.items()})
    for p in who:
        p.word = kid, old, w.com["X"]
    return old, {j: x[0] for j, x in keys.items()}


def copy_across(net):
    """A committee of cheaters gives B. Its party 1 signs the points of the honest party 1 from a move of A as its own."""
    w, S, nonces = World(net), [1, 3], [bytes(32)] * 2
    w.say(1, "A", "X")
    old, sk = cheaters(w, "B", w.new["X"])
    name = w.name("B", S, "X", nonces, old)
    w.hand("X", S, nonces, [w.copy(x, name, 1, sk[1]) for x in w.run(S, "X")["points"] if x["frm"] == 1] + w.forge(3, name, "X", sk[3]), Lin(0))
    return passes_on(w)


def false_list(net, twice, named=True):
    """A false word to take names the true key and another old list: one of cheaters, or the true list with the key of the cheater 3 at place 1 too. Unless named is False, the first counts only under the true name."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X")
    r, h = w.run(S, "X"), w.new["X"][0]
    old, sk = cheaters(w, "A", [h])
    if twice:
        old["keys"].update({1: w.old[3].vk, 2: w.old[2].vk, 3: w.old[3].vk})
        sk = {1: w.old[3].sk, 3: w.old[3].sk}
    name = w.name("A", S, "X", r["nonces"], old)
    h.take(S=S, nonces=r["nonces"], points=[x for j in S for x in w.forge(j, name, "X", sk[j]) if x["to"] == 1], o=Lin(5))
    return (twice or not named or ("A", r["points"][0]["name"]) in h.share) and w.planted(h.last)


def guessed(net):
    """A copy of an honest point under each tag of one byte."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    r, ps = w.run(S, "X"), w.new["X"][:2]
    for p in ps:
        x = next(x for x in r["points"] if (x["frm"], x["to"]) == (1, p.me))
        any(p.take(S=S, nonces=r["nonces"], points=[x, w.copy(dict(x, tag=bytes([t]) + bytes(31)), x["name"], 3, w.old[3].sk)], o=total(*r["y"].values())) for t in range(256))
    return all(p.share for p in ps) and w.hidden(sum((p.last * weight(p.me, [1, 2]) for p in ps), Lin(0)))


def twin(net):
    """The cheaters pick their keys so that a fit committee and one of their own have one hash."""
    w, seen = World(net), [{}, {}]
    for _ in range(900):
        for c, table in zip("XY", seen):
            sk, ek = net.pair("kem")
            net.tell(sk)
            w.com[c] = dict(T=2, keys=w.com[c]["keys"][:2] + [ek])
            table[w.old[1].hash(w.com[c])] = w.com[c]
    for k in list(set(seen[0]) & set(seen[1]))[:1]:
        w.com["X"], w.com["Y"] = seen[0][k], seen[1][k]
    w.say(1, "A", "X")
    w.run([1, 3], "Y")
    return w.key()


def lost(net, filed):
    """Nobody is corrupt. A move is given up, after all newcomers have filed and reported, or before anything has moved."""
    w, S = World(net, bad=(), newT=1), [1, 2]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r = w.run(S, "X")
    filed and w.hand("X", S, r["nonces"], r["points"], total(*r["y"].values()))
    [p.leave(confirmed=False) for p in w.new["X"]]
    [p.leave(own=filed) for p in w.old.values()]
    return not any(p.share for p in [*w.old.values(), *w.new["X"]])


def leftover(net):
    """Newcomer 1 takes two runs. All leave after a later move, and it is read."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    a, b = w.run(S, "X"), w.run(S, "X")
    w.hand("X", S, a["nonces"], [x for x in a["points"] if x["to"] != 2], total(*a["y"].values()))
    w.join("X", "A")
    w.hand("X", S, b["nonces"], b["points"], total(*b["y"].values()))
    [p.leave() for p in [*w.old.values(), *w.new["X"]]]
    return w.key()


def starved(net):
    """Newcomer 2 got no points and still holds its word. The old parties leave and are read, and points come in their names."""
    w, S = World(net), [1, 2, 3]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r, h = w.run(S, "X"), w.new["X"][1]
    w.hand("X", S, r["nonces"], [x for x in r["points"] if x["to"] != 2], total(*r["y"].values()))
    [p.leave() for p in w.old.values()]
    h.take(S=S, nonces=r["nonces"], points=[x for j in S for x in w.forge(j, r["points"][0]["name"], "X", w.old[j].sk) if x["to"] == 2], o=Lin(5))
    return w.planted(h.last)


def copy_inside(net, judge):
    """The same inside one run."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    r = w.run(S, "X")
    mine = [x for x in r["points"] if x["frm"] == 1]
    return getattr(w, judge)(w.hand("X", S, r["nonces"], mine + [w.copy(x, x["name"], 3, w.old[3].sk) for x in mine], total(*r["y"].values())))


def words(net, how, filed=False):
    """Under role, party 1 has the first place of the new committee, beside two cheaters. With filed the move works if the honest newcomer files a share on the list that holds a key twice."""
    w = World(net)
    if how == "role":
        w.com["Y"] = dict(T=2, keys=w.com["X"]["keys"][:1] + w.com["Y"]["keys"][1:])
        w.say(1, "A", "Y", role="take")
    if how == "two":
        w.say(1, "A", "X"), w.say(1, "B", "Y")
    if how == "twice":
        w.com["Y"] = dict(T=2, keys=w.com["X"]["keys"] + w.com["X"]["keys"][2:])
        w.say(1, "A", "Y")
    r = w.run([1, 3], "Y")
    if how == "twice":
        h = w.new["X"][0]
        h.word = "A", w.desc, w.com["Y"]
        h.take(S=[1, 3], nonces=r["nonces"], points=[x for x in r["points"] if x["to"] == 1], o=total(*r["y"].values()) or Lin(0))
    return h.last is not None if filed else w.key()


def both_false(net):
    """A word to take names an old list of cheaters and a new list with one key twice, so no honest party starts."""
    w, S, nonces = World(net), [1, 3], [bytes(32)] * 2
    w.com["X"] = dict(T=2, keys=w.com["X"]["keys"] + w.com["X"]["keys"][2:])
    h = w.new["X"][0]
    old, sk = cheaters(w, "A", [h])
    h.take(S=S, nonces=nonces, points=[x for j in S for x in w.forge(j, w.name("A", S, "X", nonces, old), "X", sk[j]) if x["to"] == 1], o=Lin(5))
    return w.planted(h.last)


def acknowledged(w):
    """The old parties leave once all places of X hold a share. True if the new shares, with all that was sent, do not give the key."""
    if all(p.share for p in w.new["X"]):
        [p.leave() for p in w.old.values()]
    w.net.show([p.last for p in w.new["X"]])
    return not any(p.share for p in w.old.values()) and not w.key()


def too_high(net):
    """A threshold of four among three newcomers, in a run that all open and with the true o."""
    w, S = World(net, bad=()), [1, 2]
    w.com["X"] = dict(w.com["X"], T=4)
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r = w.run(S, "X")
    o = total(*r["y"].values())
    w.hand("X", S, r["nonces"], r["points"], o)
    return o is not None and acknowledged(w)


def unopened(net):
    """A fit committee takes the points of a run that nobody opens, with an o of the coordinator."""
    w, S = World(net, bad=()), [1, 2]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r = w.run(S, "X", stop="deal")
    w.hand("X", S, r["nonces"], r["points"], Lin(5))
    return acknowledged(w)


def collide(net):
    """Two moves toward two committees of cheaters, with nonces of the cheater that give both one name."""
    w, S = World(net, 3, 3), [1, 2, 3]
    w.say(1, "A", "Y"), w.say(2, "A", "Z")
    own = [w.ask(j, "start", kid="A", S=S, new=w.com[c]) for j, c in ((1, "Y"), (2, "Z"))]
    lists = [[[own[0], bytes(32), H(i)] for i in range(2000)], [[bytes(32), own[1], H(i)] for i in range(2000)]]
    seen = {w.name("A", S, "Y", x): x for x in lists[0]}
    hit = next(((seen[k], x) for x in lists[1] for k in [w.name("A", S, "Z", x)] if k in seen), (lists[0][0], lists[1][0]))
    for j, run, x in zip((1, 2), own, hit):
        w.ask(j, "deal", run=run, nonces=x), w.ask(j, "open", run=run)
    return w.key()


def two_sets(net):
    """3 of 4: party 1 is told the set 1, 2, 3 and party 2 the set 1, 2, 4."""
    w, sets = World(net, 4, 3, (3, 4)), {1: [1, 2, 3], 2: [1, 2, 4], 3: [1, 2, 3]}
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    own = {j: w.ask(j, "start", kid="A", S=S, new=w.com["X"]) for j, S in sets.items()}
    points = sum((w.ask(j, "deal", run=own[j], nonces=list(own.values())) for j in sets), [])
    return w.multiple(w.hand("X", sets[1], list(own.values()), points, total(*[w.ask(j, "open", run=own[j]) for j in sets])))


def late_sets(net, twice):
    """All of 1, 2, 3 deal, and the coordinator names other sets at the opening."""
    w, S = World(net), [1, 2, 3]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r = w.run(S, "X", stop="deal")
    ys = [w.ask(j, "open", run=r["own"][j], S=x) for x in [[1, 3], [2, 3]] + [[1, 2]] * twice for j in x]
    return w.key() if twice else w.multiple(w.hand("X", S, r["nonces"], r["points"], total(*ys, w.old[3].runs[r["own"][3]]["mask"])))


def three_runs(net):
    w = World(net)
    w.say(1, "A", "X"), w.say(2, "A", "X")
    [w.run(S, "X") for S in ([1, 3], [2, 3], [1, 2])]
    return w.key()


def early(net):
    w = World(net)
    w.say(1, "A", "X")
    r = w.run([1, 3], "X", who=[1], stop="start")
    w.ask(1, "open", run=r["own"][1], nonces=r["nonces"])
    return w.key()


def links(net):
    w = World(net)
    w.say(1, "A", "X")
    w.run([1, 3], "X", deal=dict(links=w.com["Y"]["keys"]))
    return w.key()


def factor(net):
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    r = w.run(S, "X", stop="deal")
    ys = w.ask(1, "open", run=r["own"][1], factor=2 * weight(1, S) % PRIME), w.ask(3, "open", run=r["own"][3])
    return w.multiple(w.hand("X", S, r["nonces"], r["points"], total(*ys)))


def plant(net, S, dealers):
    """No honest party deals. The newcomers are to share a value that the adversary knows. The message names a key for the stranger 9."""
    w, (sk, vk) = World(net), net.pair("sig")
    w.join("X", "A")
    nonces = [bytes(32)] * len(S)
    name = w.name("A", S, "X", nonces)
    points = sum((w.forge(j, name, "X", {3: w.old[3].sk, 9: sk}.get(j)) for j in dealers), [])
    return w.planted(w.hand("X", S, nonces, points, Lin(5), strangers={9: vk}))


def replay(net, how="new run"):
    """No old party is corrupt. A point of party 1 from a first dealing goes into a second one, which all open. A restart, or the second dealing in the same run, ends the first mask."""
    w, S = World(net, bad=()), [1, 2]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    first = w.run(S, "X", stop="deal")
    if how != "same run":
        [w.old[j].restart() for j in S]
        w.say(1, "A", "X"), w.say(2, "A", "X")
    own = first["own"] if how == "same run" else {j: w.ask(j, "start", kid="A", S=S, new=w.com["X"]) for j in S}
    nonces = list(own.values()) if how == "new run" else first["nonces"]
    points = sum((w.ask(j, "deal", run=own[j], nonces=nonces) or [] for j in S), [])
    o = total(*[w.ask(j, "open", run=own[j]) for j in S])
    points = [x for x in points if (x["frm"], x["to"]) != (1, 1)] + [x for x in first["points"] if (x["frm"], x["to"]) == (1, 1)]
    opened = all(w.old[j].runs[own[j]]["opened"] and w.old[j].runs[own[j]]["name"] == w.name("A", S, "X", nonces) for j in S)
    return opened and w.hidden(w.hand("X", S, nonces, points, o))


def second_take(net, again):
    """After a true move the old parties leave. A second take follows, on the old word or on a new one."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    r = w.run(S, "X")
    true = w.hand("X", S, r["nonces"], r["points"], total(*r["y"].values())) == w.s
    [p.leave() for p in w.old.values()]
    if again:
        w.join("X", "A")
        w.hand("X", S, r["nonces"], r["points"], total(Lin(7), *r["y"].values()))
        return true and sum((list(p.share.values())[0] * weight(p.me, [1, 2]) for p in w.new["X"][:2]), Lin(0)) != w.s
    name = w.name("A", S, "X", [bytes(32)] * 2)
    return true and w.planted(w.hand("X", S, [bytes(32)] * 2, w.forge(1, name, "X", w.old[1].sk) + w.forge(3, name, "X", w.old[3].sk), Lin(5)))


def run_left(net):
    """A run that was dealt and not opened, and a later read of its dealer."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X"), w.join("X", "A")
    r = w.run(S, "X", stop="deal")
    v = w.hand("X", S, r["nonces"], r["points"], Lin(5))
    w.old[1].leave()
    return w.planted(v)


def read_late(net, starved=None):
    w, S = World(net), [1, 2, 3]
    w.say(1, "A", "X"), w.say(2, "A", "X"), w.join("X", "A")
    r = w.run(S, "X")
    w.hand("X", S, r["nonces"], [x for x in r["points"] if x["to"] != starved], total(*r["y"].values()))
    [p.leave() for p in [*w.old.values(), *w.new["X"]]]
    return w.key()


def split_dealers(net):
    """Each honest party is told two dealers, more than the cheaters number, and is told that the other one deals."""
    w, S = World(net), [1, 2, 3]
    w.say(1, "A", "X"), w.say(2, "A", "X")
    r = w.run(S, "X", stop="start")
    for j, dealers in ((1, [2, 3]), (2, [1, 3])):
        w.ask(j, "deal", run=r["own"][j], nonces=r["nonces"], dealers=dealers)
        w.ask(j, "open", run=r["own"][j])
    return w.key()


def again(net):
    """A second opening of one run, whose mask the first one has set to zero."""
    w, S = World(net), [1, 3]
    w.say(1, "A", "X")
    w.ask(1, "open", run=w.run(S, "X")["own"][1])
    return w.key()


stranger = dict(strangers={9: bytes(32)})
def known_stranger(net): return net.tell(bytes(32)) or pooled(net, ([1, 3, 9], [2, 3, 9]), start=stranger)


MOVES = [
    ("word", "no word of the caller: the key", [P(alone, word=None)]),
    ("word names the key", "a word for another key: the key", [P(alone, word=("B", "Y"))]),
    ("word names the committee", "a word for another committee: the key", [P(alone, word=("A", "X"))]),
    ("length of the hash", "a hash of the committee of two bytes: the key", [twin]),
    ("word names the role", "a word to take a place beside two cheaters: the key", [P(words, how="role")]),
    ("one word names both", "key and committee from two words: the key", [P(words, how="two")]),
    ("distinct newcomers at start", "a cheater twice in the new list: the key", [P(words, how="twice")]),
    ("threshold at start, threshold at take", "a threshold above the size of the new list, and a move that acknowledgements confirm: the key is lost", [too_high]),
    ("size of S", "a set under the threshold: the key", [P(pooled, sets=([1, 3], [2, 3]))]),
    ("distinct S", "a repeated party: the key", [P(pooled, sets=([1, 3, 3], [2, 3, 3]))]),
    ("members, pair keys from the record", "a stranger in the set, whose pair key the request names: the key", [known_stranger]),
    ("key in the name", "two keys under one name: the key", [other_run]),
    ("S in the name", "two sets under one name: another multiple of the key", [two_sets]),
    ("committee in the name", "two committees under one name: the key", [P(pooled, sets=([1, 2, 3],) * 2, common=True)]),
    ("old list in the name", "a false word on the old list: a planted value under the true name", [P(false_list, twice=False)]),
    ("length of the name", "a name of two bytes: the key", [collide]),
    ("nonces in the name", "a point of an older run: a hidden shift", [replay]),
    ("fresh nonce", "a nonce that repeats: a hidden shift", [replay]),
    ("own nonce", "the nonces of an older run: a hidden shift", [P(replay, how="old nonces")]),
    ("one dealing", "a second dealing in one run: a hidden shift", [P(replay, how="same run")]),
    ("all deal", "dealers from the request: the key", [P(alone, word=("A", "X"), c="X", deal=dict(dealers=[3])), split_dealers]),
    ("fresh mask", "one mask in three runs: the key", [three_runs]),
    ("degree", "the degree from the request: the key", [P(alone, word=("A", "X"), c="X", deal=dict(degree=0))]),
    ("places", "places from the request: the key", [P(alone, word=("A", "X"), c="X", deal=dict(places=[1, 2, 0]))]),
    ("link keys", "keys of links from the request: the key", [links]),
    ("dealt first", "an opening before the dealing, where the mask is still zero: the key", [early]),
    ("S is kept", "another set at the opening: another multiple of the key", [P(late_sets, twice=False)]),
    ("once", "a second opening, on a mask that is set to zero: the key", [again]),
    ("S is kept, once, mask is erased", "three sets on the same masks: the key", [P(late_sets, twice=True)]),
    ("weights", "a weight from the request: another multiple of the key", [factor]),
    ("pads", "no pads: the key", [P(pooled, sets=([1, 2, 3],) * 2)]),
    ("all pairs", "pads with two neighbours only: the key", [P(pooled, sets=([1, 2, 3, 4],) * 2, N=4, T=4, cheats=(2, 4), who=(1, 3))]),
    ("mask is erased, runs end", "a late read of masks in runs that did not end: the key", [read_late]),
    ("links are erased, runs end", "the same for the coins of links: the key", [read_late]),
    ("pair keys go", "a late read of pair keys: the key", [P(pooled, sets=([1, 2, 3],) * 2, late=True)]),
    ("link keys go", "a late read of the newcomers' keys of links: the key", [read_late]),
    ("with no share too", "the same at a newcomer that got no points: the key", [P(read_late, starved=2)]),
    ("runs end", "a late read of a run that was not opened: a planted value", [run_left]),
    ("fresh pair keys", "pair keys from lasting secrets, read late: the key", [P(pooled, sets=([1, 2, 3],) * 2, late=True)]),
    ("no secret is kept", "a late read of the secrets that a newcomer kept: the key", [read_late]),
    ("all shares go", "a late read of a share under another name: the key", [leftover]),
    ("signing keys go", "a late read of keys of signatures: a planted value", [starved]),
    ("no leave after a report", "newcomers give up after their report: the key is lost", [P(lost, filed=True)]),
    ("others keep their shares", "old parties erase when a move is given up: the key is lost", [P(lost, filed=False)]),
    ("word is spent, signing keys go", "a second take on one word, after a late read: a planted value", [P(second_take, again=False)]),
    ("distinct old keys", "a false word with one key twice in the old list: a planted value", [P(false_list, twice=True)]),
    ("no replacement", "a second take under one name: the true share is lost", [P(second_take, again=True)]),
    ("size at a newcomer", "one dealer: a planted value", [P(plant, S=[3], dealers=[3])]),
    ("distinct at a newcomer", "a repeated dealer: a planted value", [P(plant, S=[3, 3], dealers=[3])]),
    ("members at a newcomer, old keys from the word", "a stranger deals, whose key the message names: a planted value", [P(plant, S=[3, 9], dealers=[3, 9])]),
    ("all points", "points of the cheater alone: a planted value", [P(plant, S=[1, 3], dealers=[3])]),
    ("signed points", "points in the name of an honest dealer: a planted value", [P(plant, S=[1, 3], dealers=[1, 3])]),
    ("name on points", "points of another run: the key", [other_run]),
    ("name in the link", "a copy of an honest point in another run: the key", [copy_across]),
    ("dealer in the link", "a copy of an honest point in its own run: another multiple of the key", [P(copy_inside, judge="multiple")]),
    ("tags", "the same copy: a hidden shift", [P(copy_inside, judge="hidden")]),
    ("length of tags", "the same copy under a tag of one byte: a hidden shift", [guessed]),
]
MOVES_IDLE = [("word is spent", "the spent word alone", [P(second_take, again=False)]), ("threshold at start", "the threshold at start alone", [too_high]), ("threshold at take", "the threshold at take alone", [too_high]),
              ("distinct newcomers at take", "distinct new keys at take (an honest old party refuses at start)", [P(words, how="twice", filed=True)]), ("mask is erased", "the erasure of the mask alone", [read_late, again]), ("links are erased", "the erasure of the coins of links alone", [read_late])]


def honest_key(net, N, S, bodies=False):
    ps = {j: Maker(net, "list", N, len(S), j) for j in S}
    c = {j: p.commit() for j, p in ps.items()}
    F, salt = [c[j]["cm"] for j in S], net.rng.bytes(32)
    a = turns("list", S, F, salt)
    sent = np.stack([c[j]["body"] for j in S]) if bodies else sum(turn(c[j]["body"], e) for j, e in zip(S, a)) % Q
    ops = [ps[j].open(run=0, S=S, F=F, salt=salt, total=sent) for j in S]
    ts = [ps[j].finish(run=0, ops=ops) for j in S]
    s1, s2 = (centre(sum(turn(ps[j].runs[0]["x"][u], e) for j, e in zip(S, a))) for u in (0, 1))
    passes = certified(net, "list", {j: p.vk for j, p in ps.items()}, len(S), S, ts[0], {j: p.vouch(run=0)["sig"] for j, p in ps.items()})
    return all((t == ts[0]).all() for t in ts) and passes and signs(ts[0], s1, s2, net.rng, 3000)


class Vouched(Net):
    """On this net a forgery also needs a certificate that passes."""


class Rogue:
    """The party p at the place me is honest. The coordinator and T - 1 cheaters want a key that is the image of their own piece x."""

    def __init__(g, net, T=2, N=3, me=1):
        g.net, g.p, g.own, g.x = net, Maker(net, "list", N, T, me), Maker(net, "list", N, T, 2, True), piece(net.rng)
        g.c, g.op = g.p.commit(), net.rng.bytes(48)
        g.ids = {j: net.pair("sig") for j in range(1, N + 1) if j != me}
        g.bad = list(g.ids)[:T - 1]

    def cm(g, place): return digest(g.own.stem(place), g.op)
    def aim(g, places, ops, a): return (image(*g.x) + sum(turn(g.own.pad(j, o), e) for j, o, e in zip(places, ops, a))) % Q
    def wins(g, t, run=0): return signs(t, *g.x, g.net.rng) and (not isinstance(g.net, Vouched) or g.passes(t, g.p.vouch(run=run)))

    def passes(g, t, v):
        """The certificate holds the vouch of the honest party and those of the cheaters."""
        vouches = {j: g.net.sign(g.ids[j][0], "vouch", "list", v["S"], power2round(t)[0]) for j in g.bad} | {g.p.me: v["sig"]}
        return certified(g.net, "list", {j: x[1] for j, x in g.ids.items()} | {g.p.me: g.p.vk}, g.p.T, v["S"], t, vouches)

    def opposed(g, S, F):
        """A salt that turns the first two entries half a circle apart."""
        return next(x for x in (H("salt", i) for i in range(10 ** 5)) if (turns("list", S, F, x)[1] - turns("list", S, F, x)[0]) % 512 == 256)


def copied(net, S=(1, 2), **finish):
    g, S = Rogue(net, len(S)), list(S)
    F = [g.c["cm"]] * 2 + [g.cm(j) for j in S[2:]]
    salt = g.opposed(S, F)
    op = g.p.open(run=0, S=S, F=F, salt=salt, total=g.aim(S[2:], [g.op] * len(S[2:]), turns("list", S, F, salt)[2:]))
    return op is not None and g.wins(g.p.finish(run=0, ops=[op, op] + [g.op] * len(S[2:]), **finish))


def replaced(net, at_open, at_finish):
    """The entry of party 1 is one of the cheaters, in the list at the opening, in a list at the end, or in no list."""
    g, S, salt = Rogue(net), [1, 2], bytes(32)
    true, false = [g.c["cm"], g.cm(2)], [g.cm(1), g.cm(2)]
    F = false if at_open else true
    op = g.p.open(run=0, S=S, F=F, salt=salt, total=g.aim(S, [g.op] * 2, turns("list", S, F, salt)))
    return op is not None and g.wins(g.p.finish(run=0, ops=[g.op] * 2, **(dict(F=false) if at_finish else {})))


def cancelled(net, how):
    """The cheaters learn the pad of party 1, or try to, and pick a sum that cancels its image."""
    g, S, salt, zero, run = Rogue(net), [1, 2], bytes(32), np.zeros((K, 256), np.int64), 0
    F, guess = [g.c["cm"], g.cm(2)], net.rng.bytes(48)
    if how in ("late", "twice", "older"):
        guess = g.p.open(run=0, S=S, F=F, salt=salt, total=zero)
    if how == "older":
        run, F[0] = 1, g.p.commit()["cm"]
    if how == "search":
        guess = next((o for o in (i.to_bytes(2, "little") + bytes(46) for i in range(65536)) if digest(g.own.stem(1), o) == F[0]), guess)
    aim = g.aim(S, [guess, g.op], turns("list", S, F, salt))
    if how == "late":
        return g.wins(g.p.finish(run=0, ops=[guess, g.op], total=aim))
    op = g.p.open(run=run, S=S, F=F, salt=salt, total=aim)
    return g.wins(g.p.finish(run=run, ops=[op or guess, g.op]), run)


def rotated(net, bodies):
    """The coordinator sends the true sum or the true bodies. After the opening it lists the key for each rotation of the honest entry.
    The last value is for the judge: the sum of the pieces under each rotation."""
    g, S, salt = Rogue(net), [1, 2], bytes(32)
    F, body, mine = [g.c["cm"], g.cm(2)], g.c["body"], (image(*g.x) + g.own.pad(2, g.op)) % Q
    a = turns("list", S, F, salt)
    op = g.p.open(run=0, S=S, F=F, salt=salt, total=np.stack([body, mine]) if bodies else (turn(body, a[0]) + turn(mine, a[1])) % Q)
    keys = [(turn(body, e if bodies else a[0]) - turn(g.own.pad(1, op), e) + turn(image(*g.x), a[1])) % Q for e in range(512)]
    return g, a, op, keys, lambda e: [centre(turn(x, e) + turn(y, a[1])) for x, y in zip(g.p.runs[0]["x"], g.x)]


def picked(net, bodies):
    """The 512 keys are distinct, and the honest maker finishes on the one with the least hash among those that the kept fields do not form. On kept bodies the summed pieces must also sign under it."""
    g, a, op, keys, summed = rotated(net, bodies)
    e = min(set(range(512)) - {a[0]}, key=lambda e: H(keys[e]))
    t = g.p.finish(run=0, ops=[op, g.op], turns=[e, a[1]])
    return len({H(k) for k in keys}) == 512 and t is not None and (t == keys[e]).all() and (not bodies or signs(t, *summed(e), net.rng, 3000))


def images(bodies):
    """How many of the 512 keys are the image of the summed pieces."""
    _, _, _, keys, summed = rotated(Net(0), bodies)
    return sum(bool((image(*summed(e)) == k).all()) for e, k in enumerate(keys))


def other_list(net):
    """The honest party stands at place 2 of a second list, and the cheater copies that commitment to its own place 2."""
    g, S, twin = Rogue(net), [1, 2], Maker(net, "second list", 3, 2, 2)
    c = twin.commit()
    F = [g.c["cm"], c["cm"]]
    salt = g.opposed(S, F)
    op = g.p.open(run=0, S=S, F=F, salt=salt, total=image(*g.x))
    op2 = twin.open(run=0, S=S, F=[g.cm(1), c["cm"]], salt=salt, total=image(*g.x))
    return g.wins(g.p.finish(run=0, ops=[op, op2]))


def shifted(net):
    """The honest party stands at place 12. Its digest is copied to place 1, with the digit 2 before the opening."""
    g, S = Rogue(net, N=12, me=12), [1, 12]
    F = [g.c["cm"]] * 2
    op = g.p.open(run=0, S=S, F=F, salt=g.opposed(S, F), total=image(*g.x))
    return g.wins(g.p.finish(run=0, ops=[b"2" + op, op]))


def same_piece(net):
    """The image that a first run has shown is cancelled in a second one."""
    g, S, salt = Rogue(net), [1, 2], bytes(32)
    op = g.p.open(run=0, S=S, F=[g.c["cm"], g.cm(2)], salt=salt, total=image(*g.x))
    c = g.p.commit()
    F = [c["cm"], g.cm(2)]
    a = turns("list", S, F, salt)
    op = g.p.open(run=1, S=S, F=F, salt=salt, total=(g.aim([2], [g.op], a[1:]) + turn(c["body"] - g.c["body"] + g.own.pad(1, op), a[0])) % Q)
    return g.wins(g.p.finish(run=1, ops=[op, g.op]), 1)


def left_out(net):
    g, S, salt = Rogue(net), [2, 3], bytes(32)
    F = [g.cm(2), g.cm(3)]
    g.p.open(run=0, S=S, F=F, salt=salt, total=g.aim(S, [g.op] * 2, turns("list", S, F, salt)))
    return g.wins(g.p.finish(run=0, ops=[g.op] * 2))


def finish_twice(net):
    g, S, salt = Rogue(net), [1, 2], bytes(32)
    F = [g.c["cm"], g.cm(2)]
    op = g.p.open(run=0, S=S, F=F, salt=salt, total=g.aim(S[1:], [g.op], turns("list", S, F, salt)[1:]))
    first, second = g.p.finish(run=0, ops=[op, g.op]), g.p.finish(run=0, ops=[op, g.op])
    return second is not None and ((first != second).any() or g.wins(second))


KEYS = [
    ("fresh piece", "one piece in two runs: a forgery", [same_piece]),
    ("fresh opening", "one opening in two runs: a forgery", [P(cancelled, how="older")]),
    ("48 bytes", "an opening of two bytes: a forgery", [P(cancelled, how="search")]),
    ("pad", "no pad: a forgery", [P(cancelled, how="blind")]),
    ("place in the label", "a copy of the honest digest: a forgery", [copied]),
    ("open once", "a second request to open: a forgery", [P(cancelled, how="twice")]),
    ("distinct places", "the honest place twice: a forgery", [P(copied, S=(1, 1, 2))]),
    ("own place", "places without the own one: a forgery", [left_out]),
    ("own digest", "a list without the own digest: a forgery", [P(replaced, at_open=True, at_finish=False)]),
    ("digests are kept", "another list at the end: a forgery", [P(replaced, at_open=False, at_finish=True)]),
    ("sum is kept", "another sum at the end: a forgery", [P(cancelled, how="late")]),
    ("rotations are formed", "rotations at the end, on a kept sum and on kept bodies: a choice among 512 keys", [P(picked, bodies=False), P(picked, bodies=True)]),
    ("places are formed", "places from the message: a forgery", [P(copied, places=[1, 1])]),
    ("digests", "openings that miss their digests: a forgery", [P(replaced, at_open=False, at_finish=False)]),
    ("length of openings, width of the place", "a digit of the place in the opening: a forgery", [shifted]),
]
KEYS_IDLE = [("list in the label", "the list in the label", [other_list]), ("finish once", "one finish for a run", [finish_twice]),
             ("length of openings", "the length of openings alone", [shifted]), ("width of the place", "the width of the place alone", [shifted])]

if __name__ == "__main__":
    print("opening under a mask")
    sizes = [(3, 2, (3,), [1, 3], 3, 2), (3, 2, (3,), [1, 2, 3], 4, 3), (4, 3, (3, 4), [1, 2, 4], 3, 2), (5, 3, (2,), [1, 2, 3, 5], 5, 3), (4, 4, (2, 4), [1, 2, 3, 4], 2, 1), (7, 4, (1, 6, 7), [1, 2, 6, 7], 7, 5)]
    controls(check, MOVES, MOVES_IDLE, [lambda net, x=x: honest_move(net, *x) for x in sizes])
    works = lambda plays, drop: any(p(Net(i, drop)) for i, p in enumerate(plays))
    less = [(r, x) for r, _, plays in MOVES if r.count(", ") == 1 for x in r.split(", ") if works(plays, set(r.split(", ")) - {x})]
    check("each row of two rules fails if one of them is kept%s" % "".join(" [%s: %s]" % x for x in less), not less)
    three = [P(late_sets, twice=True)]
    check("the row of three rules works with the rule of one opening alone dropped, and on a kept mask it needs both others dropped", works(three, ["once"]) and not works(three, ["once", "mask is erased"]) and not works(three, ["S is kept", "mask is erased"]))
    more = [(r, t) for r, _, _ in MOVES_IDLE for _, t, plays in MOVES if works(plays, [r])]
    check("with an idle rule dropped no play of any row works%s" % "".join(" [%s: %s]" % x for x in more), not more)
    filed = [P(words, how="twice", filed=True)]
    check("a share is filed on a list with one key twice once the tests at start and at take are both dropped, and not with that at start alone",
          works(filed, ["distinct newcomers at start", "distinct newcomers at take"]) and not works(filed, ["distinct newcomers at start"]))
    check("outside the model: on an old list of cheaters a planted value is filed on such a list once the test at take is dropped", works([both_false], ["distinct newcomers at take"]) and not works([both_false], []))
    check("outside the model: under all rules a word to give for a committee of cheaters shows the key, and a word to take on an old list of cheaters plants a value", alone(Net(0), ("A", "Y")) and false_list(Net(0), False, False))
    check("outside the model: with no test of a design on o, shares filed on a run that nobody opens do not give the key, which is lost if bare acknowledgements confirm the move", unopened(Net(0)))
    print("the commitment to a piece")
    controls(check, KEYS, KEYS_IDLE, [P(honest_key, N=3, S=[1, 2]), P(honest_key, N=3, S=[2, 3]), P(honest_key, N=4, S=[1, 3, 4]), P(honest_key, N=4, S=[1, 3, 4], bodies=True)])
    counts = images(False), images(True)
    check("of the 512 keys, the image of the summed pieces: %d on a kept sum, %d on kept bodies" % counts, counts == (1, 512))
    forged = [(r, plays) for r, text, plays in KEYS if text.endswith("a forgery")]
    stopped = [r for r, plays in forged if not any(p(Vouched(i, r.split(", "))) for i, p in enumerate(plays))]
    check("with vouches on the kept places and T - 1 cheaters, %d of %d forgeries come with a certificate that passes, and its check stops these: %s" % (len(forged) - len(stopped), len(forged), "; ".join(stopped)), stopped == ["distinct places", "own place"])
    check("the honest place twice passes once the verifier drops its test of rising places too", copied(Vouched(0, ["distinct places", "rising places at the verifier"]), (1, 1, 2)))
    print("plays: %d and %d; idle rows: %d and %d" % (sum(len(x[2]) for x in MOVES), sum(len(x[2]) for x in KEYS), len(MOVES_IDLE), len(KEYS_IDLE)))
    print("all checks pass" if not bad else "FAILED: %d" % len(bad))
    sys.exit(bool(bad))
