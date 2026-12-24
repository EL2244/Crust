"""python3 attacks-lists-terms-rules.py

Plays the rules of specs/simplex-terms.md one at a time, in the order of security/chain-clients.md (C), with lines of the specification (T), of ideas/chain/committees-and-clients.md (K)
and of proofs/adaptive-seed.md (A). Each move runs with its rule kept and with it dropped at all honest parties. All other rules hold, but for those in brackets.
A few rows run without and with an event. The rows on C109 and C110 show one clause of these forms on the specified design. _lists_terms.py says what is real and what is ideal.
"""
from _lists_terms import *


def other_chain(r):
    """Four honest members run two launches on the same first keys. Their timeouts on the second launch skip a final block of the first."""
    a = World(r, 4, start=False)
    b = World(r, 4, first=[x.keys["offer"] for x in a.n.values()])
    for x in a.n.values():
        x.start(a.genesis)
    s, took = a.main, []
    for voters in (["v00", "v01", "v03"],) * 2:
        got = s.propose(a.honest())
        lst = got and s.notarize(got, voters)
        c = a.client()
        lst and c.take(head(got[0]), (s.v, s.pv, assemble(s.K, 3, s.finalize(got[0], lst, voters))))
        took.append(c.took)
        s.skip(b.main.nullify(b.honest())) if s.v == 1 else None
    return a.forked(*took), "two clients took %d and %d headers above genesis, with nobody corrupt" % (len(took[0]) - 1, len(took[1]) - 1)


def votes_of_a_past_term(r):
    """All keys last across the turn. A nullification of view 1 of the first term is shown as one of view 1 of the second."""
    w = World(r, 4, (3,))
    s = w.main
    old = s.nullify(w.honest())
    s.skip(old)
    assert s.to_turn(barred=posts_of(), posts=False) and s.K == w.genesis["next"]
    took = []
    for k in range(2):
        got = s.propose([], items=(), payload=k)
        lst = s.notarize(got, w.honest())
        c = s.walked(w.client())
        lst and c.take(head(got[0]), (s.v, s.pv, assemble(s.K, 3, s.finalize(got[0], lst, w.honest()))))
        took.append(c.took)
        s.skip(old)
    return w.forked(*took), "the second block got %s" % ("a notarization" if lst else "no notarization, since each vote names its epoch")


def post_of_a_past_term(r):
    """The post of v00 is kept out of the first term, so its key is carried and the posted seed is erased. A corrupt leader puts the old post into the second term."""
    w = World(r, 4, (3,))
    s = w.main
    assert s.to_turn(barred=posts_of(0))
    old = next(m[2] for n, m in w.sent if n == "v00" and m[0] == "item")
    s.view(items=[old], barred=lambda x: posts_of(0)(x) and x != old)
    s.to_turn()
    return w.held(s.K) < 4, "%d of the 4 keys that the second turn lists are held" % w.held(s.K)


def sibling(r):
    """A skipped last block and the final one stand on one parent. T old keys, which forge any turn, attest the skipped one, and a client that entered there is shown a header above the final one."""
    w = World(r, 4, (3,))
    s = w.main
    s.to_height(2)
    z, K0 = s.stray(w.honest(), [], w.honest())[0], s.K
    s.to_turn()
    s.view()
    w.leak("v00", "kept"), w.leak("v01", "kept")
    c = w.client()
    assert z["next"] == s.K and c.turn(head(z), w.signed(K0, z["dom"], attest(head(z)), 3), z["next"])
    c.take(s.top(), s.log[-1][1])
    st, count = r.opened(head(z), z["next"]), 0
    for item in s.path[-1]["items"]:
        try:
            count += r.apply(w.ids, st, item) is None
        except Refused:
            pass
    return w.forked(c.took) and count, "%d of %d posts of the true term pass above the skipped turn too" % (count, len(s.path[-1]["items"]))


def returning(r, posts):
    """Seven members keep their keys while w07 joins and leaves. Its disk is read while it sits. Then a corrupt leader shows the first change, the first mark and, with posts, the first posts again."""
    w = World(r, 7, (6,), R=0)
    s, x = w.main, w.add("w07")
    w.admit("w07")
    join = w.change(s, 1, [(n, None) for n, _ in s.K] + [("w07", x.offer())])
    w.submit(join)
    x.start(w.genesis)
    assert s.to_turn(4, barred=posts_of(), posts=False)
    old = [m[2] for _, m in w.sent if m[0] == "item" and m[2][0] in ("ready", "post" if posts else "")]
    w.read(x)
    w.submit(w.change(s, 1, [(n, None) for n, _ in w.genesis["next"]]))
    assert s.to_turn(4, barred=posts_of(), posts=False) and s.K == w.genesis["next"]
    s.to_leader("v06", w.honest())
    s.view(items=[x for x in old if x[0] == "post"] + [join] + [x for x in old if x[0] == "ready"])
    s.to_turn()
    return w, s


def old_change(r):
    w, s = returning(r, False)
    return dict(s.K).get("w07") in w.known, "%d members after it, %d of them on keys that the adversary holds, with no approval in this term" % (len(s.K), w.exposed(s.K))


def old_posts(r):
    w, s = returning(r, True)
    return w.held(s.K) < quorum(s.K) and s.stopped(), "%d of %d listed keys are held, and %d make a quorum" % (w.held(s.K), len(s.K), quorum(s.K))


def copied_post(r):
    """v03 copies the key from the post of v00, and leads before that post is in a block."""
    w = World(r, 4, (3,))
    s = w.main
    w.deliver([], [], None)
    pk = next(m[2][2] for n, m in w.sent if n == "v00")
    s.to_leader("v03", w.honest())
    s.view(items=[w.post(s, "v03", pk)], posts=False)
    s.to_turn(posts=False)
    return s.K[0][1] != pk, "the turn lists for v00 its %s key" % ("posted" if s.K[0][1] == pk else "old")


def copied_offer(r, copy_it):
    """v03 posts the key that a newcomer offers, and a forced turn seats it."""
    w = World(r, 4, (3,))
    s, x = w.main, w.add("w04")
    w.admit("w04")
    pk = x.offer()
    w.send("v03", ("item", s.dom, w.post(s, "v03", pk if copy_it else None)))
    s.to_turn(posts=False)
    ask = lambda: w.change(s, 1, [(n, None) for n, _ in s.K] + [("w04", pk)])
    first = ask()
    pk = x.offer()
    second = ask()
    return second and not first, "the change to the offered key is %s, and one to a new key is %s" % tuple("approved" if y else "refused" for y in (first, second))


def identity_thief(r):
    """The adversary holds v03 and a copy of the identity key of v00. In each term it sends a post in the name of v00 while the true one is one block late."""
    w = World(r, 4, (3,))
    s, seats = w.main, 0
    w.leak("v00", "identity")
    for _ in range(3):
        w.send("v00", ("item", s.dom, w.post(s, "v00", by=w.ids["v00"])))
        s.to_height(s.path[-1]["height"] + 1, barred=lambda x: posts_of(0)(x) and x[2] not in w.known)
        s.to_turn()
        seats += s.K[0][1] in w.known
    fork = s.two_clients()
    return seats == 3 and fork, "the thief holds the place of v00 at %d of 3 turns, and two clients fork after them: %s" % (seats, fork)


def crash_at_the_post(r):
    """v00 loses power between the two acts of its first duty, and starts again after one block."""
    w = World(r, 4, start=False)
    w.n["v00"].crash_at = "post"
    for x in w.n.values():
        x.start(w.genesis)
    s = w.main
    s.view(help=["v00"])
    w.n["v00"].start(w.genesis)
    s.sync("v00")
    s.to_turn()
    return w.held(s.K) < 4, "%d of the 4 listed keys are held" % w.held(s.K)


def slow_posts(r):
    """Nobody is corrupt. The posts of f + 1 members are late for one epoch."""
    w = World(r, 4)
    s = w.main
    s.to_height(3, barred=posts_of(0, 1))
    held = w.held(s.K)
    return s.stopped() and held < 3, "%d of 4 listed keys are held after height 3, and 3 make a quorum" % held


def slow_beside_silent(r):
    """Among seven, the posts of f honest members are late, and f corrupt members post and fall silent after the turn."""
    w = World(r, 7, (5, 6))
    s = w.main
    s.to_height(3, barred=posts_of(0, 1))
    return s.stopped(help=()), "the chain stands at height %d after 35 views" % s.path[-1]["height"]


def packed(r):
    """Among seven with two corrupt, three honest posts are kept out of blocks."""
    w = World(r, 7, (5, 6))
    s = w.main
    s.to_height(3, barred=posts_of(0, 1, 2))
    return s.two_clients(), "the committee has %d members, %d of them corrupt" % (len(s.K), w.exposed(s.K))


def no_cap(r):
    """All posts are kept out of the first epoch. Once the honest members have passed a turn, all disks are read."""
    w = World(r, 4, (3,))
    s = w.main
    s.to_height(3, barred=posts_of(), posts=False)
    s.turns or s.to_turn()
    for x in w.n.values():
        w.read(x)
    return old_turn(w), "the first turn is at height %d, and %d of the 4 first keys are read" % (height(s.turns[0][0]), w.exposed(w.genesis["next"]))


def listed_by_another(r):
    """v03 posts the running key of v00 as its own, and the post of v01 is kept out of the first epoch."""
    w = World(r, 4, (3,))
    s = w.main
    w.send("v03", ("item", s.dom, w.post(s, "v03", s.K[0][1])))
    s.to_height(3, barred=posts_of(1), posts=False)
    s.turns or s.to_turn(posts=False)
    return w, s


def kept_alive(r):
    w, s = listed_by_another(r)
    s.to_turn()
    s.to_turn()
    alive = w.genesis["next"][0][1] in map(public, w.seeds(w.n["v00"].keys))
    return alive, "after %d turns v00 %s its first key" % (len(s.turns), "still holds" if alive else "has erased")


def kept_and_read(r):
    w, s = listed_by_another(r)
    for x in w.n.values():
        w.read(x)
    return old_turn(w), "all disks are read after the first turn and give %d of the 4 first keys" % w.exposed(w.genesis["next"])


def after_the_rival(r):
    """v04 is shown the late finalization, the attestations of all known keys, and then the true turn. It starts again if it has halted."""
    w, line, proof = misled(r)
    s, x = w.main, w.n["v04"]
    x.final(line, proof)
    signed = attest_with_known_keys(w, w.genesis["next"], head(line[-1]), ["v04"])
    held = set(map(public, w.seeds(x.keys)))
    x.on_turn(*s.turns[0][:4])
    if not x.up:
        x.chain = None
        x.start(w.genesis) if "members sign the state of the application" in r.options else x.start(w.genesis, s.turns)
        s.sync("v04")
    return w, x, (dict(line[-1]["next"])["v04"] in held, dict(s.K)["v04"] in held, signed)


def wrong_key_kept(r):
    w, x, (rival, true, signed) = after_the_rival(r)
    return signed == 4 and rival and not true and not x.mem["key"], "the rival has %d of 5 attestations; v04 then holds the rival's key: %s, the true turn's: %s; it votes in the true term: %s" % (signed, rival, true, bool(x.mem["key"]))


def two_attestations(r):
    """v04 takes the true turn and waits there. Then it is shown the late finalization of the rival."""
    w, line, proof = misled(r)
    s, x, K = w.main, w.n["v04"], w.genesis["next"]
    for final in s.log:
        x.final(*final)
    x.final(line, proof)
    rival = attest_with_known_keys(w, K, head(line[-1]), [])
    mine = {m[2] for n, m in w.sent if n == "v04" and m[0] == "attest" and verify(K[4][1], r.message(line[-1]["dom"], 4, b"\3" + u(m[1]) + m[2]), m[4])}
    return len(mine) == 2 and rival == 4, "v04 attested %d headers at height 7, and the rival has %d of 5 attestations" % (len(mine), rival)


def false_data(r):
    """Members sign a digest of the application's state at each height. The two corrupt members add their signatures to that of v04 in the true term, for a reader that asks for f + 1.
    Without the rule a node enters the true term on the turn, and keeps its blocks and the state of its application."""
    w, x, _ = after_the_rival(r)
    s = w.main
    K, dom = s.K, s.dom
    s.to_height(8)
    w.deliver([], [], None)
    root = {n: m for n, m in w.sent if m[0] == "root" and m[1:3] == (dom, 8)}
    _, _, _, d, i, sig = root["v04"]
    lst = w.signed(K, dom, b"\4" + u(8) + d, 3, {i: sig})
    passes, true = r.check(K, dom, b"\4" + u(8) + d, 3, lst), d == root["v00"][3]
    return passes and not true, "%d of 7 keys are known; the list of three passes: %s; its digest is that of the true branch: %s" % (w.exposed(K), passes, true)


def timer(r):
    """Nobody is corrupt. After the posts are final, v00 and v01 hear nothing for ten intervals."""
    w = World(r, 4)
    s = w.main
    s.to_height(2)
    for _ in range(10):
        w.n["v00"].tick(), w.n["v01"].tick()
    held = w.held(s.K)
    return held < 3 and s.stopped(), "%d of 4 running keys are left, and 3 make a quorum" % held


def late_halt(r):
    """The late finalization is shown to each node that runs in the next term."""
    w, line, proof = misled(r)
    w.main.sync("v04")
    running = w.honest()
    for n in running:
        w.n[n].final(line, proof)
    return not w.honest(), "%d of %d running nodes halt" % (len(running) - len(w.honest()), len(running))


def backups(r):
    """v00 and v01 make a backup in the first term. The backups are read after all have passed the turn."""
    w = World(r, 4, (3,))
    w.n["v00"].backup(), w.n["v01"].backup()
    w.main.to_turn()
    for n in ("v00", "v01"):
        w.read(w.n[n].backups[0])
    return old_turn(w), "%d of the 4 first keys are known" % w.exposed(w.genesis["next"])


def long_range(r):
    """Nobody is corrupt in the first term. All disks are read two turns later."""
    w = World(r, 4)
    w.main.to_turn(), w.main.to_turn()
    for x in w.n.values():
        w.read(x)
    return old_turn(w), "%d of the 4 first keys are known" % w.exposed(w.genesis["next"])


def turn_on_votes(r):
    """A client at genesis is shown the skipped turn with its late finalization, and with the attestations of all known keys."""
    w, line, proof = misled(r)
    a, b, h, K = w.main.walked(w.client()), w.client(), head(line[-1]), w.genesis["next"]
    b.turn(h, proof, line[-1]["next"]) or b.turn(h, w.signed(K, domain(h), attest(h), 5), line[-1]["next"])
    return w.forked(a.took, b.took), "2 old votes and %d known keys of 7" % w.exposed(K)


def laggards(r):
    """Ten members with three corrupt shrink to v00, v05, v06 and the corrupt v07. v00 to v03 pass the true turn and erase, the disk of the leaver v04 is read, and v05 and v06 are shown a skipped sibling as final."""
    w = World(r, 10, (7, 8, 9), R=0)
    s, K = w.main, w.genesis["next"]
    w.submit(w.change(s, 1, [(n, None) for n in ("v00", "v05", "v06", "v07")]))
    s.to_height(2)
    s.to_leader("v07", w.honest())
    z = s.stray(["v00", "v01", "v02", "v03"], ["v00", "v01", "v02"], ["v03", "v04", "v05", "v06"], items=())
    assert s.to_turn(who=["v00", "v01", "v02", "v03"]) and s.turns[0][1]
    w.read(w.n["v04"])
    for n in ("v05", "v06"):
        w.n[n].final(s.path[1:3] + [z[0]], s.complete(K, z[0]["dom"], z))
    signed = attest_with_known_keys(w, K, head(z[0]), ["v05", "v06"])
    false = Side(w, s.path[:3] + [z[0]])
    blocks = false.run(8, who=["v05", "v06"], help=["v07"])
    return blocks and signed < 7 and z[0]["next"] == s.K and w.forked(w.taken("v00"), w.taken("v05")), "the sibling names the true committee: %s; it has %d of 7 attestations; %d blocks became final above it, with 1 corrupt member of 4" % (z[0]["next"] == s.K, signed, blocks)


def early_image(r):
    """Terms last two epochs. An image of the disk of v00 from height 1 is read after the turn, beside the corrupt v03."""
    w = World(r, 4, (3,), R=2)
    s = w.main
    s.to_height(1)
    image = w.n["v00"].image()
    s.to_turn(3)
    w.read(image)
    return s.two_clients(), "the adversary holds %d of the 4 keys of the second term" % w.exposed(s.K)


def second_posts(r, terms):
    """Nobody is corrupt, and terms last two epochs. Early in each term the disk and the identity key of one more member are read, and the thief posts after the member's own post is final."""
    w = World(r, 4, R=2)
    s = w.main
    for n in ("v00", "v01")[:terms]:
        w.read(w.n[n], True)
        s.to_height(s.e * L + L)
        w.send(n, ("item", s.dom, w.post(s, n)))
        turned = s.to_turn(3)
    return w, s, turned


def first_post_under_the_option(r, drop):
    """The thief posts first, and the victim's own post follows in time or is dropped."""
    w = World(r, 4, R=2)
    s = w.main
    w.read(w.n["v00"], True)
    post = w.post(s, "v00")
    w.send("v00", ("item", s.dom, post))
    s.to_turn(3, barred=lambda item: drop and posts_of(0)(item) and item != post)
    assert drop or s.K[0][1] == filler("v00", s.path[1]["dom"])
    return s.K[0][1] == post[2], "%d of 4 listed keys are held, %d by the thief" % (w.held(s.K), w.exposed(s.K))


def first_posts(r):
    """The same reads, by a thief that posts at once. The gain is a halt for want of keys."""
    w = World(r, 4, R=2)
    s = w.main
    for n in ("v00", "v01"):
        w.read(w.n[n], True)
        for thief in ("v00", "v01"):
            s.K[s.place(thief)][1] in w.known and w.send(thief, ("item", s.dom, w.post(s, thief)))
        s.to_turn(3, help=["v00", "v01"], posts=False)
    held = w.held(s.K)
    return held < 3, "%d of 4 listed keys are held, %d by the thief, and two clients fork: %s" % (held, w.exposed(s.K), s.two_clients())


def empty_places(r):
    w, s, _ = second_posts(r, 2)
    return w.held(s.K) < 3 and s.stopped(), "%d of 4 listed keys are held after two terms with one read each" % w.held(s.K)


def empty_beside_silent(r):
    w, s, _ = second_posts(r, 1)
    w.n["v03"].stop()
    return s.stopped(), "%d of 4 listed keys are held, and one of their holders is silent" % w.held(s.K)


def empty_at_the_cap(r):
    w, s, turned = second_posts(r, 2)
    return not turned and w.exposed(s.K) == 1, "%d turns by height %d, and %d running keys are known" % (len(s.turns), s.path[-1]["height"], w.exposed(s.K))


def largest_number(r):
    """No turn is forced. A corrupt newcomer, which operators admit, asks for the largest number and sends no mark. The members then try a change to an honest newcomer."""
    w = World(r, 4, R=0)
    s, x = w.main, w.add("w05")
    w.admit("w04", "w05")
    stay = [(n, None) for n, _ in s.K]
    first = w.change(s, 2 ** 64 - 1, stay + [("w04", w.stranger("w04"))])
    w.submit(first)
    s.to_height(2)
    later = w.change(s, 3, stay + [("w05", x.offer())])
    w.submit(later)
    x.start(w.genesis)
    s.sync("w05")
    return not later and not s.to_turn(3), "the first change is %s, the later one %s, and %d turns follow" % (*("approved" if y else "refused" for y in (first, later)), len(s.turns) or s.to_turn(3))


def unready(r):
    """A change puts a newcomer that has not started in the place of v02. The corrupt v03 falls silent after height 3."""
    w = World(r, 4, (3,), R=0)
    s = w.main
    w.admit("w04")
    w.submit(w.change(s, 1, [("v00", None), ("v01", None), ("v03", None), ("w04", w.add("w04").offer())]))
    s.to_height(3)
    return s.stopped(help=()), "the chain stands at height %d after 20 views" % s.path[-1]["height"]


def partial(r):
    """Old and new committee have one corrupt member each. The corrupt newcomer w04 marks, and the honest w05 is late.
    Without the rule a leaver stays for each late newcomer, paired in the order of names, and here the corrupt leaver is paired with the late one."""
    w = World(r, 4, (3,), R=0)
    s = w.main
    w.admit("w04", "w05")
    item = w.change(s, 1, [("v00", None), ("v01", None), ("w04", w.stranger("w04")), ("w05", w.add("w05").offer())])
    w.submit(item)
    s.to_height(1)
    w.send("w04", ("item", s.dom, w.mark(s, item, "w04")))
    s.to_height(3)
    return s.two_clients(), "the committee after height 3 is %s" % " ".join(n for n, _ in s.K)


def leavers(r):
    """Four honest members hand over to four newcomers on timely links. The disks of the leavers are read while the newcomers make blocks."""
    w = World(r, 4, R=0)
    s, new = w.main, ["w04", "w05", "w06", "w07"]
    w.admit(*new)
    item = w.change(s, 1, [(n, w.add(n).offer()) for n in new])
    w.submit(item)
    for n in new:
        w.n[n].start(w.genesis)
    s.to_turn()
    blocks = s.run(4)
    for n, _ in w.genesis["next"]:
        w.read(w.n[n])
    return blocks and old_turn(w), "%d blocks in the new term, and %d of the 4 first keys are read" % (blocks, w.exposed(w.genesis["next"]))


def evolving(r, tree):
    """One read in the second of six periods, by a thief that posts nothing. With a tree, the keys come from a one-way chain of seeds under one registered root. Else they are those of terms."""
    if tree:
        seeds = [r.fresh()]
        for _ in range(7):
            seeds.append(H(b"data", b"next" + seeds[-1])[:32])
        levels = [[H(b"data", public(H(b"data", b"key" + x)[:32])) for x in seeds]]
        while len(levels[-1]) > 1:
            levels.append([H(b"data", a + b) for a, b in zip(levels[-1][::2], levels[-1][1::2])])
        state, got = seeds[1], []
        for period in range(6):
            state = H(b"data", b"next" + state)[:32] if period > 1 else state
            seed = H(b"data", b"key" + state)[:32]
            node = H(b"data", public(seed))
            for depth, level in enumerate(levels[:-1]):      # The path is public.
                other = level[(period >> depth) ^ 1]
                node = H(b"data", other + node if period >> depth & 1 else node + other)
            got += [period + 1] * (node == levels[-1][0] and verify(public(seed), b"false", sign(seed, b"false")))
    else:
        w = World(r, 4)
        s, lists = w.main, [w.genesis["next"]]
        for period in range(5):
            s.to_height(s.path[-1]["height"] + 1)
            period == 1 and w.read(w.n["v00"])
            s.to_turn()
            lists.append(s.K)
        got = [k + 1 for k, K in enumerate(lists) if K[0][1] in w.known]
    return 6 in got, "the thief signs in periods %s" % ", ".join(map(str, got))


SIGNED, TURN, CAP, NAME = "each signature names the domain", "the domain is the digest of the turn", "at most f keys are carried", "carried at its own name, in "
print("the bytes equal the vectors of chain-core:", "ok" if vectors() else "FAIL")
table([
    ("C11", "votes cast on another chain count here", [SIGNED], other_chain, [], ["first keys serve two launches"]),
    ("C11", "no gain from votes of a past term of the same chain", [SIGNED], votes_of_a_past_term, [CAP]),
    ("C11", "a post of a past term installs a key that was erased", [SIGNED], post_of_a_past_term),
    ("C12 K163", "votes and posts count above both of two last blocks on one parent, once T old keys have leaked", [TURN], sibling, ["old keys are erased"]),
    ("C12 C93", "a committee returns, and old approvals seat a stolen key", [TURN], old_change, [CAP]),
    ("C12", "a committee returns, and old posts install erased keys", [TURN], old_posts, [CAP]),
    ("C15 K36", "keys that leak after their term attest a rival turn", ["old keys are erased"], long_range),
    ("C17 K61", "f old votes and f + 1 keys lead a client onto a turn that was never final", ["a turn takes attestations"], turn_on_votes),
    ("C20 T81", "a copy that is posted first bars the honest key", ["keys may repeat"], copied_post),
    ("C20", "no gain from the copy where the posted key signs too", ["keys may repeat"], copied_post, [], ["a posted key signs its post"]),
    ("C20 T81", "the holder of an offered key must offer a new one", "a member posts a copy of the offered key", copied_offer),
    ("C21 K48", "one copy of an identity key takes the place at each turn by a post", ["a post is signed by the vote key"], identity_thief),
    ("C22", "a crash leaves a listed key that nobody holds", ["the secret is stored before the post leaves"], crash_at_the_post),
    ("C23 K95", "more than f members without a key end the chain for good", ["carry, and no key that nobody holds"], slow_posts),
    ("T79", "f slow members beside f silent ones end the chain", ["carry, and no key that nobody holds"], slow_beside_silent),
    ("C23", "censors pack the committee", ["carry, and no drop"], packed),
    ("C24", "nobody erases, and later reads attest a rival turn", [CAP], no_cap),
    ("C24", "a cheater keeps an honest key alive by listing it", [NAME + "the cap", NAME + "Settle"], kept_alive),
    ("C24", "no gain if the cap alone goes by the key", [NAME + "the cap"], kept_alive),
    ("C24", "no gain toward a rival turn if the cap counts this key too", [NAME + "the cap", NAME + "Settle"], kept_and_read),
    ("C24 T95", "a rival turn if Settle alone goes by the key", [NAME + "Settle"], kept_and_read),
    ("C25 A255", "a misled member keeps the rival's key and drops the true one", ["Settle waits for T attestations"], wrong_key_kept),
    ("C26", "a misled member signs for two rival headers, and the rival stays at T - 1", ["one attestation a height, on the header that was taken"], two_attestations),
    ("C27 C109", "a node signs data of the false branch under the true domain", ["an empty chain store after a false branch"], false_data, [], ["members sign the state of the application"]),
    ("C28", "delay alone leaves f + 1 members without a key", ["no erasure on a timer"], timer),
    ("C29", "one late forgery halts each node that has passed the height", ["one block a height"], late_halt),
    ("C30 K120", "copies at f + 1 members keep the window open", ["vote keys stay out of backups"], backups),
    ("C32 C110", "laggards run the false branch after a shrinking change", ["strict entry"], laggards),
    ("C36", "an early image of a disk holds the next key", ["the next key is drawn late"], early_image),
    ("C36 A257", "empty places add up and halt the chain for good, by a thief that posts second", ["the first post stands"], empty_places),
    ("C36 A257", "a thief that posts first halts the chain under the option, and holds the places without it", ["the first post stands"], first_posts),
    ("A257", "f empty places beside one silent member halt the chain, by a thief that posts second", ["the first post stands"], empty_beside_silent),
    ("A257", "at a cap on empty places one more read stops the turn", ["the first post stands"], empty_at_the_cap, [], ["empty places count in the cap"]),
    ("A257", "the thief's post stands under the option too", "the victim's post is dropped", first_post_under_the_option, ["the first post stands"]),
    ("T42", "the largest number and a missing mark bar all later changes", ["the bound on the number"], largest_number),
    ("C99 T83", "a newcomer that counts too early stops the chain beside f silent members", ["a change waits for ready marks"], unready),
    ("C99", "old and new cheaters add up in a partial change", ["a change takes effect whole"], partial),
    ("C99", "leavers that shut down never erase", ["a leaver stays until it has passed"], leavers),
    ("C112 K161", "one theft gives all later keys to a thief that only reads", "keys come from a tree of evolving keys", evolving),
])
