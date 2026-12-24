"""python3 attacks-lists-terms-limits.py

Plays the limits of a chain of terms under all rules: section 8 and other lines of specs/simplex-terms.md (T), "Committee changes" and others in security/chain-clients.md (C),
the limits in ideas/chain/committees-and-clients.md (K) and section 5 of proofs/adaptive-seed.md (A). Each move runs without and with the event that it needs, and three moves that a rule stops run with this rule kept and dropped. _lists_terms.py says what is real and what is ideal.
"""
from _lists_terms import *


def stay(K, but=()): return [(n, None) for n, _ in K if n not in but]


def lagging(r, leak):
    """v04 lags, and is shown the finalization of a skipped turn with the attestations of all known keys."""
    w, line, proof = misled(r, leak)
    x = w.n["v04"]
    x.final(line, proof)
    signed = attest_with_known_keys(w, w.genesis["next"], head(line[-1]), ["v04"])
    return w.forked(w.taken("v04"), w.taken("v00")) and not x.chain["turns"], "v04 stands at height %d, the turn has %d of 5 attestations, and v04 enters a second term: %s" % (x.chain["tip"], signed, bool(x.chain["turns"]))


def lagging_halt(r, leak):
    """v04 has caught up to the true block below the turn when it is shown the same finalization, and then the true turn."""
    w, line, proof = misled(r, leak)
    x = w.n["v04"]
    for final in w.main.log[:-1]:
        x.final(*final)
    x.final(line, proof)
    if x.on_turn(*w.main.turns[0][:4]) == "ask":
        w.main.sync("v04")
    halted = not x.up
    if halted:
        x.chain = None
        x.start(w.genesis, w.main.turns)
    return halted and x.mem["key"], "v04 halts when it is shown the true turn: %s; it votes in the true term at the end: %s" % (halted, bool(x.mem["key"]))


def two_turns(r, leak):
    """The key of v02 leaks while the term runs, beside the corrupt v03. Both vote and attest on each side of a split at the last height."""
    w = World(r, 4, (3,))
    s = w.main
    s.to_height(2)
    leak and w.leak("v02")
    took = []
    for b, proof, who in s.both(*s.halves()):
        for n in who:
            w.n[n].final(s.line + [b], proof)
        attest_with_known_keys(w, s.K, head(b), [])
        c = w.client()
        c.turn(head(b), s.attestations(head(b)), b["next"])
        took.append(c.took)
    return w.forked(*took), "%d turns at height 3 gather 3 attestations" % sum(len(x) - 1 for x in took)


def one_erasure(r, event):
    """Seven members, two corrupt. The posts of v00 and v01 are dropped and v03 and v04 lag from height 2 on. All disks are read while the next term runs."""
    w = World(r, 7, (5, 6))
    s, barred = w.main, posts_of(0, 1) if event else lambda x: False
    s.to_height(2, barred=barred)
    who = ["v00", "v01", "v02"] if event else None
    s.to_turn(who=who)
    s.to_height(6, who=who)
    blocks, erased = s.path[-1]["height"] - 3, 7 - w.held(w.genesis["next"])
    for x in w.n.values():
        w.read(x)
    rival = old_turn(w)
    return blocks and erased == 1 and rival, "%d blocks in the next term, %d old keys erased, and a client takes a rival turn: %s" % (blocks, erased, rival)


def held_back(r, event):
    """Four honest members hand over to four newcomers, and the attestations reach all nodes or the newcomers alone. The disks of the leavers are read while three newcomers make blocks."""
    w = World(r, 4, R=0)
    s, new = w.main, ["w04", "w05", "w06", "w07"]
    w.admit(*new)
    w.submit(w.change(s, 1, [(n, w.add(n).offer()) for n in new]))
    for n in new:
        w.n[n].start(w.genesis)
    s.to_turn(passers=new if event else None)
    blocks, erased = s.run(4, who=new[:3]), 4 - w.held(w.genesis["next"])
    for n, _ in w.genesis["next"]:
        w.read(w.n[n])
    rival = old_turn(w)
    return blocks and not erased and rival, "%d blocks in the next term, %d old keys erased, and a client takes a rival turn: %s" % (blocks, erased, rival)


def thief_and_healing(r, read, identity, name="v00"):
    """A thief reads the key store of v00 once. In each term the true post is late, and the thief leads in the name of v00 with a post of its own.
    After three turns the victim offers a new key on an empty key store, under the given name, and the members record a change while the thief posts again."""
    w = World(r, 4)
    s, x, seats = w.main, w.n["v00"], 0
    read and w.read(x, identity)
    for _ in range(3):
        s.to_leader("v00", w.honest())
        s.view(items=[w.post(s, "v00")])
        s.to_turn()
        seats += s.K[0][1] in w.known and s.K[0][1] not in map(public, w.seeds(x.keys))
    x.stop(), x.empty_keys()
    x = x if name == "v00" else w.add(name)
    w.admit(name if name != "v00" else "")
    x.chain = None
    pk = x.offer()
    x.start(w.genesis, s.turns)
    w.submit(w.change(s, 1, stay(s.K, ["v00"]) + [(name, pk)]))
    if read:
        s.to_leader("v00", w.honest())
        s.view(items=[w.post(s, "v00")])
    s.to_turn()
    return w, seats, (name, pk) in s.K and not w.exposed(s.K) and bool(x.mem["key"])


def break_in(r, read):
    _, seats, healed = thief_and_healing(r, read, False)
    return seats == 3 and healed, "the thief alone holds the place at %d of 3 turns; after the change v00 votes under a key of its own: %s" % (seats, healed)


def taken_again(r, identity, name="v00"):
    """After the healing the thief asks the operators for a change to a key of its own, with a word in the name of v00."""
    w, _, healed = thief_and_healing(r, True, identity, name)
    s = w.main
    assert healed
    item = w.change(s, 1, stay(s.K, [name]) + [("v00", w.draw())])
    if item:
        w.submit(item)
        s.to_height(s.path[-1]["height"] + 1)
        w.send("v00", ("item", s.dom, w.mark(s, item, "v00")))
    s.to_turn()
    return w.exposed(s.K), "the change is %s" % ("approved" if item else "refused")


def old_name(r, kept): return taken_again(r, True, "v00" if kept else "w04")


def old_offer(r, read):
    """The key store of a newcomer is read two turns before a change lists its offer."""
    w = World(r, 4)
    s, x = w.main, w.add("w04")
    w.admit("w04")
    pk = x.offer()
    x.start(w.genesis)
    read and w.read(x)
    s.to_turn(), s.to_turn()
    w.submit(w.change(s, 1, stay(s.K) + [("w04", pk)]))
    s.to_turn()
    return dict(s.K).get("w04") in w.known, "the third turn seats %d members, %d on known keys" % (len(s.K), w.exposed(s.K))


def three_of_four(r, drop):
    """Ten members shrink to four. The disks of three that stay are read early, which is the f of the old committee, by a thief that posts nothing."""
    w = World(r, 10, R=0)
    s, K = w.main, w.genesis["next"]
    for n in ("v00", "v01", "v02"):
        w.read(w.n[n])
    w.submit(w.change(s, 1, stay(K[:4])))
    s.to_turn(barred=posts_of(0, 1, 2) if drop else lambda x: False)
    carried = sum(x in K for x in s.K)
    return carried > faults(s.K) and s.two_clients(), "%d of %d keys are carried" % (carried, len(s.K))


def reads_terms_apart(r, drop):
    """Nobody is corrupt, and terms last two epochs. The disk of v00 is read early in the first term and that of v01 early in the second, by a thief that posts nothing."""
    w = World(r, 4, R=2)
    s, known = w.main, []
    for k, n in enumerate(("v00", "v01")):
        w.read(w.n[n])
        known.append(w.exposed(s.K))
        turned = s.to_turn(4, barred=posts_of(*range(k + 1)) if drop else lambda x: False)
    fork = s.two_clients()
    assert fork == (not turned)
    return max(known) > 1 or fork, "%d turns by height %d; %d and %d running keys are known after the reads; two clients fork: %s" % (len(s.turns), s.path[-1]["height"], *known, fork)


def one_dropped_post(r, drop):
    """Seven members. The two corrupt ones vote and post nothing."""
    w = World(r, 7, (5, 6))
    return not w.main.to_turn(3, posts=False, barred=posts_of(0) if drop else lambda x: False), "%d turns by height %d" % (len(w.main.turns), w.main.path[-1]["height"])


def no_key(r, lost):
    """v00 has lost its key store before its first post. The corrupt v03 votes and posts nothing."""
    w = World(r, 4, (3,), start=False)
    lost and w.n["v00"].empty_keys()
    for x in w.n.values():
        x.start(w.genesis)
    s = w.main
    turned = s.to_turn(3, posts=False)
    entries = stay(s.K, ["v00"]) + [("v00", w.n["v00"].offer())]
    alone, helped = w.change(s, 1, entries, help=()), w.change(s, 1, entries)
    return not turned and not alone and helped, "%d turns in three epochs; a change that heals is approved by honest members alone: %s, with the corrupt one: %s" % (len(s.turns), bool(alone), bool(helped))


def lost_at_the_turn(r, more):
    """Members lose both stores after their votes on the turn and before they attest: f of them, or f + 1."""
    w = World(r, 4)
    s = w.main
    s.to_height(2)
    got = s.propose(w.honest())
    lst = assemble(s.K, 3, s.finalize(got[0], s.notarize(got, w.honest()), w.honest()))
    for n in ("v00", "v01")[:1 + more]:
        w.n[n].stop(), w.n[n].empty_keys()
    s.commit(got[0], lst, w.honest())
    for n in ("v00", "v01")[:1 + more]:
        w.n[n].chain = None
        w.n[n].start(w.genesis)
        s.sync(n)
    left = w.held(w.genesis["next"])
    return not s.turns[0][1] and s.stopped() and left < 3, "%d old keys are left for 3 attestations" % left


def late_record(r, free):
    """Five members approve a change that drops v04, and the network holds it back for two epochs. In the control they record another change with the same number, which waits for a newcomer."""
    w = World(r, 5, R=0)
    s = w.main
    w.admit("w05")
    first = w.change(s, 1, stay(s.K, ["v04"]))
    free or w.submit(w.change(s, 1, stay(s.K) + [("w05", w.add("w05").offer())]))
    s.to_height(8)
    w.submit(first)
    return s.to_turn(), "the committee at height %d has %d members" % (s.path[-1]["height"], len(s.K))


def silent_newcomer(r, silent):
    """No turn is forced, and a change lists one newcomer."""
    w = World(r, 4, R=0)
    s, x = w.main, w.add("w04")
    w.admit("w04")
    w.submit(w.change(s, 1, stay(s.K) + [("w04", x.offer())]))
    silent or x.start(w.genesis)
    turned = s.to_turn(3)
    w.submit(w.change(s, 2, stay(w.genesis["next"])))
    second = s.to_turn()
    return second and not turned, "a turn in three epochs: %s; after a second change without the newcomer: %s" % (turned, second)


def slow_newcomer(r, slow):
    """A turn is forced in each epoch, and the newcomer has caught up in time or only after the turn."""
    w = World(r, 4)
    s, x = w.main, w.add("w04")
    w.admit("w04")
    w.submit(w.change(s, 1, stay(s.K) + [("w04", x.offer())]))
    slow or x.start(w.genesis)
    s.to_turn()
    if slow:
        x.start(w.genesis, s.turns)
    s.to_turn(), s.to_turn()
    return "w04" not in dict(s.K), "%d members after three turns" % len(s.K)


def misled_approvals(r, more):
    """Seven members, two corrupt. The operators of f members, or of f + 1, approve a change to four strangers."""
    w = World(r, 7, (5, 6), R=0)
    s = w.main
    for n in ("v00", "v01", "v02")[:2 + more]:
        w.n[n].misled = True
    item = w.change(s, 1, [(n, w.stranger(n)) for n in ("x0", "x1", "x2", "x3")])
    w.submit(item)
    s.to_height(1)
    for n in ("x0", "x1", "x2", "x3") if item else ():
        w.send(n, ("item", s.dom, w.mark(s, item, n)))
    s.to_turn()
    return s.two_clients(), "the adversary holds %d of the %d keys in office" % (w.exposed(s.K), len(s.K))


def one_leaver(r, honest):
    """One of 25 members leaves, beside eight cheaters, who fall silent after the turn."""
    w = World(r, 25, range(17, 25), R=0)
    s = w.main
    w.submit(w.change(s, 1, stay(s.K, ["v00" if honest else "v24"])))
    s.to_turn()
    return s.stopped(2, help=()), "%d members with a quorum of %d, and %d cheaters" % (len(s.K), quorum(s.K), w.exposed(s.K))


def fork_of_24(r, more):
    """Nine keys among 24, or N - 2f = 10, vote on both sides."""
    w = World(r, 24, range(15 - more, 24))
    return w.main.two_clients(), "%d keys are known" % w.exposed(w.main.K)


def votes_again(r, w, copy_of_v00):
    """The corrupt v03 leads a view. v00 and v01 finalize one block, copy_of_v00 puts a node in the place of v00, and this node and v02 are shown another block of the same view."""
    s, took, votes = w.main, [], []
    s.to_leader("v03", w.honest())
    for k, who in enumerate((["v00", "v01"], ["v00", "v02"])):
        k and copy_of_v00()
        got = s.propose([], items=(), payload=k)
        lst = s.notarize(got, who)
        fin = s.finalize(got[0], lst, who) if lst else {}
        c = s.walked(w.client())
        c.take(head(got[0]), (s.v, s.pv, assemble(s.K, 3, fin)))
        took.append(c.took)
        votes += [(vote(2, s.e, s.v, s.pv, digest(head(got[0]))), fin.get(0))] * (0 in fin)
    named = len(votes) == 2 and r.evidence(s.K, s.dom, 0, *votes)
    return named and w.forked(*took), "evidence of a double vote passes against v00: %s" % named


def restarted(w, name="v00", keys=None, chain=None, ticks=0, shown=(), sync=True):
    """A node stops and starts again, on the given copies of its stores."""
    x = w.n[name]
    for _ in range(ticks):
        x.tick()
    x.stop()
    x.keys, x.chain = keys or x.keys, None if chain == "empty" else chain or x.chain
    x.start(w.genesis, shown)
    sync and w.main.sync(name)


def restored_disk(r, restore):
    w = World(r, 4, (3,))
    w.main.to_height(1)
    old = w.n["v00"].image()
    return votes_again(r, w, lambda: restarted(w, **(old if restore else {})))


def restored_chain_store(r, recent):
    """The chain store alone is put back, and the counters were raised since the copy, or not."""
    w = World(r, 4, (3,))
    w.main.to_height(1)
    w.main.to_leader("v03", w.honest())
    old = w.n["v00"].image()
    return votes_again(r, w, lambda: restarted(w, chain=old["chain"], ticks=0 if recent else 1))


def lost_record(r, part):
    """The newest entries of the record of votes are lost, or in the control the whole record, after a raise of the counters has noted it."""
    w = World(r, 4, (3,))
    w.main.to_height(1)

    def lose():
        journal = w.n["v00"].chain["journal"]
        journal[0] = [x for x in journal[0] if x[0] < w.main.v]
        part or journal.clear()
        restarted(w)
    return votes_again(r, w, lose)


def lost_early(r):
    """The whole record of votes is lost before the first raise of the counters that follows the first vote."""
    w = World(r, 4, (3,))

    def lose():
        w.n["v00"].chain["journal"].clear()
        restarted(w)
    return votes_again(r, w, lose)


def no_cheater(r, restore):
    """Nobody is corrupt. v00 votes to finalize a block, starts again on its disk or on an image from before the view, and times out in that view."""
    w = World(r, 4)
    s = w.main
    s.to_height(1)
    old, got = w.n["v00"].image(), s.propose(w.honest())
    fin = s.finalize(got[0], s.notarize(got, w.honest()), ["v00"])
    restarted(w, **(old if restore else {}))
    nul = w.n["v00"].nullify(s.v, s.before)
    return bool(nul) and r.evidence(s.K, s.dom, 0, (vote(2, s.e, s.v, s.pv, digest(head(got[0]))), fin[0]), (vote(1, s.e, s.v), nul[1])), "v00 casts the second vote: %s" % bool(nul)


def framed(r):
    """The keys of v01 to v03 are known, and nobody breaks into v00. It votes to finalize a block, halts on their attestations of a header at the height of its own turn, starts on an empty chain store, and times out in that view."""
    w = World(r, 4, (3,))
    s, x = w.main, w.n["v00"]
    s.to_height(1)
    w.leak("v01"), w.leak("v02")
    got = s.propose(w.honest())
    fin = s.finalize(got[0], s.notarize(got, w.honest()), ["v00"])
    block = dict(w.genesis, dom=s.dom)
    x.on_turn(head(block), w.signed(s.K, s.dom, attest(head(block)), 3), s.K, block)
    halted = not x.up
    restarted(w, chain="empty")
    nul = x.nullify(s.v, s.before)
    return halted and bool(nul) and r.evidence(s.K, s.dom, 0, (vote(2, s.e, s.v, s.pv, digest(head(got[0]))), fin[0]), (vote(1, s.e, s.v), nul[1])), "v00 halts: %s; it casts the second vote: %s" % (halted, bool(nul))


def copy_in_a_later_term(r, copied):
    """A copy of the key store from the first term, after the post, is started in the second term on an empty chain store. In the control the node keeps its own key store."""
    w = World(r, 4, (3,))
    w.main.to_height(1)
    old = w.n["v00"].image()
    w.main.to_turn()
    return votes_again(r, w, lambda: restarted(w, keys=old["keys"] if copied else None, chain="empty", shown=w.main.turns))


def copy_in_its_own_term(r, restore):
    """A block of view 1 is skipped with the vote of v00 to finalize it. Two turns later v01 is started on an image from before that view, and is shown the old notarization."""
    w = World(r, 4, (3,))
    s, x, K = w.main, w.n["v01"], w.genesis["next"]
    old, first = x.image(), s.fork()
    stray = s.stray(w.honest(), ["v00"], ["v01", "v02"])
    s.to_turn(), s.to_turn()
    x.stop()
    if restore:
        x.keys, x.chain = old["keys"], old["chain"]
    x.start(w.genesis)
    votes = {**stray[3], **first.finalize(stray[0], stray[5], ["v01"])}
    a, b = w.client(), w.client()
    a.take(head(s.path[1]), s.log[0][1])
    b.take(head(stray[0]), (1, 0, assemble(K, 3, votes)))
    s.sync("v01")
    running = bool(x.up and x.mem["key"])
    return w.forked(a.took, b.took) and not running, "%d votes on the skipped block; once it has caught up, v01 holds a key of the running term: %s" % (len(votes), running)


def copies_attest(r, restore):
    """A turn is skipped with the vote of v00 to finalize it, and all honest members pass the true one and erase. Then v01 and v02 are started on images from before that view."""
    w = World(r, 4, (3,))
    s, K = w.main, w.genesis["next"]
    s.to_height(2)
    old, first = {n: w.n[n].image() for n in ("v01", "v02")}, s.fork()
    z = s.stray(w.honest(), ["v00"], ["v01", "v02"])
    s.to_turn()
    for n in old:
        restarted(w, n, **(old[n] if restore else {}), sync=False)
    lst = assemble(K, 3, {**z[3], **first.finalize(z[0], z[5], list(old))})
    for n in old:
        w.n[n].final(first.line + [z[0]], (z[1], z[2], lst))
    attest_with_known_keys(w, K, head(z[0]), [])
    a, b = s.walked(w.client()), w.client()
    b.turn(head(z[0]), first.attestations(head(z[0])), z[0]["next"])
    return w.forked(a.took, b.took), "the adversary knows %d of the 4 first keys" % w.exposed(K)


def unlike_node(r):
    """v00 loses its chain store in the second term and walks from the first turn. Its operator gives it a genesis with terms of two epochs, and the true one after a refusal. The corrupt v03 falls silent."""
    w = World(r, 4, (3,))
    s, x = w.main, w.n["v00"]
    s.to_turn()
    s.to_height(5)
    x.stop()
    x.chain = None
    s.to_turn()
    nonce, _, R, _ = w.genesis["payload"]
    for genesis in (dict(w.genesis, payload=(nonce, L, R + 1, W)), w.genesis):
        x.up or x.start(genesis, s.turns[1:], s.turns[0][3], digest(head(w.genesis)))
    s.to_height(10)
    return s.stopped(help=()), "the chain stands at height %d after 20 more views" % s.path[-1]["height"]


def hidden_turn(r, hidden):
    """A newcomer walks, and its peer shows it the first turn or hides it. Then it is shown the late finalization."""
    w, line, proof = misled(r)
    x = w.add("w08")
    x.start(w.genesis, () if hidden else w.main.turns)
    for final in w.main.log[:3] + [(line, proof)]:
        x.final(*final)
    return w.forked(w.taken("w08"), w.taken("v00")), "the newcomer holds %d final blocks" % len(x.chain["final"])


def hidden_blocks(r, hidden):
    """A server shows a client all that it has, or stops at height 1."""
    w = World(r, 4)
    s, c = w.main, w.client()
    s.to_height(6)
    for line, proof in s.log[:1] if hidden else s.log:
        c.turn(*s.turns[0][:3]) if line[-1]["next"] else c.take(head(line[-1]), proof)
    return c.h < 6, "the client stands at height %d of 6, and has refused nothing: %s" % (c.h, not r.refused)


def lost_turn(r, lost):
    """A server keeps all headers with their finalizations, and has lost the attestations of the first turn, or not."""
    w = World(r, 4)
    s, c = w.main, w.client()
    s.to_height(10)
    for line, proof in s.log:
        b = line[-1]
        turn = [t for t in s.turns if t[3] == b]
        c.turn(head(b), proof[2] if lost and b["height"] == 3 else turn[0][1], b["next"]) if turn else c.take(head(b), proof)
    return c.h < 3, "the client stands at height %d of 10" % c.h


table([
    ("T199 A255", "f + 1 keys mislead a lagging node up to the turn, and open no term", "the disk of a leaver is read after f + 1 erasures", lagging),
    ("T199 C29", "f + 1 keys halt a node that stands on the true chain below the skipped turn, until it starts again on an empty chain store", "the disk of a leaver is read after f + 1 erasures", lagging_halt),
    ("T199", "two turns gather T attestations", "one key leaks before the erasures", two_turns),
    ("T200 K120 A257", "the next term runs with one key erased, and later reads attest a rival turn", "f posts are dropped and f members lag", one_erasure),
    ("T200", "T newcomers run the next term with no old key erased", "the leavers get no attestations", held_back),
    ("T201 K116 A257", "a thief keeps the place until a change heals it", "a read of the key store", break_in),
    ("T201 C21 K48", "a thief takes the place again by a change, where the word on a key rests on the identity key", "the identity key is read too", taken_again),
    ("T201", "a thief of the identity key takes the place again", "the healing change keeps the old name, against the last sentence of this limit", old_name),
    ("T201", "an offered key outlasts turns", "a read of the newcomer's key store", old_offer),
    ("T202", "a committee of four carries three read keys, which fork two clients", "the posts of the three are dropped", three_of_four),
    ("T203 C38 K116", "read keys stay alive, no turn is valid, and two clients fork", "the posts of the victims are dropped", reads_terms_apart),
    ("T203 K116", "no turn is valid beside f members that post nothing", "one honest post is dropped", one_dropped_post),
    ("T203", "no turn, and no change without a corrupt member", "one honest member cannot sign", no_key),
    ("T204 K124", "no T attestations form, and the chain stops", "more than f members are lost at a turn", lost_at_the_turn),
    ("T205 C93", "a change is recorded long after its approval", "no change with the same or a higher number is recorded", late_record),
    ("T206 C99", "one newcomer holds a change back", "it sends no ready mark", silent_newcomer),
    ("T207 C93", "a forced turn drops a change that is not ripe", "the newcomer is slower than the term", slow_newcomer),
    ("C93 K118", "misled approvals install any committee", "f + 1 operators are misled, in place of f", misled_approvals),
    ("C97 K128", "the same cheaters halt the smaller committee", "the leaver is honest", one_leaver),
    ("C97", "N - 2f keys fork a committee of 24", "one key more", fork_of_24),
    ("T208 C101 K122", "a restored disk votes twice, and forks two clients beside f corrupt members", "both stores are put back", restored_disk),
    ("C101", "a restore gives evidence of a double vote with no cheater at all", "both stores are put back", no_cheater),
    ("T208", "the loss of a part of the record of votes goes unseen", "a part is lost, and not the whole", lost_record),
    ("T208", "the whole record is lost before the first raise that follows a vote, and a second vote leaves", ["the epoch is noted before the first vote"], lost_early),
    ("T208", "a recent copy of the chain store votes twice", "the copy is less than one interval old", restored_chain_store),
    ("T208", "a copy of the key store votes twice in a later term", "the copy is started", copy_in_a_later_term),
    ("K122", "an old copy completes a finalization in its own term", "the image is started", copy_in_its_own_term),
    ("K122", "old copies of f + 1 members attest a skipped turn, which a client takes", "the images are started", copies_attest),
    ("T20", "a walk from a trusted turn on a false genesis starts an unlike node, which counts as faulty", ["a trusted turn names its genesis"], unlike_node),
    ("T169", "a newcomer in an old term takes a skipped block", "the peer hides the turn", hidden_turn),
    ("C73 K130", "a client stands on an old header", "the server hides newer blocks", hidden_blocks),
    ("C73", "clients below a turn stand still", "the server has lost the attestations", lost_turn),
    ("T97", "T known keys frame a member whose machine nobody entered", ["only a higher turn clears the note on votes"], framed),
])
