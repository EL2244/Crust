"""python3 adaptive-lists-old-keys.py

Counts the vote keys of a term that forge each object of specs/simplex-lists.md for a client at genesis, while the term runs and after it, with and without erasures.
It backs the tables on old keys in ideas/chain/committees-and-clients.md (K), the dial in security/chain-clients.md (C), the first limit of specs/simplex-terms.md (T) and section 5 of proofs/adaptive-seed.md.
A count of keys is the least at which the move works in a run, and a count of erasures the least at which it ends. _lists_terms.py says what is real and what is ideal.
"""
from _lists_terms import *


def ended(n, erasers):
    """All members are honest in the first term. A block at height 1 is skipped with f votes to finalize it, cast by the first members. Then the first members alone pass the turn and erase, so the early voters are among them."""
    w = World(Rules(seed=n), n)
    s, who, f = w.main, w.honest(), (n - 1) // 3
    s.to_leader(who[-1], who)
    stray = s.stray(who, who[:f], who[f:])
    s.to_leader(who[f], who)
    assert s.to_turn(passers=who[:erasers]) and s.turns[0][1] and n - w.held(w.genesis["next"]) == erasers
    return w, stray


def forged(w, stray):
    """What the known keys forge: a finalization on any header and on the skipped block, f + 1 attestations on any header, and for each a, a turn at a client that asks for a."""
    s, K = w.main, w.genesis["next"]
    dom, f, T = s.path[1]["dom"], faults(K), quorum(K)
    h = head(w.block(w.genesis, payload="false"))
    out = [w.client().take(h, (9, 0, w.signed(K, dom, vote(2, 0, 9, 0, digest(h)), T))), w.client().take(head(stray[0]), s.complete(K, dom, stray)), w.client().take(h, w.signed(K, dom, attest(h), f + 1), f + 1)]
    return [bool(x) for x in out] + [bool(w.client(a).turn(*w.rival(K, dom, head(s.path[2]), a))) for a in range(f + 1, T + 1)]


def least_keys(n, erasers):
    """Disks are read one by one, the last member's first. None stands where all of them do not suffice."""
    w, stray = ended(n, erasers)
    rows = [forged(w, stray)]
    for x in reversed(w.n.values()):
        w.read(x)
        rows.append(forged(w, stray))
    return [next((k for k, row in enumerate(rows) if row[j]), None) for j in range(len(rows[0]))]


def all_read(n, erasers):
    w, stray = ended(n, erasers)
    for x in w.n.values():
        w.read(x)
    return forged(w, stray)


def in_office(n):
    """The least number of keys that finalize two rivals on a split network while the term runs."""
    return next(k for k in range(1, n + 1) if World(Rules(seed=k), n, range(n - k, n)).main.two_clients())


def line(words, got, want): print("%s %s: %s" % ("ok  " if got == want else "FAIL", words, got))


for n in (4, 5, 6, 7, 10):
    f = (n - 1) // 3
    T = n - f
    keys, later, runs = least_keys(n, 0), least_keys(n, f + 1), [all_read(n, e) for e in range(n + 1)]
    print("N = %d, f = %d, T = %d" % (n, f, T))
    line("K97, keys that finalize two rivals while the term runs (N - 2f)", in_office(n), n - 2 * f)
    line("K101 to K104, keys that forge after the term (T, N - 2f, f + 1, T)", keys[:3] + keys[-1:], [T, n - 2 * f, f + 1, T])
    line("K101 to K104, the same once f + 1 have erased, the early voters among them", later[:3] + later[-1:], [None, n - 2 * f, f + 1, None])
    line("K106, T attestations forged after f erasures", runs[f][-1], True)
    line("C56, keys that forge a turn for a client that asks for a = f + 1 to T", keys[3:], list(range(f + 1, T + 1)))
    line("C56, erasures after which all disks forge no such turn (N - a + 1)", [[row[j] for row in runs].index(False) for j in range(3, 3 + T - f)], [n - a + 1 for a in range(f + 1, T + 1)])
    line("erasures after which all disks do not finalize the skipped block (2f + 1, with the f early voters among them)", [row[1] for row in runs].index(False), 2 * f + 1)


def one_crash(r, crash):
    """Seven members, two corrupt, and a client that asks for f + 1 attestations. All running members pass the turn, and then all disks are read."""
    w = World(r, 7, (5, 6))
    w.main.to_height(2)
    crash and w.n["v04"].stop()
    w.main.to_turn()
    for x in w.n.values():
        w.read(x)
    K = w.genesis["next"]
    return w.client(3).turn(*w.rival(K, w.main.path[1]["dom"], head(w.main.path[2]), 3)), "%d of the 5 erasures that a = 3 needs" % (7 - w.held(K))


def the_example(r, read):
    """The run of four in the note: the fourth is corrupt, the first votes to finalize a block of view 1 that the others skip, and the third crashes before the turn."""
    w = World(r, 4, (3,))
    s, K = w.main, w.genesis["next"]
    stray = s.stray(w.honest(), ["v00"], ["v01", "v02"])
    s.to_height(2)
    w.n["v02"].stop()
    s.to_turn()
    read and w.read(w.n["v02"])
    a, b = w.client(), w.client()
    a.take(head(s.path[1]), s.log[0][1])
    b.take(head(stray[0]), s.complete(K, stray[0]["dom"], stray))
    return w.forked(a.took, b.took), "%d old keys are erased and %d known, and %d keys of the next term are known" % (4 - w.held(K), w.exposed(K), w.exposed(s.K))


table([
    ("C56 C66", "f + 1 attestations are not sound for good", "one crash beside f corrupt members", one_crash),
    ("K52 T199", "one old vote and two keys finalize a skipped block", "the disk of the crashed member is read", the_example),
])
