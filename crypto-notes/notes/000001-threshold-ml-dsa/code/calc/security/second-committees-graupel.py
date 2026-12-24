#!/usr/bin/env python3
# Graupel beside second committees (proofs/second-committees.md, section 5), on small models: python3 calc/security/second-committees-graupel.py
# The opening key is one value modulo a prime, and there are no messages, ciphertexts or signatures. A session "signs" if the parts released in it and the adversary's own values give that key.
# Parts 1 and 3 follow one move each, and parts 2 and 4 try all cases of a model. Each check has a control that must come out the other way.
# variants/second_graupel_sized.py plays these moves on messages, at the sizes of the specification.
import hashlib, itertools, random
from collections import Counter

P = 2**61 - 1
rnd = random.Random(1)
def lag(S, i, x=0, p=P):
    n = d = 1
    for j in S:
        if j != i: n, d = n * (x - j) % p, d * (i - j) % p
    return n * pow(d, -1, p) % p
def at(points, x, p=P): return sum(lag(list(points), i, x, p) * y for i, y in points.items()) % p
def deal(secret, T, N):
    c = [secret] + [rnd.randrange(P) for _ in range(T - 1)]
    return {i: sum(a * pow(i, k, P) for k, a in enumerate(c)) % P for i in range(1, N + 1)}
def expect(name, got, want):
    print("%-84s %s" % (name, got)); assert got == want, name

# 1. A second dealer copies the group key of a dealt key, so kid is the same under its own committee.
class Host:                                                   # the records and approvals of honest party 1
    def __init__(self, rules): self.rules, self.records, self.approvals = rules, {}, set()
    def write(self, place, kid, number, share):
        if "one record" not in self.rules or all((kid, number) != r[:2] for r in self.records.values()): self.records[place] = kid, number, share
    def name(self, place, S, msg): return place if "with the record" in self.rules else None, self.records[place][0], S, msg
    def approve(self, place, S, msg):                         # a request names a record that the host holds
        if place in self.records: self.approvals.add(self.name(place, S, msg))
    def part(self, place, S, msg):                            # C7 on a batch under this record
        return lag(S, self.records[place][1]) * self.records[place][2] % P if self.name(place, S, msg) in self.approvals else None
def copied_key(rules, approved="K*"):                         # the false record has the number 1 or 2
    out = []
    for number in (1, 2):
        ok = rnd.randrange(P); sh = deal(ok, 2, 3); host = Host(rules)              # party 2 is corrupt
        host.write("K", "kid", 1, sh[1]); host.write("K*", "kid", number, 12345)
        host.approve(approved, (1, 2), "m")
        part = host.part("K", (1, 2), "m")
        out.append(part is not None and (part + lag((1, 2), 2) * sh[2]) % P == ok)
    return out
expect("copied group key at number 1 or 2, no duty on hosts: signs with no approval for K", copied_key(()), [True, True])
expect("  control, approvals kept with their record", copied_key(("with the record",)), [False, False])
expect("  one record for each kid and number stops the copy at the own number alone", copied_key(("one record",)), [False, True])
expect("  under both rules an approval for K signs", copied_key(("with the record", "one record"), "K"), [True, True])

# 2. The gate. Each honest holder is told up to two requests, all toward corrupt targets. The model has no tags: with the gate a holder deals only if all of S approve or are corrupt,
# which is agreement, so the first three lines restate the argument on moves in the proof of Theorem 5.1, and the controls carry the move.
def leaks_unagreed(T, N, c, gate):
    reqs = [(S, t) for S in itertools.combinations(range(1, N + 1), T) for t in (0, 1)]
    honest = range(c + 1, N + 1)
    options = [[None] + [r for r in reqs if i in r[0]] for i in honest]
    for told in itertools.product(*[list(itertools.combinations_with_replacement(o, 2)) for o in options]):
        appr = {r: {i for i, t in zip(honest, told) if r in t} for r in reqs}
        if any(len(a) + c >= T for a in appr.values()): continue          # agreed: the key is not protected
        dealt = {i for r, a in appr.items() for i in a if not gate or all(j <= c or j in a for j in r[0])}
        if len(dealt) + c >= T: return True
    return False
for T, N, c in [(2, 3, 0), (3, 4, 1), (3, 4, 0)]:
    expect("%d of %d, %d corrupt: key leaks with no agreed move, with the tags of step 2" % (T, N, c), leaks_unagreed(T, N, c, True), False)
expect("  control, 2 of 3, no tags among old parties", leaks_unagreed(2, 3, 0, False), True)
expect("  control, 3 of 4, 1 corrupt, no tags among old parties", leaks_unagreed(3, 4, 1, False), True)

# 3. An early holding. Old 2 of 3 with S = {1, 2}: dealer 1 has a run, honest dealer 2 has none. New 2 of 3: party 1 is honest, 2 is corrupt.
def stream(key, name): return int.from_bytes(hashlib.sha256((key + name).encode()).digest(), "big") % P
tag = lambda key, rid: stream(key, "dealt" + rid)
def early(dealt_tag, fallen=False):
    ok = rnd.randrange(P); sh = deal(ok, 2, 3)
    k1, k2 = str(rnd.random()), str(rnd.random())             # keys of new party 1 toward dealers 1 and 2, both hidden
    if dealt_tag:                                             # the coordinator gets the tag of dealer 1 free, and tries other tags and keys that it knows
        tries = [tag(k1, "rid"), tag(k2, "another rid")] + [tag(k, "rid") for k in ["key toward new party 2"] + [k2] * fallen]
        if not any((t1, t2) == (tag(k1, "rid"), tag(k2, "rid")) for t1 in tries for t2 in tries): return "no store"
    x1 = (stream(k1, "point") + stream(k2, "point")) % P       # step 4 reads streams alone
    own = (7 * x1 + stream(k1, "blind") + stream(k2, "blind")) % P
    lists = {1: own}; lists.update({i: at({0: 5, 1: own}, i) for i in (2, 3)})      # made by the coordinator
    stored = lists[1] == own and lists[3] == at({1: lists[1], 2: lists[2]}, 3) and at({1: lists[1], 2: lists[2]}, 0) < 2**20   # R3 to R5
    part = lag([1, 2], 1) * x1 % P                             # what a session with signers {1, 2} shows now
    # Later dealer 2 falls (its share and k2 show), dealer 1 passes step 2 and deals through its stream.
    h = at({0: lag([1, 2], 1) * sh[1] % P, 1: stream(k1, "point")}, 2)
    rest = (lag([1, 2], 2) * h + lag([1, 2], 2) * sh[2] - lag([1, 2], 1) * stream(k2, "point")) % P
    return stored, (part + rest) % P == ok
expect("with no tags on a dealing, an early store passes R3 to R5, and its part fits the key later", early(False), (True, True))
expect("  control, new parties test a tag of each dealer", early(True), "no store")
expect("  the same test passes on the tag of dealer 1 once the key of dealer 2 shows", early(True, True), (True, True))

# 4. All new parties fall, and at most one old share is dealt or shown. One model over GF(5) gives the view: streams, pads, strings on the wire and a fallen share.
def shown(ok, deals, falls, p=5):
    c, places = Counter(), list(itertools.product((1, 2), (2, 3)))          # dealer and new party; party 1 reads streams
    w = {(j, i): (lag([0, 1], 0, i, p) * lag([1, 2], j, 0, p), lag([0, 1], 1, i, p)) for j, i in places}
    for a, s1, s2, *pads in itertools.product(range(p), repeat=7):
        share, s = {1: ok + a, 2: ok + 2 * a}, {1: s1, 2: s2}
        wire = [(w[j, i][0] * share[j] + w[j, i][1] * s[j] + x) % p if j in deals else 0 for (j, i), x in zip(places, pads)]   # step 3, or the coordinator's string
        c[(s1, s2, *pads, *wire, *(share[j] % p for j in falls))] += 1
    return c
same = lambda deals, falls: shown(0, deals, falls) == shown(1, deals, falls)
expect("no dealing and a fall, or one dealing: the view is free of the key", same((), (2,)) and same((1,), ()), True)
expect("  control, a dealing of dealer 1 and the fall of dealer 2", same((1,), (2,)), False)
expect("  control, both dealings", same((1, 2), ()), False)
print("bytes of the tags named dealt at a new party, T = 17 and 67:", 32 * 17, 32 * 67)
