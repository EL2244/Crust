"""Bytes of key generation and resharing for the stateless signers, at the busiest party in calm (proofs/stateless-keygen.md, section 5).

Run:  python3 stateless_keygen_costs.py

One list of messages is counted in two forms. The form of the code follows Tables 7 and 15 to 18 of specs/nunatak-stateless.md, and has to meet the stored rows of code/nunatak-stateless
to the byte. The form of the design follows sections 2 and 3 at N = 3f + 1: a value takes 23 bits, a hash 64 bytes and a tag 32, and numbers, counts, flags and windows are left out.
At four parties it has to equal the form of the code less a list of named differences. Above four, and for resharing and reports, it is a count alone.
Calm is read as in the code: all parties answer, the windows turn over all of them, and a party is handed the ends and final signatures of all others. The report at the first draw is
read as the hello of step 1. The purpose and the identity keys, which callers give, are not counted, nor are seeds and keys that follow from stored bytes.
The text has a party write list and bytes with its mark, its commits and its final state. The first row on stored bytes keeps them once, and the code keeps them twice.
"""
import json
import sys
from itertools import combinations
from math import ceil, log2
from pathlib import Path

EK = CT = 1568      # ML-KEM-1024
SIG, PK = 3309, 1952      # ML-DSA-65
H, KEY, TAG, DEGREE = 64, 32, 32, 16
PRODUCTS, RHO, T, S1 = 5635, 20, 1536, 1280      # values of steps 7, 9 and 10, and of R1 and R2
SET = (S1 + T) * 9      # values in a set of key tags (specification, section 4.1)


class Count:
    def __init__(s, n, code=False, value=None, framed=None):
        s.n, s.f, s.code, s.framed = n, (n - 1) // 3, code, code if framed is None else framed
        s.quorum, s.value = (n + s.f) // 2 + 1, value or (3 if code else 23 / 8)
        sets = list(combinations(range(n), n - s.f))
        s.own, s.shared = sum(0 in a for a in sets), sum(0 in a and 1 in a for a in sets)      # sets that hold one party, and two
        s.table = s.own * H
        s.item = s.frame(5) + H + CT + (s.shared + 1) * KEY      # contributions and a part
        s.hello = s.frame(2) + (n - 1) * EK + SIG
        s.header = s.frame(3) + s.table + (n - 1) * H + SIG
        s.list = s.frame(1) + (s.f + 1) * s.header
        s.held = s.list + (s.own + s.f * s.shared) * KEY      # list and bytes of a listed party
        s.tags = (n if code else n - 1) * TAG
        s.certificate = s.sigs(2 * s.f + 1) + PK * code + SIG
        size = [PRODUCTS * (c + 1) // n - PRODUCTS * c // n for c in range(n)]      # window c holds the parties c to c + 2f
        s.points = max(sum(size[(h - k) % n] for k in range(2 * s.f + 1)) for h in range(n))
        s.proof = s.frame(1) + (1 + 2 * ceil(log2(2 * s.points)) + 2) * DEGREE * s.value
        s.ends = s.values(3 * n * DEGREE)
        s.key_tags = 3 * (s.frame(8) + SET * s.value + TAG) + 3 * (s.frame(8) + H + TAG) if n == 4 else 0      # three sets and three hashes

    def frame(s, k): return k if s.framed else 0
    def values(s, k, vectors=1): return s.frame(4 * vectors) + k * s.value
    def sigs(s, k): return s.frame(1 + k) + k * SIG
    def windows(s, rounds): return s.frame(4 + 12 * s.n * rounds)

    def part_a(s, old=0):
        """Replies of steps 1, 2 and 4. Each reply names its request by a hash. A newcomer's hello holds a further key for each old party."""
        deal = s.frame(1) + (s.n - 1) * s.item + (s.header if s.code else s.table + SIG)
        return [H + s.frame(1) + x for x in (s.hello + old * EK, deal, SIG)]

    def part_b(s):
        """The points that go with the accept, and the replies of steps 7 to 10."""
        points = s.frame(1) + s.values(s.points, 2 * s.f + 1)
        replies = (s.frame(1) + SIG + points, s.proof + s.tags, s.ends + s.tags, s.values(PRODUCTS + RHO) + s.tags, s.values(T) + s.tags, SIG + s.frame(1))
        return [points] + [H + s.frame(1) + x for x in replies]

    def received(s):
        """Requests and the last delivery, without key tags, at a party that is not listed."""
        n, f, code = s.n, s.f, s.code
        if code:
            hellos, items, others = s.frame(1) + n * s.hello, s.list + s.frame(2) + (n - 1) * (s.header + s.item), n
        else:      # one key with all pairs; each item with its signature, the hashes of the other items, and the table or its hash
            hellos, others = (n - 1) * (EK + (n - 1) * H + SIG), n - 1
            items = (n - 1) * (s.item + SIG + (n - 2) * H) + (f + 1) * s.table + (n - 2 - f) * H
        opening = lambda k: f * (s.frame(1) + s.values(k)) + s.tags
        a = [0, hellos, items + s.windows(1)]
        b = [s.frame(1) + s.certificate + s.values(PRODUCTS) + s.windows(1), s.values(PRODUCTS) + s.windows(2), s.frame(1) + others * (s.frame(2) + s.proof + TAG),
             s.sigs(s.quorum) + s.frame(1) + (n - 1) * (s.frame(1) + s.ends + TAG), opening(PRODUCTS + RHO), opening(T)]
        names = [s.frame(1) + H] * 6 if code else [2 * H] * 2 + [3 * H] * 4      # what a request rests on: a view, or list and view and then windows and proofs
        return sum(a) + sum(b) + sum(names) + s.frame(34) * len(a + b) + s.frame(33) + s.sigs(others) + s.frame(2)

    def stored(s, key=S1, copies=1):
        """The writes of a listed party, without key tags, with this number of values for its part of the key. The design drops the certificate with the write of the commits."""
        n = s.n
        if s.code:      # head, name, parts, mark, commits, final state and digest
            return s.frame(7) + 3 * H + s.frame(1) + H + (n - 1) * (s.frame(2) + KEY) + s.frame(4) + 2 * s.held + s.certificate + s.sigs(s.quorum) + s.values(3 * PRODUCTS + RHO + T, 4) + s.sigs(n) + H
        return H + H + (n - 1) * KEY + copies * s.held + s.sigs(s.quorum) + s.values(key) + H + KEY + s.values(T) + s.sigs(n - 1) + 6 * H      # six writes, each with a digest

    def newcomer(s):
        """Replies of a new party of a resharing between committees of one size: part A, commit, points of R2, final signature."""
        return s.part_a(old=s.n) + [H + SIG, H + s.values(S1) + s.tags, H + SIG]

    def old(s, each=True):
        """Items of R1 and the word that the place is erased. Table 3 signs each item. A deal signs the hashes of all items once."""
        item = H + CT + s.values(S1)
        return H + (s.n * (H + item + SIG) if each else H + s.n * item + SIG)

    def report(s, old=0): return H + s.list + s.sigs(s.quorum) + s.hello + old * EK      # purpose, list, commits and hello (Table 2)
    def delta(s): return s.list + s.sigs(s.quorum) + s.values(S1) + SIG      # Table 3


bad = []


def check(name, holds, control):
    print("ok  " if holds and not control else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    bad.extend([] if holds and not control else [name])


rows = map(json.loads, (Path(__file__).resolve().parent / "../../../benchmarks/rows/stateless-four.jsonl").read_text().splitlines())
row = {r["what"]: r["value"] for r in rows if r["setting"].get("keys") == "generated"}
sent = lambda c: sum(c.part_a() + c.part_b())
keys = lambda c: 5377 + 3 * (S1 + T) * c.value + 3 * SET * c.value + 4 * H + 4 + 4 + H      # Table 7
code, narrow = Count(4, True), Count(4, True, 23 / 8)
print("The form of the code at four parties, against its rows. The controls take 23 bits a value.")
for name, what, count in (("sent", "bytes-keygen", lambda c: sent(c) + c.key_tags + H + 1),      # the code also answers the delivery
                          ("received", "in-bytes-keygen", lambda c: c.received() + c.key_tags),
                          ("stored", "store", lambda c: c.stored() + 3 * (2 + SET * c.value + H) + keys(c))):      # key tags lie on the disk and in the stored keys
    check(f"{name} {count(code):,} bytes", count(code) == row[what], count(narrow) == row[what])

print("\nThe form of the design at four parties, against that of the code with no framing and 23 bits a value. The controls leave out the first difference.")
d, c = Count(4), Count(4, True, 23 / 8, False)
for name, ours, theirs, more in (
        ("sent", sent(d), sent(c), {"hashes of items in the deal": 3 * H, "a fourth place for MACs": 4 * TAG}),
        ("received", d.received(), c.received(), {"the own hello": d.hello, "all keys for the pairs": 3 * (2 * EK - 3 * H), "listed headers twice": d.list, "the hash of the own item": 3 * H, "a table for its hash": d.table - H,
                                                  "the coordinator's key": PK, "the own proof": d.proof + TAG, "a fourth place for MACs": 2 * TAG, "one name a request": -10 * H, "the own final signature": SIG}),
        ("stored", d.stored(), c.stored(), {"list and bytes twice": d.held, "the certificate, with its key": d.certificate + PK, "replies for the share": (3 * PRODUCTS + RHO - S1) * d.value,
                                            "the own final signature for kd and rho": SIG - H - KEY, "the purpose, and two digests for six": H - 4 * H})):
    check(f"{name}: {ours:,.0f} bytes, and {theirs:,.0f} with " + "; ".join(f"{k} {v:+,.0f}" for k, v in more.items()), ours + sum(more.values()) == theirs, ours + sum(list(more.values())[1:]) == theirs)

C = [Count(n) for n in (4, 7, 10, 13)]
line = lambda name, f: print(f"{name:<66}" + "".join(f"{f(c) / 1e3:8.1f}" for c in C))
print(f"\n{'The form of the design, in kB':<66}" + "".join(f"{'N = ' + str(c.n):>8}" for c in C))
line("sent in part A", lambda c: sum(c.part_a()))
line("sent in part B", lambda c: sum(c.part_b()))
line("sent in both", sent)
line("  a report of commits, unasked, to one named coordinator", lambda c: c.report())
line("  a further copy of the hello in a report", lambda c: H + c.hello)
line("received", lambda c: c.received())
line("stored, with the share", lambda c: c.stored())
line("  with list and bytes twice", lambda c: c.stored(copies=2))
line("  with the replies in place of the share", lambda c: c.stored(3 * PRODUCTS + RHO))
line("resharing, sent by a new party on request", lambda c: sum(c.newcomer()))
line("  its report of commits, unasked, to one named coordinator", lambda c: c.report(c.n))
line("  list, commits, Delta and final signature, likewise", lambda c: c.delta())
line("  all three", lambda c: sum(c.newcomer()) + c.report(c.n) + c.delta())
line("resharing, sent by an old party", lambda c: c.old())
line("  with one signature on all items", lambda c: c.old(False))
line("the certificate in a mark", lambda c: c.certificate)
one = SET * d.value
print(f"rounds: key generation {len(d.part_a()) + len(d.part_b()) - 1} (the code's row has {row['rounds-keygen']}, with the answer to the delivery), resharing {len(d.newcomer())}")
print(f"the signer for four parties stores three pieces in place of the share: {d.stored(3 * (S1 + T)) / 1e3:.1f} kB")
print(f"its key tags, in kB: a set {one / 1e3:.1f}; sent {d.key_tags / 1e3:.1f}; stored {3 * one / 1e3:.1f}, or {5 * one / 1e3:.1f} beside a giver that lies on both its sets")
sys.exit(bool(bad))
