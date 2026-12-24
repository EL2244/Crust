#!/usr/bin/env python3
"""Can the channel's pre-signer be made to use a one-time key on two digests? (Appendix A)

Run: python3 key_reuse.py

An exhaustive search over signing, disk writes, crashes, splices and rollbacks,
for runs of up to four signed commitments. A template is (commitment number,
funding output, contents). It stands for the commitment, its scripts and its
HTLC transactions, with the derived keys and the txid left blank.
For K, which signs at broadcast, read each template as a transaction: a fee bump
signs a new one for the same commitment, as a splice does.
The last row is safe by construction, since here the template is the signed
message. one_time_key.py tests that assumption on serialized transactions.
"""

from collections import deque

SIGNATURES = 4
RULES = [  # name, one-time key, write to disk before sending, deterministic signing
    ("U or K, index = commitment number", lambda t, counter: t[0], True, True),
    ("U, the same, new key for each funding", lambda t, counter: t[:2], True, True),
    ("U or K, state written after sending", lambda t, counter: counter, False, True),
    ("U or K, state written before sending (*)", lambda t, counter: counter, True, True),
    ("E, derived from the commitment number", lambda t, counter: t[0], True, True),
    ("E, template omits the funding output", lambda t, counter: (t[0], t[2]), True, True),
    ("E, whole template, randomized signing", lambda t, counter: t, False, False),
    ("E, whole template, deterministic (*)", lambda t, counter: t, False, True),
]
EVENTS = [(), ("crash",), ("splice",), ("crash", "splice"), ("rollback",)]
EXPECTED = "--RRR", "----R", "-R-RR", "----R", "--RRR", "--RR-", "-R-RR", "-----"  # R marks a reuse


def reuses(key, write_first, deterministic, events):
    """Does some run release two different digests under one one-time key?"""
    first = ((0, 0, 0), 0)  # the last template signed, and the counter
    start = (first, first, frozenset([first]), ())
    seen, queue = {start}, deque([start])
    while queue:
        memory, disk, backups, released = queue.popleft()
        if len(set(released)) > len({k for k, _ in released}):
            return True
        (number, funding, contents), counter = memory
        moves = [(memory, memory, backups | {memory}, released)]
        if "crash" in events:
            moves.append((disk, disk, backups, released))
        if "rollback" in events:
            moves += [(b, b, backups, released) for b in backups]
        templates = [(number + 1, funding, c) for c in (0, 1)]
        if "splice" in events:
            templates.append((number, funding + 1, contents))
        for t in templates if len(released) < SIGNATURES else ():
            new, digest = (t, counter + 1), (t, None if deterministic else len(released))
            stored = new if write_first else disk
            moves.append((new, stored, backups | {stored}, released + ((key(t, counter), digest),)))
        queue.extend(set(moves) - seen)
        seen.update(moves)
    return False


print(f"{'':46}" + "".join(f"{h:14}" for h in ("no faults", "crash", "splice", "both", "rollback")))
for (name, *rule), expected in zip(RULES, EXPECTED, strict=True):
    found = [reuses(*rule, e) for e in EVENTS]
    print(f"{name:46}" + "".join(f"{'REUSE' if f else 'safe':14}" for f in found))
    assert "".join("-R"[f] for f in found) == expected
print("\n(*) the rules of Appendix A")
