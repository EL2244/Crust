#!/usr/bin/env python3
"""Hybrid keys that differ around one static SHRINCS part (Chapter 5, Appendix D).

    python3 hidden_reuse.py
"""

import math
import statistics
from collections import Counter

from combiners import COMBINERS, S, forge, public, rand, secret, sign

KEYS = [public + rand(66) for _ in range(4)]  # four addresses; random bytes stand for their EC keys
SIGHASHES = [rand(32) for _ in KEYS]  # one transaction that spends all four


def spend(file_under):
    """The SHRINCS signatures of a wallet that keeps one state for each value of file_under(key)."""
    states = Counter()
    for key, sighash in zip(KEYS, SIGHASHES):
        states[file_under(key)] += 1
        yield sighash, S.shrincs_sign(sighash, b"", secret, states[file_under(key)] - 1, None)


def position(signature):
    """Which one-time key made a stateful signature: its height and index, both sent in the clear."""
    depth = S.FXMSS_HEIGHT - signature[0]
    return signature[:1] + signature[17 : 17 + S.ceildiv(min(depth, S.FXMSS_INDEX_BITS), 8)]


def reused(signatures):
    """Do two different stateful signatures, valid under one SHRINCS key, have the same position?"""
    return len(set(map(position, signatures))) < len(set(signatures))


print("1. Four inputs, whose hybrid keys share their SHRINCS part\n")
for name, file_under in (("the whole key", lambda key: key), ("the SHRINCS part", lambda key: key[:48])):
    seen = list(spend(file_under))
    assert all(S.shrincs_verify(sighash, signature, b"", public) for sighash, signature in seen)
    alarm = reused([signature for _, signature in seen])
    assert alarm == (name == "the whole key")
    print(f"State filed under {name}: all four SHRINCS parts verify, and the check finds {'a' if alarm else 'no'} reuse.")
    if alarm:
        target = rand(32)
        expected, forgery, hashes = forge(seen, target)
        assert S.shrincs_verify(target, forgery, b"", public) and not S.shrincs_verify(rand(32), forgery, b"", public)
        print(f"  A forged SHRINCS part is expected in 2^{expected:.1f} hashes.", end=" ")
        print(f"One that verifies was found in 2^{math.log2(hashes):.1f}.")

works = []
for _ in range(201):
    messages = [rand(32) for _ in KEYS]
    works.append(forge([(m, S.shrincs_sign(m, b"", secret, 0, None)) for m in messages], None)[0])
assert abs(statistics.median(works) - 18.5) < 1  # the median in ../shrincs/wots_reuse.out
print(f"Over 201 other transactions, the median expected work is 2^{statistics.median(works):.1f} hashes,", end=" ")
print(f"and {sum(work < expected for work in works)} need less than this one.")

print("\n2. Two such hybrids in one script, signing one sighash from one state, each with its own EC nonce\n")
for combiner in COMBINERS:
    alarm = reused([sign(combiner, SIGHASHES[0])[0] for _ in range(2)])
    assert alarm == (combiner != "concatenated")
    print(f"{combiner:16}{'reuses the one-time key' if alarm else 'one SHRINCS signature serves both'}")
