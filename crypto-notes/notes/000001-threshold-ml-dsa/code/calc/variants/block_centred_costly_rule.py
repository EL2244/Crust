"""The centred row of a block: a rule that hides a solver gives the key away (lean/Block/Signer/Statement.lean; ideas/test-hidden/fewer-attempts.md).

Run:  python3 block_centred_costly_rule.py   (under a minute)

Key and pick are those of block_centred_inputs.py, and the signer is the ideal one: it opens w, picks under the rule, takes a challenge and answers only if this is the challenge of its pick.
The rule reads the file, the matrix and row 0 of w, draws nothing and calls no hash, as Theorem A' of proofs/block-sessions.md asks. The file names t and a number i.
The rule finds the short s1, s2 with A s1 + s2 = t and returns u = 0 or 1000 by bit i of s1. Here the rule reads the key in place of t and this search, which no cheap rule can run.
The caller picks as if u = 0, hands in this challenge and sees whether an answer comes.
"""
import math
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _block_centred import Key, P, make, np

unit = np.eye(256, dtype=np.int64)[0]
named = lambda i: make(unit, 0 * unit, np.frombuffer(i.to_bytes(2, "big").ljust(512, b"\0"), np.int8))
bit = lambda K, i: (int(K.s1[i // 4] + 4) % 8380417 >> i % 4) & 1


class Costly(Key):
    def centring(K, file, row): return 1000 * unit * bit(K, int.from_bytes(file[512:514], "big"))


def read(K, n):
    """How many of n bits across s1 the caller reads rightly and how many answers come, with one block and one attempt for each try."""
    g, right, answers, tries = np.random.default_rng(7), 0, 0, 0
    for i in range(0, 53 * n, 53):
        mine = None
        while mine is None:
            tries += 1
            W, mu = g.integers(0, P, 768).tobytes(), K.mu(b"\0\0try %d" % tries)
            mine = K.chosen(mu, W, named(i), u=(0 * unit).tobytes())
        pick = K.chosen(mu, W, named(i))
        answered = pick is not None and pick["ct"] == mine["ct"]
        right, answers = right + (bit(K, i) != answered), answers + answered
    return right, answers, tries


N = 96
good = True
for label, K, want in (("a rule that hides a solver", Costly(1, 4), lambda r, a: r == N), ("control, the cheap rule of the toy", Key(1, 4), lambda r, a: a == N and r < N)):
    right, answers, tries = read(K, N)
    good &= want(right, answers)
    print(f"{'ok  ' if want(right, answers) else 'FAILED'} {label}: {right} of {N} bits of s1 read rightly, {answers} answers in {tries} attempts")
print(f"     all of s1 has {4 * 1280} such bits, at one block and 33 calls of the hash for each: 2^{math.log2(33 * 4 * 1280):.1f} calls")
sys.exit(0 if good else 1)
