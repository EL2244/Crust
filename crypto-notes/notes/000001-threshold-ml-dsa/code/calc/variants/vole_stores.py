#!/usr/bin/env python3
"""The bytes of proofs/glaze-vole.md that read no row of parameters: a message, a batch, a start, the set-up, and the sums at Wolverine's parameters as a control.
Run: python3 vole_stores.py   (a second)

The counts are those of _vole_bytes.py. A call takes 1.58 blocks, the limit for large blocks, and a pool has 1,000 blocks. No level of LPN is computed here.
A digit of a key names a set of elements of K, so it may cross the coordinates of 44 bits.
Control: the count of the sums returns a published rate, and misses it with one field changed.
"""
import sys
from math import e

import _vole_bytes as V
from _vole_bytes import EL, KE, MAIN, PRIVATE, Code

OVER, BLOCKS = 1 / (1 - 1 / e), 1000
own = V.message()[1] + V.SEED + V.NAME
store = {f: V.correlations(f, OVER, BLOCKS) for f in ("pairwise", "shared")}
print("1. A message to one verifier, with no path: %.0f B, of which differences %.0f, check %.1f, and salt, tag and share %.0f; its own part in the shared form %.0f B" % (sum(V.message()), *V.message(), own))
print("correlations for a call and partner, each way: %.2f kB, or %.2f in the shared form" % (store["pairwise"] / 1e3, store["shared"] / 1e3))
for depth in (2, 5, 7, 9):
    path = V.DIGEST * depth + (V.DIGEST + V.NAME) * OVER
    print("blocks of up to %d attempts: path, roots and names %.2f kB; sent for a call %.1f kB a verifier, or in the shared form %.1f once and %.1f a verifier" % (
        2 ** depth, path / 1e3, (sum(V.message()) + path + store["pairwise"]) / 1e3, (sum(V.message()) + V.NAME - own + path) / 1e3, (own + store["shared"]) / 1e3))
print("2. A batch %.1f kB, %.1f from the verifier, %.0f%% in the sums of the trees; %d slices, or %d in the shared form; a private batch %.1f kB" % (
    sum(V.batch()) / 1e3, V.batch()[0] / 1e3, 100 * V.sums(MAIN) / sum(V.batch()), V.slices("pairwise"), V.slices("shared"), sum(V.batch(PRIVATE, MAIN)) / 1e3))
print("memory for a partner: an expanded batch %.1f MB, transfers %.1f MB, kept strings of a batch %.0f and %.0f kB" % (
    MAIN.outputs * (EL + 2 * KE) / 1e6, 16 * MAIN.transfers * 64 / 1e6, *(x / 1e3 for x in V.kept(MAIN))))
mean, receiver, sender = V.setup()
print("3. Set-up %.2f MB each way: half of the base transfers %.2f, a start %.2f (its check %.1f kB), a run %.3f (its trees %.1f kB); the receiver of the base transfers sends %.2f, the sender %.2f" % (
    mean / 1e6, sum(V.base()) / 2e6, sum(V.start()) / 1e6, 221 * KE / 1e3, V.RUN / 1e6, 32 * 640 / 1e3, receiver / 1e6, sender / 1e6))
print("at 12, 16 and 24 partners %.0f, %.0f and %.0f MB; with no start %.0f MB at 16" % (*(n * mean / 1e6 for n in (12, 16, 24)), 16 * (mean - sum(V.start())) / 1e6))
print("a start on digits of 8 bits %.2f MB; on one position a tree and five more, as one check for all trees would take, %.2f MB; half of the sums is %.0f%% of a batch" % (
    sum(V.start(digit=8)) / 1e6, (sum(V.start()) - 220 * (5 * MAIN.trees - 5) * EL) / 1e6, 50 * V.sums(MAIN) / sum(V.batch())))

near = lambda a, b, tol: abs(a / b - 1) < tol
# Wolverine's extension (Weng 2024, Tables 2.1 and 2.2): 1,319 trees of depth 13 with nodes of 16 bytes, a prime of 61 bits, and 0.42 bit for a correlation.
wolverine = lambda seed: 8 * (V.sums(Code(1319, 1319 * 2 ** 11), seed, 61 / 8) + 2 * 1319 * 61 / 8) / (10805248 - 589760 - 1319 - 1)
print("4. The sums at Wolverine's parameters: %.2f bit for a correlation" % wolverine(16))
checks = [("both lengths are primes with P as a primitive root, and the longer is the largest for its transform", V.primitive(PRIVATE.length) and V.length(12) == MAIN.length),
          ("Wolverine's 0.42 bit returns within 5%", near(wolverine(16), 0.42, 0.05)), ("control: with nodes of 32 bytes it misses", not near(wolverine(32), 0.42, 0.05))]
for name, ok in checks:
    print("ok  " if ok else "FAIL", name)
sys.exit(0 if all(ok for _, ok in checks) else 1)
