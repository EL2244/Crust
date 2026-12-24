#!/usr/bin/env python3
# python3 calc/seeds/epoch_terms.py
# The terms of Seed.epoch_real (lean/Seed/Statement/EpochReal.lean) that stand beside the advantages, at the specification's sizes,
# for processes that do not restart: the bounds for the message, for seeds and for roots, and the number of IND-CCA terms.
import os, sys
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
from math import comb, log2

KEY, SEED, DIGEST = 2.0**256, 2.0**512, 2.0**384
CHECK, FAIL, SPREAD = 3329.0**-36, 2**-174.8, 2.0**-249


def terms(n, f, q, rounds, views, processes, parties):
    sets = comb(n, f + 2)
    split = (q + processes * n) * sets * CHECK
    split2 = (q + 2 * n * rounds) * max(sets, comb(n + 1, 2 * f + 2)) * CHECK
    # The keys phase: collisions, failures, guessed keys, guessed batch seeds, spread.
    q3, links = (3 * n + 1) * q, (f + 1) * n * (n - 1)
    phase = split2 + ((n + 1) ** 2 * (2 * q3 + 26 * rounds) + 2) ** 2 / DIGEST + links * FAIL \
        + 2 * links * (2 * q3 + 2 * (n + 1) ** 2 * rounds) / KEY + 4 * q3 / KEY + 2 * q3 * SPREAD
    # The session: the same kinds of term, and guessed seeds of processes and parties.
    calls, dealt, keys = (4 * n + 2 * views + 1) * q, 2 * n * processes, processes + parties
    tries = 6 * calls + (n + 2) ** 2 * rounds
    session = ((n + 2) * 6 * calls + 9 * (n + 1) ** 2 * rounds + 2) ** 2 / DIGEST + (dealt + 2 * keys) * FAIL \
        + dealt * keys / SEED + (4 * dealt + 2 * parties) * tries / KEY + 12 * calls * SPREAD \
        + (calls + processes) / KEY + (calls + parties) * parties / SEED
    hop = phase + 3 * split + 4 * session + q / KEY + q / 3329.0**21
    message = hop + split2 + (2.0**-261 + 2 * FAIL + 4 * q / KEY) / (1 - 0.9 / 2**83)
    return message, 2 * hop, 2 * phase + 3 * split + 4 * session, 4 * dealt + links + 2


for n, f, q, rounds, views, processes, parties in [
    (128, 42, 64, 43, 512, 2.0**39, 2.0**20), (128, 42, 64, 43, 2**14, 2.0**39, 2.0**20),
    (25, 8, 64, 30, 64, 25 * 2.0**20, 25), (25, 8, 128, 30, 64, 25 * 2.0**20, 25),
    (25, 8, 170, 30, 64, 25 * 2.0**20, 25), (25, 8, 175, 30, 64, 25 * 2.0**20, 25),
]:
    m, s, r, c = (log2(x) for x in terms(n, f, 2.0**q, 2.0**rounds, views, processes, parties))
    print(f"N = {n}, 2^{q} calls, 2^{rounds} rounds, {views} keyed views, 2^{log2(processes):.1f} processes: "
          f"message 2^{m:.1f}, seeds 2^{s:.1f}, roots 2^{r:.1f}; 2^{c:.1f} IND-CCA terms")

# A view named late (Seed.epoch_late_bound): the views times the bounds for message and root, at twice the calls if few are starts.
m, _, r, _ = terms(25, 8, 2 * 2.0**170, 2.0**30, 64, 25 * 2.0**20, 25)
print(f"N = 25, 2^170 calls, 64 keyed views, a view named late: message 2^{log2(64 * (m + r)):.1f}")
