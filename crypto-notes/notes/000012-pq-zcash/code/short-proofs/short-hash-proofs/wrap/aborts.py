#!/usr/bin/env python3
# aborts.py: the probability that an honest prover of Wrap finds no nonce, for the shapes in shapes/wrap.txt.
import os
from math import log, log1p, log2

H = os.path.dirname(os.path.abspath(__file__))
# log2 of the padded number of calls in the table, from run.out
CALLS = {"wrap": 10, "wrap-classes": 10, "wrap-448": 10, "wrap-528": 10, "wrap-480": 10}
CALLS.update({"double": 8, "pair": 11, "pair-double": 9})
miss = lambda g: 2 ** (32 * 2**g * log1p(-(2.0**-g)) / log(2))  # 32 * 2^g tries all fail

print("name | rounds with an unsent nonce, log2 of failure in one of them | log2 of failure before the positions")
for line in open(H + "/shapes/wrap.txt"):
    name, shape, rows = line.split()
    k1, q, tops, height, *_, gq = list(map(int, shape.split(",")))[:11]
    unsent = "-"
    if name in CALLS:  # the inner wraps have fewer rounds
        l, row_bits = CALLS[name], (int(rows) - 1).bit_length()
        # E3 in layer 6; E2 in five layers, ten rounds H in each, and the last sumchecks; six tails and five rounds S
        rounds = {6: l, 5: 5 * l + 60 + row_bits + 4, 4: 6 + 5}
        unsent = "%d, %.1f" % (sum(rounds.values()), log2(sum(m * miss(g) for g, m in rounds.items())))
    below = (tops / 2 ** (tops - 1).bit_length()) ** q  # all q positions fall below n
    print(name, "|", unsent, "| %.1f" % (-(2 ** (32 - gq)) * below / log(2)))
