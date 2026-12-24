#!/usr/bin/env python3
"""The engine for the coins alone (sections 5 and 6 of specs/pingo.md), on the seeds of the tests.

Run: python3 engine.py ../../shared/vectors/engine.txt   It forms each line and exits 0 if all agree.
"""
import sys
from itertools import combinations

from base import H, OFFLINE, Meter, group, judge, num, numbers, short
from coins import Coins
from values import Signers

PARTIES, F, CHAIN, FAR = range(2, 7), 2, 12, 5376  # the rows for 5 of 7 in Table 1


def sigma(G): return H("test", b"\1", group(G)).read(32)


def lines():
    for G in sorted((G for size in (2, 3) for G in combinations(PARTIES, size)), key=lambda G: num(group(G))):
        yield f"seed of the group {num(group(G))}", sigma(G).hex()
    for active, blocks, K in (5, 300, 1), (3, 3, 100):
        name, pid, meter = f"{active} active, {blocks} blocks of {K}", bytes([active]) * 64, Meter()
        turns = 5 if active < 5 else 1
        coins = Coins(Signers(PARTIES, F, sigma), pid, [[(b % turns + a) % 5 for a in range(active)] for b in range(blocks)], K, CHAIN, FAR)
        meter.begin(OFFLINE)
        to = b""
        for sent, replies in coins:
            meter.round(range(5), to, sent)
            to = replies
        meter.round(range(5), to)
        yield name + ", pid", pid.hex()
        yield name + ", transcript", meter.transcript()
        yield name + ", digest of the run", coins.g.hex()
        yield name + ", masked coins", short(numbers(*coins.d))
        yield name + ", masks", str(coins.rho[-1].tolist())


if __name__ == "__main__":
    judge(sys.argv[1], lines())
