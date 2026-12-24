"""Mean sessions for a first message beside parties that spoil each session unseen.

The coordinator draws a uniform signer set for each session. With b spoilers a set is clean with chance
C(N - b, T) / C(N, T), and a clean session signs with chance 1 - fail. This is a model and no bound.
Run: python3 spoilers.py
"""
import math
import random
from _table import control, row, rows


def sessions(r, form, b):
    return math.comb(r.n, r.t) / math.comb(r.n - b, r.t) / (1 - r.session(form)[1])


for name, form in [("STOCK_65", "masked"), ("STOCK_65", "flags"), ("STOCK_87", "flags"), ("ESTIMATES_65", "flags"), ("ESTIMATES_87", "flags")]:
    print(f"{name} {form}: T of N | no spoiler | one | N - T")
    for r in rows(name):
        if r.n > r.t:
            print(f"{r.cell} | {sessions(r, form, 0):.2f} | {sessions(r, form, 1):.1f} | {sessions(r, form, r.n - r.t):.1f}")


def simulate(r, b, runs=20000):
    g, ok, total = random.Random(1), 1 - r.session("flags")[1], 0
    for _ in range(runs):
        while True:
            total += 1
            if min(g.sample(range(r.n), r.t)) >= b and g.random() < ok:
                break
    return total / runs


r = row("ESTIMATES_65", 3, 5)
assert abs(simulate(r, 2) / sessions(r, "flags", 2) - 1) < 0.03
print("a simulation agrees within 3% at 3 of 5 with two spoilers")
control("one spoiler fewer in the simulation", abs(simulate(r, 1) / sessions(r, "flags", 2) - 1) > 0.5)
