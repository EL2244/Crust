"""Bytes and rounds of two options of the masked session: fewer attempts, and a signer on the coordinator's machine that answers first.

A remote signer sends K / M responses in the plain order and K / M^2 if it is asked only where the local signer accepted.
A failed session is repeated, and its commitments take one more round unless spare ones wait.
Run: python3 schedules.py
"""
import random
from _table import LEVEL, control, row, rows


def answered(r, first):
    """The share of attempts that a remote signer answers."""
    return r.M**-(2 if first else 1)


def session(r, K, first):
    """(chance of failure, mean kB sent, of which after the message in a session that signs at once)."""
    k, l = LEVEL[r.level]["k"], LEVEL[r.level]["l"]
    fail = (1 - r.c * r.M**-r.t)**K
    ahead, after = 128 + 320 * k * K, 48 + (K + 7) // 8 + 736 * l * K * answered(r, first)
    return fail, (ahead + after) / (1 - fail) / 1000, after / 1000


for name in ("STOCK_65", "STOCK_87"):
    print(f"{name}: T of N | K | kB sent, plain | local signer first | saved | after the message in a session that signs at once, plain | local signer first")
    for r in rows(name):
        a, b = session(r, r.K, False), session(r, r.K, True)
        print(f"{r.cell} | {r.K} | {a[1]:.1f} | {b[1]:.1f} | {100 * (1 - b[1] / a[1]):.0f}% | {a[2]:.1f} | {b[2]:.1f}")
print("small sessions, STOCK_65: T of N | K | failed | kB sent, plain | local signer first | rounds | rounds with spare commitments")
for t, n, K in ((2, 3, 6), (3, 5, 28), (4, 5, 78), (5, 5, 89)):
    r = row("STOCK_65", t, n)
    f, a, _ = session(r, K, False)
    print(f"{r.cell} | {K} | {f:.3f} | {a:.1f} | {session(r, K, True)[1]:.1f} | {(2 + f) / (1 - f):.2f} | {2 / (1 - f):.2f}")
print("two signers in one round: set | T of N | K | kB sent | rounds | rounds with spare commitments")
for name in ("STOCK_65", "STOCK_87"):
    for n in (2, 3, 5):
        r = row(name, 2, n)
        for K in (3, 4, 6, r.K):
            f, a, _ = session(r, K, False)
            print(f"{r.level} | {r.cell} | {K} | {a:.1f} | {(1 + f) / (1 - f):.2f} | {1 / (1 - f):.2f}")
g, r = random.Random(3), row("STOCK_65", 3, 5)
count = lambda tests: sum(all(g.random() < 1 / r.M for _ in range(tests)) for _ in range(200000)) / 200000
assert abs(count(2) / answered(r, True) - 1) < 0.02 and abs(count(1) / answered(r, False) - 1) < 0.02
print("a simulation agrees within 2% on the share of attempts that a remote signer answers")
control("the plain order answers more", count(1) / answered(r, True) > 2)
