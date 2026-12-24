"""Parameter sets 1 (two rounds a session) and 2 (accept bits first) of Rime under the option of fewer attempts:
the least bytes within a mean number of rounds, as in ideas/across/small-groups.md, the two sets at equal rounds, and what lowers these cells.

A key has one set and one K, above T and at most the row's. Messages have the lengths of Table 2 in specs/rime.md, less the message and its context.
The coordinator opens one session at a time and wants the first four attempts that all flagged. Rounds count from the message on.
A repeat takes one more round for new commitments, or none on spare ones. One spare session serves, if the next Commit runs beside the Reveal that takes it.
'Remote' is what the other signers send in set 1 if one signer runs beside the coordinator and answers first (wanted attempts, from T = 3 on).
'In turns' is the share T/N: all N are willing to approve, and all sets of T sign in turn.
Run: python3 cells.py
"""
import copy
import random
import re
from math import comb
from pathlib import Path
from _table import control, row, rows


def price(r, s, K, want=4):
    """Means for one signature in set s, in kB, rounds and sessions."""
    x = copy.copy(r)
    x.K, x.more = K, [K]
    _, fail, sent, rounds = x.session("masked" if s == 1 else "flags")
    if want < 4:
        joint = [comb(K, j) * r.M**(-r.t * j) * (1 - r.M**-r.t)**(K - j) for j in range(K + 1)]
        fail = sum(y * (1 - r.c)**min(j, want) for j, y in enumerate(joint))
        sent, rounds = (176 + 1920 * K + (K + 7) // 8 + 3680 * sum(y * min(j, want) for j, y in enumerate(joint))) / (1 - fail), (3 - joint[0] + fail) / (1 - fail)
    n = 1 / (1 - fail)
    asked = 227 + 112 * r.t + 1920 * K + (s == 2) * (64 + (K + 7) // 8) * (1 - (1 - r.M**-r.t)**K)
    return dict(s=s, K=K, sessions=n, rounds=rounds, spare=rounds - fail * n, sent=sent / 1e3, after=(sent - 128 - 1920 * K) / 1e3, got=asked * n / 1e3,
                remote=f"{sent / 1e3 - 3.68 * K * n * (r.M**-1 - r.M**-2):.1f}" if s == 1 and r.t > 2 else "-")


def best(r, s, most, how, top=None, want=4):
    """The size of session that sends least within 'most' rounds, or None."""
    sizes = range(r.t + 1, (top or (r.K if s == 1 else r.more[0])) + 1)
    return min((x for x in (price(r, s, K, want) for K in sizes) if x[how] <= most), key=lambda x: x["sent"], default=None)


def play(r, s, K, want=4, response=3680, remote=False, runs=40000):
    """kB that one signer sends and rounds on spare commitments, from coins."""
    g, sent, rounds = random.Random(K), 0, 0
    for _ in range(runs):
        signed = False
        while not signed:
            flags = [[g.random() < 1 / r.M for _ in range(r.t)] for _ in range(K)]
            common = min(sum(map(all, flags)), want if s == 2 else K)
            sent += 128 + 1920 * K + 48 + (K + 7) // 8 + response * (common if s == 2 else sum(f[0] and (f[1] or not remote) for f in flags))
            rounds += 2 + (s == 2 and common > 0)
            signed = any(g.random() < r.c for _ in range(common))
    return sent / runs / 1e3, rounds / runs


show = lambda x: "-" if x is None else f"{x['sent']:.1f} (K {x['K']}, {x['spare']:.2f}, {x['sessions']:.2f}, {x['got']:.1f})"
print("1. On spare commitments: T of N | at most these rounds | set 1 | set 2, each as kB sent (K, rounds, sessions, kB received) | the set that sends less | its bytes in turns | remote")
lead = {}
for r in rows("STOCK_65"):
    for most in (2.15, 3.2, 5):
        a, b = (best(r, s, most, "spare") for s in (1, 2))
        lead[r.cell, most] = min(filter(None, (a, b)), key=lambda x: x["sent"])
        print(f"{r.cell} | {most} | {show(a)} | {show(b)} | {lead[r.cell, most]['s']} | {lead[r.cell, most]['sent'] * r.t / r.n:.1f} | {a['remote']}")
TABLE = [row("STOCK_65", t, n) for t, n in ((2, 3), (3, 4), (3, 5))]
print("set 2 within 3.2 rounds, if K could pass its row:", "; ".join(f"{r.cell}: {show(best(r, 2, 3.2, 'spare', 99))}" for r in TABLE))

print("\n2. No spare commitments: T of N | set 2 on its row | set 1 within the same rounds, each as kB sent, of which after the message (K, rounds, sessions, attempts) | set 2 over set 1 | remote")
for r in rows("STOCK_65"):
    b = price(r, 2, r.more[0])
    a = best(r, 1, b["rounds"], "rounds")
    print(r.cell, *(f"{x['sent']:.1f}, {x['after']:.1f} (K {x['K']}, {x['rounds']:.2f}, {x['sessions']:.2f}, {x['K'] * x['sessions']:.1f})" for x in (b, a)), f"{b['sent'] / a['sent']:.2f}", a["remote"], sep=" | ")

print("\n3. What lowers the cells of part 1, on spare commitments")
print("the coordinator beside one of two signers saves a round in each session: 2 of 3, K 3:", "; ".join(f"set {x['s']}, {x['sent']:.1f} kB in {x['spare'] - x['sessions']:.2f} rounds" for x in (price(TABLE[0], s, 3) for s in (1, 2))))
for r in TABLE:
    print(f"set 2 within 3.2; 5 rounds at {r.cell}, if the coordinator wants 1, 2, 3 or 4 responses:", " | ".join("; ".join("-" if x is None else f"{x['sent']:.1f} (K {x['K']})" for x in (best(r, 2, most, "spare", want=w) for most in (3.2, 5))) for w in (1, 2, 3, 4)))
rates = (Path(__file__).resolve().parent / "_variant_rates.txt").read_text()
for r in (row("MASKED_65", x.t, x.n) for x in TABLE):
    r.c = float(re.search(rf"^5 \| {r.t} {r.n} \|.* ([\d.]+) \+-", rates, re.M).group(1))
    print(f"rung 3, parameter set 5 (a rebalanced key, measured rate of combining {r.c}) at {r.cell}, within 2.15 | 3.2 | 5 rounds:", " | ".join(show(best(r, 1, most, "spare")) for most in (2.15, 3.2, 5)))
lower = [row("STOCK_65", 3, 4), row("MASKED_65", 3, 4)]
for r, c in zip(lower, (lower[0].c - 0.005, 0.905)):
    r.c = c
print("3 of 4 within 2.15 rounds, at rates of combining 0.005 lower: set 1 | set 5:", " | ".join(show(best(r, 1, 2.15, "spare")) for r in lower))
r = row("ESTIMATES_65", 3, 5)
print("rung 3, parameter set 7 (share estimates) on its row at 3 of 5:", show(price(r, 2, r.K)))

print("\n4. Checks")
near = lambda x, y, key="sent": abs(y[0] / float(x[key]) - 1) < 0.015 and abs(y[1] / x["spare"] - 1) < 0.015
assert all(near(x, play(r, x["s"], x["K"])) for r in TABLE for x in (lead[r.cell, most] for most in (2.15, 3.2, 5)))
assert near(lead["3 of 5", 3.2], play(TABLE[2], 1, 14, remote=True), "remote")
print("sessions played with coins meet bytes and rounds within 1.5% in the nine cells of 2 of 3, 3 of 4 and 3 of 5, and for remote signers at 3 of 5")
control("responses of 20 bits miss the count", not near(lead["2 of 3", 3.2], play(TABLE[0], 1, 3, response=3200)))
one = play(TABLE[0], 2, 3, want=1, runs=200000)
assert near(price(TABLE[0], 2, 3, 1), one)
control(f"plays in which the coordinator wants one response meet the count for one, with {one[0]:.1f} kB in {one[1]:.1f} rounds at 2 of 3, K 3, and miss that for four", not near(lead["2 of 3", 5], one))
