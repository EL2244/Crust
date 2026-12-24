"""Valid signatures that one session can give on its message.

Among honest signers the mean is K c / M^T. If T - 1 signers are corrupt and accept every attempt, it is K c / M,
with c taken at its honest rate. For MASKED_65, c is set so that K attempts fail with chance 2^-8. With accept bits
first an honest signer sends at most four responses.
Run: python3 signatures.py
"""
import random
from _table import control, row, rows

mean = lambda r, tests: r.K * r.c / r.M**tests  # signatures of a session in which this many signers test honestly
for name in ("STOCK_65", "STOCK_87", "MASKED_65"):
    print(f"{name} masked: T of N | K | honest signers | T - 1 corrupt")
    for r in rows(name):
        print(f"{r.cell} | {r.K} | {mean(r, r.t):.1f} | {mean(r, 1):.0f}")
g, r = random.Random(2), row("STOCK_65", 3, 5)
count = lambda t: sum(all(g.random() < 1 / r.M for _ in range(t)) and g.random() < r.c for _ in range(4000 * r.K)) / 4000
assert abs(count(3) / mean(r, r.t) - 1) < 0.03
print("a simulation agrees within 3% at 3 of 5")
control("one test fewer", abs(count(2) / mean(r, r.t) - 1) > 0.5)
