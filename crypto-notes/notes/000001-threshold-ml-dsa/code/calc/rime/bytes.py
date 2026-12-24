"""Mean bytes that one signer sends for a signature, and rounds after the message, from the rows and the rates of combining.
The column of rounds counts one more round for the new commitments of each repeat.

Run: python3 bytes.py
"""
from _table import control, row, rows

for name, form in [("STOCK_65", "masked"), ("STOCK_65", "flags"), ("STOCK_87", "masked"), ("STOCK_87", "flags"), ("MASKED_65", "masked"),
                   ("MASKED_87", "masked"), ("ESTIMATES_65", "flags"), ("ESTIMATES_87", "flags")]:
    print(f"{name} {form}: T of N | K | M | all accept | failed sessions | kB sent | rounds")
    for r in rows(name):
        K, fail, sent, rounds = r.session(form)
        print(f"{r.cell} | {K} | {r.M:.3f} | {r.M**-r.t:.4f} | {fail:.3f} | {sent / 1000:.1f} | {rounds:.2f}")
r = row("STOCK_65", 3, 5)
print(f"one masked session at 3 of 5: commitments {128 + 1920 * r.K} B, request {67 + 64 * 3 + 1920 * r.K} B and the message, opening 48 B, "
      f"responses {(r.K + 7) // 8 + 3680 * r.K / r.M:.0f} B")
print("saved by the rebalanced key:", ", ".join(
    f"{100 * (1 - g.session('masked')[2] / row('STOCK_65', g.t, g.n).session('masked')[2]):.0f}% at {g.cell}" for g in rows("MASKED_65")))
spare = [rounds - fail / (1 - fail) for _, fail, _, rounds in (g.session("flags") for g in rows("STOCK_65"))]
print(f"STOCK_65 flags, rounds if spare commitments wait for the repeats: {min(spare):.2f} to {max(spare):.2f}")
before = r.session("flags")[2]
r.c = 0.5
control("a lower rate of combining costs bytes", r.session("flags")[2] > 1.15 * before)
