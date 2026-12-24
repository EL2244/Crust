"""The caps on an account that progress of robust Yedoma asks for, against the cap of specs/exact-robust.md.

The premise Serves (lean/ExactSeeds/Robust/Statement/Progress.lean) covers each list of rounds on one attempt each in which
no place and no position of blinds stands twice, and it counts products row by row. One such list takes the two Shift rounds
of a run with all online, the entries of its check 1 and of an audit with no fold, the levels of an audit that folds, and a
Release. Levels with block counts b keep 2b - 2 values each, so they have 2(P - 1) products a slot for the product P of the
counts, and P - 1 is at least the number of products of five attempts in the fullest slot. The last column is the account after a failed
audit that folds, at the block counts 6, 6, 6, 6, 6 of the engine of caps_met.

Run: python3 exact_robust_caps.py
"""
import sys

CAP = 2**18
PARTS = [(26, 24, 64), (17, 24, 32), (15, 16, 32)]  # test slots, rows and terms of Fetch
fetch = sum(j * h * w for j, h, w in PARTS)
shift = sum(j * h for j, h, _ in PARTS)
audited = 5 * (shift + sum(w for _, _, w in PARTS))  # a check joins the rows of Fetch
rounds = fetch + shift + fetch  # with all online, Shift takes the rows of Fetch as inner forms
entry = fetch + shift
print("f | products modulo p of the list, at least, if one slot may hold all test slots | of one check 1 with all online | of one audit")
shared = {f: rounds + 2 * entry + (f + 1) * 2 * audited for f in range(1, 13)}
check = {f: rounds + entry + (f + 1) * (f + 2) for f in shared}
audit = {f: entry + (f + 1) * 2 * (6**5 - 1) + (f + 1) * (f + 2) for f in shared}
for f in (1, 4, 8, 11, 12):
    print(f"{f} | {shared[f]} | {check[f]} | {audit[f]}")
spread = rounds + 2 * entry + 2 * audited + shift + 1280
print(f"under any layouts, with the rows of inner forms and of Release: at least {spread} rows and products")
checks = [("six levels of 8 do not fold the list if one slot may hold all test slots", min(shared.values()) >= 8**6),
          ("the list has more than 2^18 rows and products under any layouts", spread > CAP),
          ("the products modulo p of one audit pass 2^18 at f = 12 only", audit[11] < CAP < audit[12]),
          ("control: the products modulo p of one check 1 stay under 2^18", max(check.values()) < CAP)]
for name, ok in checks:
    print("ok  " if ok else "FAIL", name)
sys.exit(0 if all(ok for _, ok in checks) else 1)
