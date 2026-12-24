"""Rivals of the exact signer on slots (proofs/exact-on-slots.md): cores in turns among all parties, by the functions of cores_joined_costs.py.

Run:  python3 exact_slots_rivals.py             (a few minutes)
Batches of 32 and three stages. With no attempt opened ahead each further attempt takes one round more, as in _plain_cores.py.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
J = {"__file__": str(HERE / "cores_joined_costs.py"), "__name__": "joined"}
exec((HERE / "cores_joined_costs.py").read_text().split('print("1. Controls")')[0], J)
ROWS = ((7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9))


def plain(M, f, k, among, plan, ahead):
    x = J["pla"](J["Slots"](M, f, f + 1, k), 3, plan=plan, among=among, ahead=ahead, size=32)
    return x[0], x[1], x[3] + (0 if ahead else x[4] - 1)


got = [round(plain(13, 4, 5, 9, 0, 1)[0]), round(J["nun"](J["Slots"](25, 8, 9, 9), 3, among=17)[0])]
ok = got == [77, 46]
print(("ok   " if ok else "FAIL ") + "control: turns among 2f + 1 return the printed rows: %s (77 for the plain form among 13, 46 for Nunatak among 25)" % got, flush=True)
print("kB sent; received; rounds")
for M, f, k in ROWS:
    nun = [J["nun"](J["Slots"](M, f, f + 1, k), 3, plan=p, among=M) for p in (0, 2)]
    print((M, f, k), "plain, no attempt ahead: turns among all %.0f; %.0f; %.0f | top bits first %.0f; %.0f; %.0f | turns among 2f + 1 %.0f; %.0f; %.0f | top bits first %.0f; %.0f; %.0f" % (*plain(M, f, k, M, 0, 0), *plain(M, f, k, M, 2, 0), *plain(M, f, k, 2 * f + 1, 0, 0), *plain(M, f, k, 2 * f + 1, 2, 0)),
          "|| Nunatak among all %.0f; %.0f; %.0f | top bits first %.0f; %.0f; %.0f" % tuple(v for x in nun for v in (x[0], x[1], x[3])), flush=True)
sys.exit(0 if ok else 1)
