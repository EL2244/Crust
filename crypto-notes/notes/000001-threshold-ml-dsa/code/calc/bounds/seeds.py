#!/usr/bin/env python3
# Numbers of the lower bounds on seeds (proofs/lower-bounds/seeds.md).
# Run: python3 code/calc/bounds/seeds.py            prints the tables and checks each printed figure
#      python3 code/calc/bounds/seeds.py --controls changes one constant at a time; each check must then fail
import sys
from math import comb, log, log2

SIZES = (25, 37, 100)


def faults(n):
    return (n - 1) // 3


def tables(value=32, miss=1, keep=0.85, extra=1, fault_share=3, degree=4):
    """Returns (name, computed, printed) for each figure of the text."""
    rows = []
    ratio = {n: comb(n, faults(n)) / comb(n - faults(n) - miss, faults(n)) for n in SIZES}
    rows.append(("C(N,f)/C(N-f-1,f)", [round(ratio[25]), round(ratio[37]), round(ratio[100], -6)], [84, 685, 41e6]))
    rows.append(("threshold of wide points, a tenth", [round(ratio[25] / 10, 1), round(ratio[37] / 10, 1),
                                                       ratio[100] / 10 // 1e5 * 1e5], [8.4, 68.5, 4.0e6]))
    rows.append(("shared keys that suffice, ln C(N,f) times the ratio",
                 [round(log(comb(n, faults(n))) * ratio[n], -d) for n, d in zip(SIZES, (1, 2, 8))], [1170, 14600, 2.5e9]))
    big = lambda f: comb(fault_share * f + 1, f) / comb((fault_share - 1) * f + 1 - miss, f)
    rows.append(("growth of the ratio for each further fault, at f = 300", round(big(301) / big(300), 2), round(27 / 16, 2)))
    rows.append(("bits of entropy a view at lambda = 128, 192, 256",
                 [round(keep * k - 1.2, 1) for k in (128, 192, 256)], [107.6, 162.0, 216.4]))
    rows.append(("u log2 u at u = 0.85 is at least -0.2", keep * log2(keep) >= -0.2, True))
    rows.append(("log2 C(L+D,D) at L = 100,000 and D = 4", round(log2(comb(100000 + degree, degree)), 1), 61.9))
    rows.append(("set-up bytes a view, f values", [faults(n) * value for n in SIZES], [256, 384, 1056]))
    rows.append(("bytes of a late vote, f + 1 values", [(faults(n) + extra) * value for n in SIZES], [288, 416, 1088]))
    point = lambda n, u: (n - (n - 1) // fault_share) - (n - 1) // fault_share - u
    rows.append(("release point, nobody left out", [point(n, 0) for n in SIZES], [9, 13, 34]))
    rows.append(("release point, f left out", [point(n, faults(n)) for n in SIZES], [1, 1, 1]))
    ok = True
    for f in range(1, 201):
        for k in range(1, f + 1):
            n = 3 * f + 1 - k
            quorum = n - (n - 1) // fault_share
            ok &= quorum > 2 * f + 1 - k and ((2 * quorum - n <= f) == (k == 3 or k >= 5))
    rows.append(("dropping k parties: halt always, split at k = 3 or k >= 5 (f up to 200)", ok, True))
    return rows


def main():
    if "--controls" in sys.argv:
        for change in ({"value": 24}, {"miss": 0}, {"keep": 0.8}, {"extra": 0}, {"fault_share": 4}, {"degree": 3}):
            failed = [name for name, got, want in tables(**change) if got != want]
            assert failed, change
            print(f"control {change}: {len(failed)} checks fail, as they must")
        return
    print("Triples are for N = 25, 37, 100 with f = 8, 12, 33, and values of 32 bytes.")
    for name, got, want in tables():
        assert got == want, (name, got, want)
        print(f"{name}: {got}")


if __name__ == "__main__":
    main()
