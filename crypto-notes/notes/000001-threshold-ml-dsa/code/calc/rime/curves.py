"""Measures the chance that hints fit, against the hidden width, for the steering of Rime's coordinator.

Run: python3 curves.py   (three widths a set, 100 attempts each; about a minute)
     python3 curves.py --write [ATTEMPTS] [PROCESSES]   (every width, as _curves.json was made, with ATTEMPTS 2000)
Each steered attempt gives its chance over the hidden noise exactly, so few attempts serve.
"""
import json
import sys
from multiprocessing import Pool

from _mldsa import SETS
from _steer import hint_rate

GRID = {44: range(12000, 20001, 500), 65: range(18000, 28001, 500), 87: range(17000, 27001, 500)}


def point(job):
    name, hidden, attempts = job
    r = hint_rate(SETS[name], hidden, attempts, seed=name * 100000 + hidden)
    return name, hidden, float(r.mean()), float(r.std() / len(r) ** 0.5)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--write"]:
        attempts = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
        with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else None) as pool:
            rows = pool.map(point, [(s, h, attempts) for s, g in GRID.items() for h in g], 1)
        json.dump(rows, open("_curves.json", "w"))
        sys.exit(0)
    for s, widths in ((44, (14000, 16000, 18000)), (65, (20000, 23000, 26000)), (87, (19000, 22000, 25000))):
        for h in widths:
            name, hidden, mean, err = point((s, h, 100))
            print(f"ML-DSA-{name}, hidden width {hidden}: hints fit with chance {mean:.3f} (error {err:.3f})")
