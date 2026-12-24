"""Parameters of committee signers. Run: python3 committee-costs.py

Each committee signs as one party of Rime at n of n, on Rime's row for n of n. The proof has one honest signer, and a
message has up to B attempts. The script raises ln M until Lambda is at most 1,640 at 2^64 messages of B attempts, where
B attempts all fail with chance under 2^-64. Rates of combining are Rime's measured ones, less 0.005.
"""
import importlib
import sys
from dataclasses import replace
from math import ceil, exp, log
from pathlib import Path

import numba  # noqa: F401 (the modules of ../rime need it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
renyi, SETS = importlib.import_module("_renyi"), importlib.import_module("_mldsa").SETS
A, BUDGET = 4096, 1640
# n: K V hid lnMZ nom tilt off nb of Rime's row for n of n, then the rate of combining
STOCK = {2: (12, 222800000, 21372, 6652000000, 18950000, 32, -32711544669, 5, 0.941),
         3: (31, 161200000, 22369, 5749000000, 18950000, 32, -32810328916, 5, 0.888),
         4: (83, 128000000, 23116, 5206000000, 19770000, 34, -33694018438, 5, 0.828),
         5: (244, 107200000, 23747, 4839000000, 19770000, 34, -33711198307, 5, 0.764)}
GAUSS = {2: (9, 210000000, 20765, 4565000000, 8840000, 36, -40888982674, 6, 0.972),
         3: (17, 151400000, 21702, 3894000000, 8737000, 36, -40901049006, 6, 0.945),
         4: (36, 120600000, 22467, 3502000000, 8683000, 36, -40897845931, 6, 0.868),
         5: (81, 101200000, 23108, 3289000000, 8972000, 36, -40619952429, 6, 0.834)}


def lam_one(row, attempts):
    """Lambda of Rime's Lemma 10 for one honest signer and 2^64 messages."""
    c = renyi.cost(row)
    rel = exp(256 * c["f_rel"] + 2 * A * c["clip"]) * (c["g_bar"] + 3 * A * A * renyi.D0**2)
    return 2.0**64 * attempts * (rel + c["f_flag"] + 2 * A * renyi.EPS), c["cond"]


def plan(p):
    """Attempts in a batch (a batch fails with chance at most 1/8), and batches for a message."""
    k = ceil(log(8) / -log(1 - p))
    return k, ceil(64 * log(2) / -log(1 - p) / k)


def fit(n, line):
    row = renyi.Row(SETS[65], n, n, None, *line[:8])
    ell = line[3]
    while True:
        row = replace(row, ell=ell)
        p = line[8] * exp(-n * row.ln_m)
        k, batches = plan(p)
        lam, cond = lam_one(row, k * batches)
        if lam <= BUDGET:
            return dict(ell=ell, m=exp(row.ln_m), p=p, k=k, batches=batches, lam=lam, cond=cond, fail=(1 - p) ** k, row=row)
        ell += 10**6


rows = {}
print("pieces n | lnMZ/10^6 (Rime's) | M | attempts for a signature | K | batches | B | a batch fails | Lambda | M e^(nu^2)")
for name, table in (("stock", STOCK), ("Gaussian", GAUSS)):
    for n, line in table.items():
        r = rows[name, n] = fit(n, line)
        print(f"{name} {n} | {r['ell'] // 10**6} ({line[3] // 10**6}) | {r['m']:.3f} | {1 / r['p']:.1f} | {r['k']} | {r['batches']} | "
              f"{r['k'] * r['batches']} | {r['fail']:.3f} | {r['lam']:.0f} | {r['cond']:.2f}")
r = rows["stock", 4]
old = replace(r["row"], ell=STOCK[4][3])
print(f"control: Rime's own ln M at n = 4 with these B attempts gives Lambda {lam_one(old, r['k'] * r['batches'])[0]:.0f}, over the budget")
print(f"check: Rime's row 4 of 4 at its own K and four signers gives Lambda {renyi.cost(old)['lam']:.0f}")
print(f"e^(1640/4096) = 2^{1640 / A / log(2):.2f}; least M - 1 = {min(x['m'] for k, x in rows.items() if k[0] == 'stock') - 1:.3f}")
