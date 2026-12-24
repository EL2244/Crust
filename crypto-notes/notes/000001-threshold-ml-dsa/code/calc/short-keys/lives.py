"""How many signatures a short-lived key serves under the metered budget and under a plain count.

Run: python3 lives.py
"""
import math
from multiprocessing import Pool

import numpy as np

from _ring import challenges, charge, values
from _rows import FLURRY, NILAS, counted, flurry, log_k, nilas


def life(job):
    """Mean number of sessions while the largest sum stays at most budget - reserve. A challenge above peak is skipped.
    With a reserve, the session that starts below the line is still served. Also the share of keys that met a refusal."""
    budget, reserve, peak = job
    if budget < reserve:
        return 0.0, 0.0
    rng, out, refused = np.random.default_rng(int(budget)), [], 0
    keys = max(12, min(400, int(1.6e7 / budget)))
    for _ in range(keys):
        e = charge(challenges(rng, int(budget // 49) + 40))
        top = np.cumsum(e[e.max(1) <= peak], 0).max(1)
        run, most = int((top <= budget - reserve).sum()) + (reserve > 0), int((top <= budget).sum())
        out.append(min(run, most))
        refused += run > most
    return float(np.mean(out)), refused / keys


def renyi(a, n=1536, level=192):
    """Bits lost over n coefficients by the best Renyi order, for an event of chance 2^-level."""
    x = np.arange(-400, 401)
    d = np.exp(-x * x / (2 * a * a))
    lp = np.log(np.array([9 * d[x % 9 == r].sum() / d.sum() for r in range(9)]))
    cost = lambda o: (n * (o * lp.max() + math.log(np.mean(np.exp(o * (lp - lp.max()))))) / math.log(2) + level) / o
    return min([log_k(99, a) / math.log(2)] + [cost(o) for o in np.geomspace(1.5, 1e7, 4000)])


def short(x):
    return f"{float(f'{x:.3g}'):.0f}" if x >= 10 else f"{x:.0f}"


if __name__ == "__main__":
    pool = Pool()
    c = challenges(np.random.default_rng(1), 20000)
    true = np.abs(values(c)[:, :128]) ** 2
    print("the charge is an upper bound:", bool((charge(c) >= true).all()),
          "; control, less 0.01 it is not:", bool((charge(c) - 0.01 >= true).all()))
    print("control: a count of 1024 needs a budget of 84368:", counted(84368), counted(84300))
    rng = np.random.default_rng(5)
    top = np.concatenate([charge(challenges(rng, 100000)).max(1) for _ in range(20)])
    print("chance that a challenge passes a peak:", *(f"{p}: {(top > p).mean():.1e}" for p in (450, 512, 576, 640)))
    print("\nNilas: T, B, metered, retired at B - 450 (share of keys with a refusal), counted")
    rows = [nilas(t) for t in NILAS]
    hard = pool.map(life, [(r["B"], 0, 2402) for r in rows])
    soft = pool.map(life, [(r["B"], 450, 2402) for r in rows])
    for r, h, s in zip(rows, hard, soft):
        print(r["t"], r["B"], short(h[0]), short(s[0]), f"({s[1]:.2f})", counted(r["B"]))
    print("\nNilas from 17 signers on: T, B, the budget that the room allows (18 bits of response, five draws), percent short of it")
    for r in rows:
        if r["t"] >= 17:
            room = nilas(r["t"], bits=(r["b"], 18, 5))["B"]
            print(r["t"], r["B"], room, f"{100 * (1 - r['B'] / room):.1f}")
    print("\nLife against the second posterior width: T, width, B, b_z, metered, counted, log2 K as a ratio and by Renyi")
    for t, b in ((17, 11), (67, 12)):
        rs = [nilas(t, post=(26.0, a), bits=(b, 20, 5)) for a in (5, 6, 7.5, 9.2, 12.2)]
        for a, r, h in zip((5, 6, 7.5, 9.2, 12.2), rs, pool.map(life, [(r["B"], 0, 2402) for r in rs])):
            print(t, a, r["B"], (2 * r["z_sup"]).bit_length(), short(h[0]), counted(r["B"]),
                  f"{log_k(99, a) / math.log(2):.3f} {renyi(a):.3f}")
    print(f"width 4.34: log2 K {log_k(99, 4.34) / math.log(2):.1f} as a ratio, {renyi(4.34):.1f} by Renyi")
    print("\nFlurry, a key of all N makers: T, N, posterior, live parties, metered with peak 640, counted,")
    print("T live with a reserve of 2402, a key that T parties make alone")
    table = [flurry(n) for n in FLURRY]
    pick = lambda n: next(f for f in table if f["n"] >= n)
    for t, n, live in ((2, 3, (3, 2)), (3, 5, (5, 4, 3)), (7, 10, (10, 8, 7)), (17, 25, (25, 21, 17)), (67, 100, (100, 84, 67))):
        for p in (6, 7.5):
            budget, h = pick(n)["B"][p], n - t + 1
            jobs = [(budget * (s - t + 1) ** 2 / h, 640, 640) for s in live] + [(budget / h, 2402, 2402), (pick(t)["B"][p], 640, 640)]
            got = [short(x[0]) for x in pool.map(life, jobs)]
            print(t, n, p, list(live), got[:-2], [counted(budget) * (s - t + 1) ** 2 // h for s in live], got[-2], got[-1])
