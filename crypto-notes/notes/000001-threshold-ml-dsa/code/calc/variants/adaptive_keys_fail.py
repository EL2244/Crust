"""How many parties fail the key check together, for proofs/pingo-adaptive-keys.md.

Run: python3 adaptive_keys_fail.py   (about ten minutes on two cores)

Keys are drawn as in shared_keys_check.py, and a party fails if one of its rests does, with 0.2% added for the rule for kappa.
For the number Phi of parties that fail, eta is the mean of the sum over k <= f of binom(Phi, k). It can only grow when B
falls, so its value at the level where a tenth of the keys fail bounds it from above. The last columns give the bound
1 + p (n - 1) for the rate p of failed keys and the number n of sets of at most f parties, and the correlation between the
largest statistics of two parties. Control: at the printed B the rates of failed keys agree with shared_keys_check.out within
1.5 points or one key, and with all parties given one value eta reaches that bound.
"""
from multiprocessing import Pool

from shared_keys_check import *

COUNT = {0: 1500, 1: 600, 2: 800, 3: 300, 4: 200, 5: 250, 6: 40, 7: 80, 8: 5, 10: 1500, 11: 1500, 12: 1500, 13: 1000, 14: 300, 15: 80}
PRINTED = {0: .002, 1: .004, 2: 0, 3: .007, 4: .005, 5: 0, 6: 0, 7: 0, 8: 0, 10: .005, 11: .011, 12: .008, 13: 0, 14: .007, 15: 0}


def tops(k):
    """For fresh keys of row k, the largest statistic of each party over its bound."""
    row, rng, out = ROWS[k], np.random.default_rng(100 + k), []
    kind, _, n, f, active, *_ = row
    if kind == "ramp":
        tables = levels(n - 1, n - active)
        fresh, owner = (lambda: ramp(row, rng, n, tables, False)), np.repeat(np.arange(n), comb(n - 1, active - 1))
    elif kind == "cover":
        lack, groups = covering(n, active), np.array(list(combinations(range(n), active)))
        share = 1 / np.maximum(np.bitwise_count(np.arange(1 << n)), 1).astype(np.float32)
        fresh, owner = (lambda: energy(on_cover(lack, rng.integers(-4, 5, lack.shape), share, groups).reshape(-1, 11, 256), row)), groups.ravel()
    else:
        blocks, sets = workers(n, f) if kind == "family" else [[set(x) for x in combinations(range(n), j)] for j in (f, f + 1)]
        w = np.array([[0 if i in b else 1 / len(a - b) for b in blocks] for a in sets for i in a])
        fresh, owner = (lambda: energy((w @ rng.integers(-4, 5, (len(blocks), 2816))).reshape(-1, 11, 256).astype(np.float32), row)), np.array([i for a in sets for i in a])
    for _ in range(COUNT[k]):
        plain = 1.002 * statistic(fresh()) * (SCALE / widths(row)[2])**2
        out.append([plain[owner == i].max() for i in range(n)])
    return np.array(out)


def eta(top, level, f):
    return np.mean([sum(comb(int(x), j) for j in range(f + 1)) for x in (top > level).sum(axis=1)])


if __name__ == "__main__":
    order = sorted(COUNT, key=lambda k: -ROWS[k][2])
    with Pool(2) as pool:
        found = dict(zip(order, pool.map(tops, order, 1)))
    print("row | keys | failed keys; eta at B | B' / B where a tenth fail; eta there; most parties that fail | sets; bound at 1% | correlation")
    good = True
    for k in sorted(COUNT):
        _, _, n, f, *_ = ROWS[k]
        top, sets = found[k], sum(comb(n, j) for j in range(f + 1))
        level = np.sort(top.max(axis=1))[-max(1, len(top) // 10) - 1] if len(top) >= 10 else 1
        z = (top - top.mean(axis=0)) / top.std(axis=0) if len(top) >= 40 else (top - top.mean()) / top.std()
        corr = ((z.sum(axis=1)**2).mean() - (z * z).sum(axis=1).mean()) / (n * (n - 1))
        rate, same = (top.max(axis=1) > 1).mean(), np.repeat(top.max(axis=1)[:, None], n, axis=1)
        print(f"{name(ROWS[k])} | {len(top)} | {100 * rate:.1f}%; {eta(top, 1, f):.3f} | {level**0.5:.3f}; {eta(top, level, f):.3f}; {(top > level).sum(axis=1).max()}"
              f" | {sets:,}; {1 + 0.01 * (sets - 1):.2f} | {corr:.2f}")
        good &= abs(rate - PRINTED[k]) <= max(0.015, 1.01 / len(top)) and abs(eta(same, level, f) - 1 - (top.max(axis=1) > level).mean() * (sets - 1)) < 1e-6 * sets
    print("controls hold" if good else "a control failed")
    raise SystemExit(not good)
