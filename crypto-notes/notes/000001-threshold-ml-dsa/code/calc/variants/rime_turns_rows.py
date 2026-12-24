"""Cover keys for Rime in turns: covers, shares, loads, and the rows against the conditions of Rime's Lemma 10.

Run: python3 rime_turns_rows.py   (about five minutes; --fit stock or --fit gauss fits the rows again, in about ten minutes each)
Each nonce variance is one that a row of Rime uses, so the figures on its sampler serve. The rows in _rime_turns.py then take
1.15 times the fitted K, with the least ln M that keeps Lambda at 1,635 or under.
"""
import importlib
import sys

from _rime_turns import FAMILIES, GAUSS, GAUSS_ROWS, ROWS, all_sets, covers, fit, loads, shares, statistics

constants = importlib.import_module("constants")
if "--fit" in sys.argv:
    widths = {1: (2100, 2134, 2161, 2184, 2228, 2255, 2282, 2309, 2336, 2364), 2: (1502, 1514, 1567, 1612, 1618, 1669, 1707, 1745, 1784, 1824),
              3: (1206, 1212, 1237, 1273, 1280, 1339, 1399, 1444)}
    for (name, family), keys in zip(FAMILIES.items(), (2000, 800, 800, 500, 500, 800, 500, 300)):
        print(name, fit(name, None if "stock" in sys.argv else GAUSS, [x * 10**5 for x in widths[family[1]]], keys))
    sys.exit()
print("family | covers | pieces | worker sets | L | longest share")
for name, family in FAMILIES.items():
    active, d, w = shares(family)
    print(f"{name} | {covers(family)} | {len(family[2])} | {len(active)} | {d} | {(w**2).sum(axis=1).max() / d**2:.2f}")
    assert covers(family)
for t, n in ((3, 5), (3, 7), (3, 9), (3, 10)):
    active, d, w = shares(all_sets(n, t - 1))
    print(f"Rime's key for {t} of {n} | {w.shape[1]} pieces | longest share {(w**2).sum(axis=1).max() / d**2:.2f}")
print("load: family | teams | signers | worst and best signer set")
for name, family, teams, signers in (("four blocks", None, [1] * 5, 5), ("Fano plane", None, [1] * 7, 5), ("affine plane", None, [1] * 9, 5),
                                     ("six blocks", None, [1] * 10, 7), ("Fano plane", None, [3, 3, 4, 3, 4, 4, 4], 17),
                                     ("Fano plane", None, [4, 4, 4, 4, 3, 3, 3], 17), ("affine space", None, [4] + [3] * 7, 17),
                                     ("2 of 3", all_sets(3, 1), [2, 2, 1], 4),
                                     ("2 of 5", all_sets(5, 1), [2] * 5, 3), ("4 of 5", all_sets(5, 3), [2] * 5, 7), ("5 of 7", all_sets(7, 4), [2] * 6 + [1], 9)):
    print(f"{name} | {teams} | {signers} | %.3f, %.3f" % loads(family or FAMILIES[name], teams, signers))
print("row | M | Lambda | conditions | keys that pass, of 60")
for kind, rows, dist in (("stock", ROWS, None), ("Gaussian", GAUSS_ROWS, GAUSS)):
    for name, row in rows.items():
        active, d, w = shares(FAMILIES.get(name, all_sets(5, 1)))
        t = len(active[0])
        r = constants.row(t, t + {2: 1, 6: 2}[d], *row, 1)
        passed = int((statistics(w, dist, row[3], [row[4]], 60, 99)[row[4]] <= row[5] / 2**30).sum())
        print(f"{kind}, {name} | {float(r['M']):.3f} | {float(r['Lam']):.0f} | {'hold' if r['ok'] else 'fail'} | {passed}")
        assert r["ok"] and r["Lam"] <= 1635 and passed >= 56
print("control: Rime's row 2 of 5 at its printed K = 18 gives Lambda %.0f (printed 1,628)" % constants.row(2, 5, 18, *ROWS["Rime 2 of 5"][1:], 1)["Lam"])
low = constants.row(3, 5, *ROWS["Fano plane"], constants.mpf("0.98"))["Lam"]
print(f"control: with ln M lower by 2% the Fano row gives Lambda {float(low):.0f}")
assert low > 1645 and not covers((7, 2, FAMILIES["Fano plane"][2][1:], 9))
