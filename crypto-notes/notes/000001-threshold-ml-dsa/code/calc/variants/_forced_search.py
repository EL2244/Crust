"""The searches behind _forced_rows.json. Run: python3 _forced_search.py [--keep] [name ...]   (about a quarter of an hour on two cores; --keep prices the stored shapes again)"""
import json
import sys
from functools import partial
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _earned_more_present as MP
import _earned_sets_check as SC
import _forced_rime as FR
from _forced_rime import NR, RE, SA

STORE = Path(__file__).resolve().parent/"_forced_rows.json"
OLD = json.loads(STORE.read_text()) if STORE.exists() else {}
PAIR, P, AIM = (.7, .45), 222.1, {"two": 2.0, "level": 16.8}
M0 = {(17, 25, 5): 2.737, (17, 25, 6): 2.568, (17, 25, 9): 2.400, (13, 19, 3): 2.940, (7, 10, 3): 1.972}
START = (121000, 42000, 22000, 60000, 41)
def row(T, N, h, level, how="none", lnj=16, pick=0, size=0, lim=8.05, batch=8, keep=None):
    """how: none, or the samples of a check on all sets. pick: 1 for a pick among RE.PICKS, by predicted hints alone, 2 for a pick among SA.WIDER that also ranks by admission. size: the signers present, under masked sums."""
    k = dict(check="none", m0=M0[T, N, h], wide=320, filters=RE.FILTERS[3:4], admit=(.96,), lim=lim); o = dict(lnj=lnj, batch=batch)
    if how != "none": k.update(check="sample", n=int(how), th=1., admit=(.97,), tails=SC.classes(((3.0, .3),), .0275, 1.))
    if pick: o.update(picks=SA.WIDER if pick > 1 else RE.PICKS, rank=pick > 1); k.update(admit=(.92,) if pick > 1 and how == "none" else k["admit"])
    if size:
        from earned_nearer_more_present import factor
        k.update(m0=factor(h, size) if h == 5 else M6[size], g=N - T + 1, cost=MP.masked, split=True, bits=133, tails=MP.tails, orders=[(384, 32) if level == "two" else (32, 6)]); o.update(low=size - T + 1)
    S = size or T; price = partial(NR.price, 87, S, N, 44, ((PAIR, AIM[level]),), P)
    if keep: r = price(lever=FR.lever(tuple(keep[x] for x in ("sa", "sb", "m", "sr")), S, **o), only=tuple(keep[x] for x in ("s1", "sa", "sb", "sr", "m")), fine=keep["chi"], per=1, ratio=0, **k)
    else: r = FR.climb(price, START if S > 12 else (115000, 38000, 19000, 55000, 34), S, o, **k)
    return dict(r, h=h, lnj=lnj, how=how)
def six(size):
    from _earned_larger_groups import Stored
    k = Stored(6, "17"); w = k.weights(size)
    return float(max(sum(c*w[p]**2*k.steps(p[0], r)/1024/r**2 for p, c, _ in k.terms(size)[1]) for r in PAIR))
class _M6(dict):
    def __missing__(s, size): return np.ceil(1000*six(size))/1000
M6 = _M6()
JOBS = {"A": (17, 25, 5, "two"), "B": (17, 25, 5, "level"), "C": (13, 19, 3, "two"), "D": (7, 10, 3, "two"), "A long": (17, 25, 5, "two", "none", 16, 0, 0, 12.05), "A pick": (17, 25, 5, "two", "none", 16, 1),
        "six": (17, 25, 6, "two", "none", 22), "six level": (17, 25, 6, "level", "none", 22), "nine": (17, 25, 9, "two", "none", 22), "six 1e6": (17, 25, 6, "two", 1e6, 22), "nine 1e7": (17, 25, 9, "two", 1e7, 22),
        "six masked": (17, 25, 6, "two", "none", 22, 0, 17), "six 18": (17, 25, 6, "two", "none", 22, 0, 18), "six 19": (17, 25, 6, "two", "none", 22, 0, 19), "six 25": (17, 25, 6, "two", "none", 22, 0, 25), "six ranked": (17, 25, 6, "two", "none", 22, 2)}
def one(name):
    r = row(*JOBS[name], keep=OLD[name] if "--keep" in sys.argv else None); out = {k: float("%.6g" % v) if isinstance(v, (float, np.floating)) else v for k, v in r.items() if k not in ("tot", "sv")}
    print(name, round(r["kB"], 1), file=sys.stderr, flush=True); return name, out
if __name__ == "__main__":
    names = [a for a in sys.argv[1:] if a[0] != "-"] or list(JOBS); old = dict(OLD)
    with Pool(2) as p:
        for n, r in p.imap_unordered(one, names):
            old[n] = r; STORE.write_text(json.dumps({k: old[k] for k in JOBS if k in old}, indent=0, separators=(",", ":"), default=float).replace(",\n", ",").replace("},", "},\n"))
