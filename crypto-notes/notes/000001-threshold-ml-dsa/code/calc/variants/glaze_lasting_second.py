#!/usr/bin/env python3
"""Margins of proofs/glaze-lasting-second.md: Glaze on a lasting engine key beside other committees and keys.
Run: python3 glaze_lasting_second.py   (from code/calc/variants; standard library only; under a minute)

The bound for one key is the entry glaze-lasting-pool of ../margins/_data/further.json. Theorem 1 changes its counts and adds one term,
and the programs of ../margins put the stored prices into it. No lattice instance is priced here. Logarithms are base 2.
Controls: with one key the entry returns the printed margins, and a planted change moves a margin.
"""
import copy
import importlib
import os
import sys
from math import comb, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")
DATA = os.path.join(HERE, "..", "margins", "_data")
FILES = [os.path.join(DATA, f) for f in ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")]
instances, designs = margins.load(FILES)
gates = margins.Pricer(instances, designs, margins.models()["gates"])
base = margins.yardstick(gates, False)
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def cell(T, N, h, verifier):
    return next(d for d in designs if d["id"] == "glaze-lasting-pool" and "row" not in d["setting"] and
                [d["setting"][k] for k in ("T", "N", "h", "set")] == [T, N, h, verifier] and d["setting"]["w2"] in (0.45, 1.475))


def own_key(d, bits=254):
    """The term for own keys: the PRF under m keys and four events at 2^-256 for each call."""
    d["hash"].append({"log2": "Qh - %d" % bits, "short": "search on own keys", "under": {"keygen": "R"}})
    d["stat"].append({"log2": "own - %d" % bits, "under": {"keygen": "R"}})
    d["terms"].append({"instance": "key-256", "role": "machinery", "loss": {"keygen": "R", "hybrid": "log2(m)"}})
    return d


def swap(items, old, new):
    hits = [h for h in items if h["log2"] == old]
    assert len(hits) == 1, old
    hits[0]["log2"] = new


def generated(d, bits=254):
    """2^K numbered names of one kind, each list on N seeds of its own, with 2^r0 starts at each place."""
    d = own_key(copy.deepcopy(d), bits)
    d["counts"].update(K=0, r0=0)
    d["let"].update(dl="0", R="K", nct="log2(N*(N - 1)) + 2*K + r0", nstr="log2(N*2**K*(1 + 2**r0))")
    d["let"]["own"] = d["let"]["own"].replace("2**(G + log2(N) + 24)", "2**(K + r0 + log2(N) + 24)")
    next(t for t in d["terms"] if t["instance"] == "mldsa-87" and "keygen" not in t["loss"])["loss"]["keys"] = "log2(N) + K"
    swap(d["stat"], "-999 if dl else 3*log2(N) + 2*G - 256", "3*log2(N) + 3*K + 2*r0 - 256")
    swap(d["stat"], "-999 if dl else own + log2(1 + 2**G) - 255", "own + log2(1 + 2**K) - 255")
    return d


def dealt(d):
    """2^K deals of one class go on, so the whole bound for one deal is taken 2^K times."""
    d = own_key(copy.deepcopy(d))
    d["counts"].update(K=0, dealt=1)
    for t in d["terms"] + d["fixed_work"]:
        t["loss"] = dict(t.get("loss") or {}, deals="K")
    for h in d["hash"] + d["stat"]:
        h["under"] = dict(h.get("under") or {}, deals="K")
    return d


def read(d, **over):
    level, _, binds, _ = gates.level(d, over)
    return level - base, binds.replace("hash: ", "")


def most(d, **over):
    """The largest whole K with a margin of zero or more."""
    k = -1
    while read(d, K=k + 1, **over)[0] >= 0:
        k += 1
    return str(k) if k >= 0 else "none"


big, mid, small = cell(17, 25, 4, 87), cell(13, 19, 3, 87), cell(7, 10, 0, 65)
print("1. Controls")
x, y = read(big)[0], read(small)[0]
check(round(x, 1) == 5.4 and round(y, 1) == 0.3, "the entry gives +5.4 and +0.3 in gates: %+.2f, %+.2f" % (x, y))
check(abs(read(generated(big))[0] - x) < 0.05 and abs(read(dealt(small))[0] - y) < 0.05, "one name or one deal keeps both margins")
check(read(generated(big, 180))[0] < x - 5, "a term of Q_h 2^-180 for own keys moves the margin")
print("2. The term for own keys: 4 events at 2^-256 give 2^%.0f for each call" % log2(4 * 2.0 ** -256))
print("3. Margins in gates for 2^K keys of one kind or class, after one set-up under each (the term that binds)")
lines = [("17 of 25, groups of 4, generated, plain", generated(big), dict(toss=0)), ("the same, tossed", generated(big), dict(toss=1)),
         ("13 of 19, groups of 3, generated, plain", generated(mid), dict(toss=0)), ("the same, tossed", generated(mid), dict(toss=1)),
         ("17 of 25, groups of 4, dealt, tossed", dealt(big), dict(toss=1)),
         ("7 of 10 on ML-DSA-65, generated, plain", generated(small), dict(toss=0)), ("7 of 10 on ML-DSA-65, dealt, plain", dealt(small), dict(toss=0))]
for name, d, o in lines:
    print("   %s: " % name + "; ".join("K = %d: %+.1f (%s)" % ((k,) + read(d, K=k, **o)) for k in (0, 1, 3, 5, 6, 7)))
    print("      at 2^10 set-ups and stores: " + "; ".join("K = %d: %+.2f" % (k, read(d, K=k, Rs=10, ns=10, **o)[0]) for k in (0, 1, 3, 4, 5, 6, 7)))
    print("      the level of a stock key holds up to K = %s; at 2^10 set-ups and stores up to K = %s; online error at K = 0 and 5: %.1f, %.1f"
          % (most(d, **o), most(d, Rs=10, ns=10, **o), gates.online(d, dict(o, K=0)), gates.online(d, dict(o, K=5))))
stores = [s for s in range(11) if read(generated(big), K=6, Rs=s, ns=s, toss=1)[0] >= 0]
print("   64 names at 17 of 25 keep the level up to 2^%d set-ups and stores under each" % max(stores))
print("4. Key generation for 32 lists of 25 new seeds and 2^20 starts at each place")
slots = log2(25 * 32 * 24) + 5 + 20
print("   slots of ML-KEM-1024: 2^%.1f; failed decapsulations: 2^%.1f; margin at K = 5: %+.1f (%s)" % ((slots, slots - 174) + read(generated(big), K=5, r0=20, toss=1)))
print("5. Sets of 17 among 25 that hold a given pair: %d" % comb(23, 15))
print("6. The guess, bits: places of one list at 17 of 25, 13 of 19, 7 of 10: %.1f, %.1f, %.1f; nine seeds among 50: %.1f"
      % (log2(comb(25, 16)), log2(comb(19, 12)), log2(comb(10, 6)), log2(comb(50, 9))))
sys.exit(1 if failed else 0)
