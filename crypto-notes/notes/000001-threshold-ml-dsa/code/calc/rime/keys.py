"""Measures how often fresh keys pass the key check, for each stock row of _rows.json.

Run: python3 keys.py [KEYS]   (default 300 keys a row; about ten minutes on one core)
A key passes if every share of every signer set passes. Seeds are fixed, so the counts repeat.
"""
import json
import sys

from _keycheck import key_statistics
from _mldsa import SETS

keys = int(sys.argv[1]) if len(sys.argv) > 1 else 300
for r in json.load(open("_rows.json")):
    v = [int(x) for x in r["line"].split()]
    t, n, nom, nu, off = v[0], v[1], v[8], v[9], v[10]
    s = key_statistics(SETS[r["set"]], None, t, n, nom, [nu], keys, 7 * 10**6 + 100 * t + n, r["ratio"])[nu]
    print(f"ML-DSA-{r['set']} {t} of {n}: {int((s.max(axis=1) <= -off / 2**30).sum())} of {keys} keys pass")
