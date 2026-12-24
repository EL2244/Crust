#!/usr/bin/env python3
"""The lines 2^(a s + b) by which the lattice estimator prices a sieve in dimension s, for the models of _lattice.py.
usage: PYTHONPATH=ESTIMATOR sage -python sieve.py > sieve.out"""
from estimator.reduction import MATZOV
print("model of the estimator | a | b")
for name in ("classical", "naive_classical", "g", "ge19", "naive_quantum"):
    line = MATZOV.NN_AGPS["list_decoding-" + name]
    print("MATZOV:list_decoding-%s | %.6f | %.4f" % (name, line["a"], line["b"]))
