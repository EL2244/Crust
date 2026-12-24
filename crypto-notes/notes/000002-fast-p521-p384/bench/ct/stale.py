#!/usr/bin/env python3
"""stale.py TABLE TIMES..: in how many processes does the time follow the low six bits of a byte of the input, as an address would?
TABLE and TIMES are the table and the --times files of follow.py, run with sample -z.  Prints processes, those in which the unaligned or crossing values are slower at over 5 standard errors, and their differences in cycles.
BOTH=1 counts faster as well; TABLE can be that of go/signatures, to test the bytes of the finished signature."""
import os, sys
import numpy as np

data = open(sys.argv[1], "rb").read()
n, size = np.frombuffer(data[:8], np.uint32)
V, low = np.frombuffer(data[8:], np.uint8).reshape(n, size + 1)[:, 1:], np.arange(256)
tests = [low & 7 != 0] + [(low + 8 * s) % 64 > edge for s in range(8) for edge in (56, 32)]  # unaligned; 8 or 32 bytes across a line
for f in sys.argv[2:]:
    Y = np.load(f)
    Y = Y - Y.mean(1, keepdims=True)
    best, step = np.zeros(len(Y)), np.zeros(len(Y))
    for t in tests:
        X = t[V] - t[V].mean(0)
        norm = np.sqrt(np.maximum((X * X).sum(0), 1e-9))
        R = Y @ (X / norm)
        j = (abs(R) if os.environ.get("BOTH") else R).argmax(1)
        z = abs(R[np.arange(len(Y)), j]) / Y.std(1)
        step, best = np.where(z > best, R[np.arange(len(Y)), j] / norm[j], step), np.maximum(best, z)
    print(f.split("/")[-1], len(Y), (best > 5).sum(), *(f"{s:.2g}" for s in sorted(step[best > 5])))
