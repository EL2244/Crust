#!/usr/bin/env python3
"""The largest entry of a dealt scaled share on the rows of specs/glaze-centred.md, against the test at 2^40 (proofs/glaze-centred.md, Lemma N6 (a)).
Run: python3 glaze_centred_share.py

In the deal of big keys (specs/rime-wider.md, section 11) a party's scaled share for a set of T' signers is the sum over k of D/k times
its pieces that k signers hold, with m = N - T + 1 holders for each piece and D = lcm(1 .. m). It has C(T' - 1, k - 1) C(N - T', m - k)
such pieces. A coefficient of a piece is a value of Rime's Sample, whose range is read from its table and ladder (rime/sampler.py), at the
variance alpha rho^2 of Table 3a in proofs/glaze.md. At N = T the share is one piece of variance rho^2. The bound is exact and holds for all draws.
"""
import importlib
import itertools
import re
import sys
from fractions import Fraction
from math import comb, lcm, log2
from pathlib import Path

import _glaze_key_rows as keys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
sampler = importlib.import_module("sampler")


def rows():
    """Number, T, N, T' and the key's widths, from Tables 1 and 2."""
    out, widths = [], None
    for line in (HERE.parents[2] / "specs" / "glaze-centred.md").read_text().splitlines():
        c = [x.strip() for x in line.split("|")[1:-1]]
        if len(c) in (11, 12) and c[0].isdigit() and " of " in c[2]:
            widths = tuple(map(Fraction, re.findall(r"\d+\.\d+", c[1]))) or widths
            out.append((int(c[0]), *map(int, c[2].split(" of ")), int(c[3]), widths))
    return out


def reach(variance):
    """The largest size of a value of Sample, at the variance rounded to 2^-16 as the deal draws it."""
    top = round(variance * 2**16)
    m, n = sampler.ladder(top, 2**16), sampler.weights(top, 2**16)
    bits = sum(k << l for l, k in enumerate(m))
    return (max(y for y in range(256) if n[y]) << len(m)) + bits - bits // 2


def weight(t, n, signers):
    """The sum of D/k over a signer's pieces."""
    m = n - t + 1
    return sum(comb(signers - 1, k - 1) * comb(n - signers, m - k) * lcm(*range(1, m + 1)) // k for k in range(1, m + 1))


def listed(t, n, signers):
    """The same sum, by a list of all pieces of party 0 in the set of the first signers."""
    m = n - t + 1
    return sum(lcm(*range(1, m + 1)) // sum(i < signers for i in u) for u in itertools.combinations(range(n), m) if u[0] == 0)


def bound(t, n, signers, widths, alpha=None):
    alpha = alpha or (keys.read(keys.ROWS[t, n])[0] if n > t else 1)
    return weight(t, n, signers), max(reach(alpha * w * w) for w in widths)


R, most = rows(), (0, 0)
assert len(R) == 50 and all(weight(*r[1:4]) == listed(*r[1:4]) for r in R if r[2] <= 20)
print("row | T of N, signers | log2 of the sum of weights | range of a piece | log2 of the largest entry")
for no, t, n, signers, widths in R:
    w, r = bound(t, n, signers, widths)
    most = max(most, (w * r, no))
    print("%d | %d of %d, %d | %.2f | %d | %.2f" % (no, t, n, signers, log2(w), r, log2(w * r)))
print("ok  " if most[0] < 2**40 else "FAIL", "the largest entry on all 50 rows is 2^%.2f, on row %d, under 2^40" % (log2(most[0]), most[1]))
w, r = bound(17, 27, 17, R[0][4], keys.read(keys.ROWS[17, 25])[0])
print("ok  " if w * r > 2**40 else "FAIL", "control: at 17 of 27, on pieces no wider than at 17 of 25, the same count gives 2^%.2f, over 2^40" % log2(w * r))
