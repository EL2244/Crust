"""The constants of proofs/signer-tries.md, for ML-DSA-65 and ML-DSA-87, in exact fractions.

Run: python3 signer-tries.py   (two to four minutes)

The means of the Fourier term and the bounds on chi are those of Table 4 of proofs/low-bits.md. Part 2 counts, for one coefficient and
each shift, the values that pass, fail above and fail below, and the intervals of a cell. The control is the side of a failure. Part 3
counts hints before the test of the low bits. Part 4 adds searches for 32 bytes to the price of ML-DSA-87 in calc/margins.
"""
import importlib
import os
import sys
from fractions import Fraction as F
from math import log2

import numpy as np

q = 8380417
SETS = {65: dict(k=6, l=5, tau=49, eta=4, top=13107, eps=390, chi=F(322, 1000), mark=48),
        87: dict(k=8, l=7, tau=60, eta=2, top=9362, eps=491, chi=F(256, 1000), mark=64)}
g1, g2 = 2 ** 19, (q - 1) // 32
lg = lambda x: log2(x.numerator >> max(0, x.numerator.bit_length() - 64)) + max(0, x.numerator.bit_length() - 64) \
    - log2(x.denominator >> max(0, x.denominator.bit_length() - 64)) - max(0, x.denominator.bit_length() - 64)


def overrun(tau, read):
    """The chance that SampleInBall has not placed tau signs after reading this many bytes, the first eight being signs."""
    ways = [1] + [0] * tau
    for _ in range(read - 8):
        new = [0] * (tau + 1)
        for n, w in enumerate(ways):
            good = 256 if n == tau else 257 - tau + n
            new[min(n + 1, tau)] += w * good
            new[n] += w * (256 - good)
        ways = new
    return F(sum(ways[:tau]), 256 ** (read - 8))


def split(r):
    """Decompose of FIPS 204."""
    r %= q
    r0 = r % (2 * g2)
    r0 -= 2 * g2 * (r0 > g2)
    return (0, r0 - 1) if r - r0 == q - 1 else ((r - r0) // (2 * g2), r0)


def runs(marks):
    """The number of maximal runs of each mark in a list."""
    out = {}
    for i, m in enumerate(marks):
        out[m] = out.get(m, 0) + (i == 0 or marks[i - 1] != m)
    return out


print("1. set | both norm tests pass | accepted, at least | no answer at the largest bound | largest mass of w1, mean | patterns | their product | overrun at 256 and 221 bytes | a call, in all | points, at counts of 2^256")
for name, p in SETS.items():
    k, l, beta, top = p["k"], p["l"], p["tau"] * p["eta"], p["top"]
    W = 2 * (g2 - beta) - 1
    norms = F(2 * (g1 - beta) - 1, 2 * g1) ** (256 * l) * F(16 * W, q) ** (256 * k)
    least = norms * p["chi"] - F(1, 2 ** 20)
    silent = F(15, 16) ** top
    mass = F(2 * g2 + 1, q) ** (256 * k) * (1 + F(1, 2 ** p["eps"]))
    patterns = F(2 ** (256 * l) * 3 ** (256 * k))
    b, b221 = overrun(p["tau"], 256), overrun(p["tau"], 221)
    call = silent + F(top * top, 2 ** (8 * p["mark"] + 1)) + top * b + F(top, 2 ** p["eps"])
    cap = 256
    write, hide = lg(mass) + cap, lg(mass * patterns) + cap
    terms = [(cap + write) / 2, 1 + cap + write, cap + hide, 2 + (cap + hide) / 2, 2 + cap + hide]
    points = 1 + max(terms) + log2(sum(2.0 ** (t - max(terms)) for t in terms))
    assert least > F(1, 16) and p["tau"] * 4096 < g2 and (top * (l + 3) + 100) < 2 ** 17 - 2 ** 14 and top * F(2 ** 512, 2 ** (5120 * l)) < F(1, 2 ** 25000)
    print("  ", name, "| %.4f | %.4f | 2^%.1f | 2^%.1f | 2^%.1f | 2^%.1f | 2^%.1f, 2^%.1f | 2^%.1f | 2^%.1f" % (
        norms, least, lg(silent), lg(mass), lg(patterns), lg(mass * patterns), lg(b), lg(b221), lg(call), points))

print("2. set | counts of y that pass, over all shifts | counts of w that pass in a cell | most intervals: no hint, hint, fail | control: share of failures above, at the least and the largest shift")
for name, p in SETS.items():
    beta = p["tau"] * p["eta"]
    above = lambda v: sum(y + v >= g1 - beta for y in range(g1 - 2 * beta - 2, g1 + 1))
    below = lambda v: sum(y + v <= -(g1 - beta) for y in range(-g1 + 1, -g1 + 2 * beta + 3))
    ys = {2 * g1 - above(v) - below(v) for v in range(-beta, beta + 1)}
    ws, most = set(), {}
    for high in (0, 1, 15):
        cell = range(2 * g2 * high - g2 + (high > 0), 2 * g2 * high + g2 + 1)
        assert all(split(w)[0] == high for w in (cell[0], cell[-1])) and all(split(w)[0] != high for w in (cell[0] - 1, cell[-1] + 1))
        for v, t in ((-beta, 4096 * p["tau"]), (0, -4096 * p["tau"]), (beta, 1000), (7, 0), (beta, -4096 * p["tau"])):
            marks = []
            for w in cell:
                hi, lo = split(w - v)
                marks.append("fail" if abs(lo) >= g2 - beta else "hint" if split(w - v + t)[0] != hi else "none")
                assert marks[-1] == "fail" or hi == high
            ws.add(sum(m != "fail" for m in marks))
            for m, c in runs(marks).items():
                most[m] = max(most.get(m, 0), c)
    share = lambda v: above(v) / (above(v) + below(v))
    print("  ", name, "|", sorted(ys), "|", sorted(ws), "|", most["none"], most["hint"], most["fail"], "| %.3f, %.3f" % (share(-beta), share(beta)))
assert 2 ** 11 * 2 ** 256 * F(2 ** 23 - q, 2 ** 23) ** 128 < F(1, 2 ** 1000)


def parts(r):
    """Decompose on all residues at once."""
    r = r % q
    r0 = r % (2 * g2)
    r0 = r0 - 2 * g2 * (r0 > g2)
    wrap = r - r0 == q - 1
    return np.where(wrap, 0, (r - r0) // (2 * g2)), np.where(wrap, r0 - 1, r0)


print("3. set | values of w with a hint, for c t0 = 15,000 and c s2 = -beta, 0, beta: from w0 - c s2 + c t0 | as Algorithm 7 forms it | from w0 - c s2 + c t0, among values whose low bits pass")
w = np.arange(q, dtype=np.int64)
w1, w0 = parts(w)
for name, p in SETS.items():
    beta, t, rows = p["tau"] * p["eta"], 15000, []
    for v in (-beta, 0, beta):
        a = w0 - v + t
        fast = (a > g2) | (a < -g2) | ((a == -g2) & (w1 != 0))
        high, low = parts(w - v)
        own, passes = parts(w - v + t)[0] != high, np.abs(low) < g2 - beta
        assert np.array_equal(fast[passes], own[passes])
        rows.append((int(fast.sum()), int(own.sum()), int((fast & passes).sum())))
    print("  ", name, "|", " | ".join(", ".join(format(r[i], ",") for r in rows) for i in range(3)))

print("4. model | reserve of ML-DSA-87 | with three more searches | with four")
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
margins = importlib.import_module("_margins")
instances, designs = margins.load([os.path.join(margins.HERE, "_data", x + ".json") for x in (
    "yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")])
for name, m in margins.models().items():
    pricer = margins.Pricer(instances, designs, m)
    level = lambda j: pricer.level({"terms": [{"instance": x, "role": "core"} for x in ["mldsa-87"] + j * ["key-256"]]})[0] - margins.yardstick(pricer, False)
    print("  ", name, "| %.1f | %.1f | %.1f" % (level(0), level(3), level(4)))

print("5. log2 of requests | terms that do not grow with the queries: part (a) | part (b)")
for e in (10, 20, 40, 64, 78):
    s = 2 ** e
    rest, search = F(s + 1, 2 ** 317) + F(108, 100 * 2 ** 258), F(2 ** 17 * (s + 1), 2 ** 256)
    a = (3 + F(5 * s + 2, 2 ** 256)) * search + F(s * s, 2 ** 256) + rest
    b = (4 + F(3 * s + 5, 2 ** 256)) * search + F((s + 1) ** 4, 2 ** 515) + rest
    print("  ", e, "| 2^%.1f | 2^%.1f" % (lg(a), lg(b)))
