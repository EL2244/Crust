"""Which Hermite coefficients the stored accept tables cancel, and the floor on ln M that each table then meets.

Run: python3 stored-orders.py   (seconds)

The tables are those in src of code/rime-wider and code/all-live, and the table of section 6 of proofs/moment-matching.md. For each
the script prints log2 of eps_j, the length of the coefficients of orders 1 to 2j - 2, at j = 2, 6 and 10. Then follow ln M
and the largest floor over j that MomentMatching.nearSlope gives: ln(1 - 3^j eps_j / 2) + x B - K B^2, with x the largest
root of He_j and K = (e^(x B + B^2 / 2) (1 + B^2)^j - 1) / 6.
"""
import importlib
import os
import re
import sys

from mpmath import exp, factorial, log, mp, mpf, ncdf, npdf, polyroots, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "all-live"))
rows = importlib.import_module("_rows").rows

mp.dps = 60
TOP = 14
read = lambda *path: open(os.path.join(HERE, "..", *path)).read()
crates = {m[3]: (mpf(m[1]) / int(m[2]), [mpf(int(w, 16)) / 2**64 for w in re.findall(r"0x[0-9a-f]+", m[4])])
          for m in re.finditer(r"/// B = (\d+)/(\d+),.*?const (\w+): \[u64; \d+\] = \[(.*?)\];", read("..", "rime-wider", "src", "tables.rs"), re.S)}
crates.update({"%s %d of %d" % (r["kind"], r["t"], r["n"]): (mpf(r["b"]) / 10000, [mpf(w) / 2**63 for w in r["table"]]) for r in rows()})
words = re.search(r'TABLE = """(.*?)"""', read("obstacles", "moment_matching.py"), re.S)[1]
section6 = (mpf(175) / 10000, [mpf(1)] * 60 + [mpf(int(w, 16)) / 2**64 for line in words.split("\n") for w in line.split()[1:]])


def largest_root(j):
    a, b = [1], [1, 0]
    for i in range(1, j):
        a, b = b, [x - i * y for x, y in zip(b + [0], [0, 0] + a)]
    return max(x.real for x in polyroots(b, maxsteps=500, extraprec=200))


def lengths(B, w):
    """The pass rate and eps_j. E W(Z) He_(k+1)(Z + B) is B times the same at k, plus a sum over the jumps of W."""
    cells = (len(w) - 2) // 20
    edges = [mpf(k) / cells - 10 for k in range(len(w) - 1)]
    jumps = [b - a for a, b in zip(w, w[1:])]
    mass = [d * npdf(e) for d, e in zip(jumps, edges)]
    moments = [w[-1] - sum(d * ncdf(e) for d, e in zip(jumps, edges))]
    before, he = [mpf(0)] * len(edges), [mpf(1)] * len(edges)
    for k in range(2 * TOP - 2):
        moments.append(B * moments[k] + sum(m * x for m, x in zip(mass, he)))
        before, he = he, [(e + B) * x - k * y for e, x, y in zip(edges, he, before)]
    return moments[0], lambda j: sqrt(sum((moments[k] / moments[0])**2 / factorial(k) for k in range(1, 2 * j - 1)))


root = {j: largest_root(j) for j in range(2, TOP + 1)}
found = {}
for name, (B, w) in list(crates.items()) + [("section 6", section6)]:
    p, eps = lengths(B, w)
    floor, j = max((log(1 - 3**j * eps(j) / 2) + x * B - (exp(x * B + B * B / 2) * (1 + B * B)**j - 1) / 6 * B * B, j)
                   for j, x in root.items() if 3**j * eps(j) < 2)
    found[name] = [log(eps(j), 2) for j in (2, 6, 10)] + [-log(p), floor]
    print("%s: B %.4f, log2 eps_2, eps_6, eps_10 = %.1f, %.1f, %.1f; ln M %.4f, floor %.4f (j = %d)" % (name, B, *found[name], j))

ours = [found[name] for name in crates]
for name, ok in (("14 tables in the crates", len(ours) == 14),
                 ("each cancels two orders to 2^-63", all(t[0] < -63 for t in ours)),
                 ("each has eps_6 between 2^-45 and 2^-30, so none cancels ten orders to 2^-60", all(-45 < t[1] < -30 for t in ours)),
                 ("the table of section 6 has eps_10 under 2^-66", found["section 6"][2] < -66),
                 ("no table passes its floor", all(t[4] <= t[3] for t in found.values()))):
    print("ok  " if ok else "FAIL", name)
