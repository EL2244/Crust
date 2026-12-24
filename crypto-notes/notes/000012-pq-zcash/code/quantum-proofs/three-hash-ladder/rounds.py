"""Round errors of the formats in shapes.txt, in bits: by the base's formula, which rests on the seeded test,
and by published bounds for the same last level. The rounds of the lanes are not counted."""
import contextlib, io, os, runpy
from math import log2

here = os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    base = runpy.run_path(here + "/../../systems/sealed-cell-design/round_errors.py")
    published = runpy.run_path(here + "/../../short-proofs/reed-solomon-polynomial-multipliers/published_bounds.py")
Q = 2**64


def last_level(text):
    """The weaker of the rounds of seeds and of points, by unique decoding and up to the Johnson bound."""
    head, (rho, _, _) = ([int(x) for x in part.split(",")] for part in text.split("/"))
    k, (fold, d, t, g) = head[6], head[-4:]
    n, w, N = t << d, 3 << fold, k + rho - 1
    bad = published["bad_values"]
    points = lambda A: g - log2(((A - 1) / n)**t + t / Q**3)
    seeds = lambda A: log2(Q) - log2(bad(n, N - 1, A, 1) + bad(n, N - 1, A, w - 1))
    unique = min(log2(Q / (n * w)), points((n + N) // 2 + 1))
    return unique, max(min(seeds(A), points(A)) for A in range(n // 6, n // 2, n // 500))


def unseeded(text):
    """Every level at the Johnson bound."""
    head = [int(x) for x in text.split(",")]
    ks, d, t, g = (head[7 + i::4] for i in range(4))
    dim = [head[6] << sum(ks[l + 1:]) for l in range(len(ks))]
    return max(max(base["level"](base["johnson"], t[l] << d[l], dim[l] - 1, t[l], g[l])[1:]) for l in range(len(ks)))


print("                 the formula             published bounds, last level")
print("format         weakest    seeds   unique  Johnson  its queries alone")
for line in open(here + "/shapes.txt"):
    name, text = line.split()
    text = text.split("@")[0]
    if "/" not in text:
        print("%-12s %9.2f" % (name, -log2(unseeded(text))))
        continue
    row = base["analyze"](text)[1]
    print("%-12s %9.2f %8.2f %8.1f %8.1f %10.1f" % (name, -log2(row[0]), -log2(row[1]), *last_level(text), -log2(row[5])))
