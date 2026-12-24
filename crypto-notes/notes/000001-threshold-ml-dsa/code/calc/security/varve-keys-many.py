# Constants, the small case and the levels of proofs/varve-keys-many.md, the last in the models of the margins.
# Run: python3 varve-keys-many.py
import copy, importlib, itertools, os, sys
from fractions import Fraction
from math import log2
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")  # the shared module of the folder margins
P = 3329

# The matrix seed is the low 256 bits of a uniform number below P^44.
total, r = P ** 44, P ** 44 % 2 ** 256
far = Fraction(r * (2 ** 256 - r), 2 ** 256 * total)
print("distance of the matrix seed from uniform: 2^%.1f" % (log2(far.numerator) - log2(far.denominator)))
assert far < Fraction(1, 2 ** 261)
# A coefficient is half the sum of four signs, so its largest mass is 6/16.
mass = max(sum(1 for x in itertools.product((1, -1), repeat=4) if sum(x) == 2 * c) for c in range(-2, 3))
print("largest mass of a secret: (%d/16)^1024 = 2^%.1f" % (mass, 1024 * log2(mass / 16)))
assert 1.5 ** 2 * 2 ** (1024 * log2(mass / 16) + 2 * 723) < 1  # sqrt(x) + x/2 <= 1.5 sqrt(x) for x <= 1

# Four dealers, three extracted rows. The constants c give (d, 0, 0), and they form a line.
rows = lambda c: [sum(j ** l * c[j - 1] for j in range(1, 5)) % P for l in range(3)]
kernel, start = (-1, 3, -3, 1), (3, -3, 1, 0)
assert rows(kernel) == [0, 0, 0] and rows(start) == [1, 0, 0]
line = [[(a + t * k) % P for a, k in zip(start, kernel)] for t in range(P)]
print("most zero constants on the line of solutions: %d" % max(c.count(0) for c in line))
moved = [a + 3 * k for a, k in zip(start, kernel)]
print("constants", start, "move to", tuple(moved), "before dealer 1 is read; extracted", rows(moved))

files = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds")]
instances, designs = margins.load(files)
pricers = {n: margins.Pricer(instances, designs, m) for n, m in margins.models().items()}
base = lambda model, N: copy.deepcopy(next(d for d in designs if d.get("entry") == "varve-keys-secret" and d["model"] == model and d["setting"]["N"] == N))
core = lambda name, loss, **kw: dict({"instance": name, "role": "core", "loss": {"x": loss}}, **kw)
h = lambda x, short: {"log2": x, "short": short}
# Honest work in hash calls: the sessions as in the margins, the streams of f + 1 batches for each target (both ends,
# 136 bytes a call), and 40 calls for each sealing.
HONEST = "log2(2**(S + V)*2*N*N + 2**Kk*(f + 1)*2*N*(N - 1)*ceil(16492/(N - f)*1.5*4096/3329/136) + 40*2**Km)"
run_wide = lambda items: [x for x in items if "Km" not in x["log2"] and x["log2"] != "-261"]  # the terms of the whole run


def classical(N):
    """Theorem 1. Kk counts targets and Km slots, and hashed coins triple the search term."""
    d = base("ROM", N)
    d["counts"]["Kk"] = 0
    d["let"]["Hn"] = HONEST
    d["terms"] = [t for t in d["terms"] if t["role"] != "core"] + [core("key-256", "1 + Kk"), core("mlkem-1024", "Km")]
    d["hash"] = run_wide(d["hash"]) + [h("log2(3) + Km + Qh - 256", "search on message keys")]
    d["stat"] = run_wide(d["stat"]) + [h(x, "") for x in ("Kk - 261", "Km - 174.8", "Nv - 256", "log2(3) + Km + Hn - 256")]
    return d


def quantum(N):
    """Theorem 5, with hashed coins and no test of a seed of the table."""
    d = base("QROM", N)
    d["counts"]["Kk"] = 0
    d["let"]["Hn"] = HONEST
    d["let"]["rd"] = "sqrt(2**D*q) + sqrt(2**D*n)"
    d["terms"] = [t for t in d["terms"] if t["role"] != "core"] + [
        core("key-256", "1 + Kk"), core("mlkem-1024", "Km"),
        core("mlkem-1024", "1 + (D + Km)/2", power=0.5, runs="log2(1 + 2**(Hn - Qh))")]
    d["hash"] = run_wide(d["hash"]) + [
        h("log2(4 + 4*sqrt(2)) + (Km - 256)/2 + log2(rd)", "search on message keys"),
        h("1 + Km + D/2 - 128", "equal keys"), h("log2(12) + Km + Qh - 256", "finds"), h("(Kk + log2(q + n))/2 - 723", "redrawn cells")]
    d["stat"] = run_wide(d["stat"]) + [h(x, "") for x in ("Kk - 261", "Km - 174.8", "Nv - 256", "log2(12) + Km + Hn - 256", "1 + 2*Km - 256")]
    return d


def show(name, c, q, over):
    g, a, b = pricers["gates"].level(c, over), pricers["q40"].level(q, over), pricers["q64"].level(q, over)
    print("  %-34s gates %.1f (%s), core terms %.1f, online %.1f; depth 2^40 %.1f, 2^64 %.1f, online %.1f" % (
        name, g[0], g[2], pricers["gates"].level(c, over, "core")[0], pricers["gates"].online(c, over), a[0], b[0], pricers["q40"].online(q, over)))
    return [round(x[0], 1) for x in (g, a, b)]


for N in (10, 25, 100):
    print("N = %d, 2^20 epochs, log2 N_ct = %.1f" % (N, pricers["gates"].env(base("ROM", N), None, {})["Nct"]))
    one = show("one view and message", base("ROM", N), base("QROM", N), {})
    many = [show("2^%d targets, 2^%d slots" % (kk, km), classical(N), quantum(N), {"Kk": kk, "Km": km}) for kk, km in ((0, 1), (26, 27), (26, 36), (34, 44))]
    assert all(abs(a - b) < 0.11 for a, b in zip(one, many[0])) and one[2] - many[-1][2] > 5
    show("2^36 pairs, as a factor", base("ROM", N), base("QROM", N), {"Km": 36})
for name, d, over in (("the bound for one view", base("QROM", 25), {}), ("Theorem 5", quantum(25), {"Km": 1})):
    print("17 of 25, one message, %s: the bound reaches 1 at work %s; work over its square %s" % (name, *(
        [round(pricers[m].level(d, over, None, power)[at], 1) for m in ("q40", "q64")] for power, at in ((1, 3), (2, 0)))))
print("at each size one target gives the levels of the bound for one view and message, and 2^34 targets do not: pass")
