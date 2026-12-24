"""Recomputes the figures of the text that no Lean theorem states."""
from fractions import Fraction as F
from glob import glob
from math import log2

ed = 2**252 + 27742317777372353535851937790883648493
p256 = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

# Section 5.3: both bounds for FROST exceed 1 from q = (p/3)^(1/3) on, about 2^83 at the order of Ed25519.
q = int((ed / 3) ** (1 / 3)) + 2**40
assert 83 <= log2(q) < 84 and F(3 * q**3, ed) >= 1 and 16 * q**2 * F(6 * q, ed) >= 1
# Section 4.7: four activations of each member against two openings, at 2^64 signatures and 2^128 hash calls.
loss = lambda q, h: q * (h + q + 1)
for w in (2, 5, 100):
    a = 4 * w * 2**64
    assert abs(loss(a, 2**128 + a) / loss(2**65, 2**128) / (2 * w) - 1) < 1e-9
# Section 7.3: 2s pivots on 3|W|s equations (two openings and an echo of each member) in 2n + 1 unknowns, for s signatures with a seed on n slots among three parties.
steps = lambda s, n: 6 * 3 * s**2 * (2 * n - s)
assert abs(sum(3 * 3 * 50 * (2 * 900 - k) for k in range(2 * 50)) / steps(50, 900) - 1) < 1e-3
assert steps(2**41, 2**41) < 2**128 < steps(2**42, 2**42) and steps(2**29, 2**64) < 2**128 < steps(2**30, 2**64)
# Section 8.1: over Z_25 a mask times the gap 5 leaves the value modulo 5.
assert all({(v + 5 * u) % 25 % 5 for u in range(25)} == {v % 5} for v in range(25))
# Section 8.2: the least MAC length over F_16 for error 2^-128 at 2^64 deliveries.
assert min(l for l in range(1, 99) if F(2**64, 16**l) <= F(1, 2**128)) == 48
# Appendix A: distance from uniform of 256 bits reduced modulo the order of P-256.
r = 2**256 - p256
assert round(log2(r * (F(2, 2**256) - F(1, p256)))) == -32
# Sizes that the pages print.
text = lambda *patterns: "".join(open(f, encoding="utf8").read() for p in patterns for f in glob(p))
base, frm = (text(f"lean/{d}/*.lean").count("\n") for d in ("Base", "Frm"))
claims, evidence = (text(f"lean/{f}.lean").count("#check ") for f in ("Claims", "Evidence"))
for page in ("README.md", "SOUNDNESS.md", "lean/README.md"):
    sizes = [f"{round(base + frm, -3):,} lines", f"{claims} security results", f" {evidence} "]
    sizes += [f"{round(base, -2):,} lines"] * (page != "SOUNDNESS.md")
    assert all(s in text(page) for s in sizes), page
# The table of changed definitions agrees with the stored run.
rows = [l.split("\t") for l in text("results/mutants.txt").split("\n") if l.count("\t") == 3]
claimed = {n for l in text("lean/claims.txt").split("\n") if l.startswith("claim ") for n in l.split()[2:]}
kind = lambda r: "sealed" if r[3].endswith(", sealed") else r[2].split(",")[0].replace("same", "survived")
for label, part in ("Definitions", [r for r in rows if r[0] not in claimed]), ("Statements", [r for r in rows if r[0] in claimed]):
    counts = [sum(kind(r) == k for r in part) for k in ("ill-formed", "witness", "proof", "sealed", "survived")]
    line = f"| {label}: {len(part):,} | " + " | ".join(f"{n:,}" for n in counts) + " |"
    assert sum(counts) == len(part) and line in text("SOUNDNESS.md"), line
assert f"{len(rows):,} changes" in text("SOUNDNESS.md")
tests = sum(text(f"lean/{l.split()[1].replace('.', '/')}.lean").count("\ntheorem ") for l in text("lean/claims.txt").split("\n") if l.endswith(" *"))
assert all(f"{tests} tests" in text(page) for page in ("README.md", "SOUNDNESS.md", "lean/README.md")), tests
print("figures agree")
