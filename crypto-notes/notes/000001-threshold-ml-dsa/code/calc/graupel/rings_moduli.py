"""The bounds that the rows of Table 1 in security/generator-rings.md put into the noise certificate, and the moduli at which blocks pass.

Run: python3 rings_moduli.py (needs mpmath and numpy)
Part 1 bounds the three sizes of a key for denser distributions, each at a tail of 2^-133 as for the specified key. Entries with variance v
have E exp(ts) <= exp(v t^2 / 2). So the size |z| at an embedding follows by Markov's inequality on I_0(u|z|), the energy on a set by the
Gaussian comparison in Appendix A of proofs/graupel-keygen.md, and the energy on half of all embeddings from 49,280 times the squared norm.
Part 2 counts how errors by the standard's method widen norms, the masks of key generation and the bound that
it tests, with the widths of keygen.out. The tested bound is taken in proportion to an honest projection, which is a count and no proof.
Part 3 reads code/prototypes/graupel-moduli/runs.txt, tests that each run took these bounds, and puts its worst case of the last stage into
the error at the lock of proof-numbers.py. No security level is computed here.
Controls: the tails that Lean states for both keys, the error at the lock as printed, drawn keys, and runs that must not pass.
"""
import math
import pathlib
import re

import numpy as np
from mpmath import besseli, exp, floor, log, mp, mpf, sqrt

mp.dps = 40
here = pathlib.Path(__file__).parent
N, M, TAIL = 61440, 197120, mpf(2)**-133
lg = lambda x: float(log(x, 2))
up = lambda x: float("%.3e" % (float(x) + 10**(math.floor(math.log10(x)) - 3) / 2))


def ok(what, test):
    print("ok  " if test else "FAIL", what)


def least(tail, low, level=TAIL):
    high = 4 * low
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (low, mid) if tail(mid) <= level else (mid, high)
    return up(high)


size = lambda v, r, n=N, count=N / 2: count * min(exp(n / 4 * v * u * u) / besseli(0, u * r) for u in (r / (n / 2 * v) * (1 - mpf(k) / 1000) for k in range(20)))
chi = lambda d, z: exp(-d / 2 * (z - 1 - log(z)))
sets = lambda v, x: 120 * chi(512, x / (256 * 256 * 241 * v))
entropy = lambda a, p: a * log(a / p) + (1 - a) * log((1 - a) / (1 - p))
half = lambda v, x: exp(-N * entropy((floor(x / 49280) + 1) / N, v)) if v < 1 else chi(N, x / (49280 * N * v))

print("== Bounds on the key: size at an embedding, energy on a set of 256, energy on one of each conjugate pair")
LAWS = {"Pr[0] = 1/2": mpf(1) / 2, "uniform ternary": mpf(2) / 3, "Gaussian, 3.19": mpf("3.19")**2}
KEY = {"as specified": (643.8, 2255000, 230680000)}
for name, v in LAWS.items():
    KEY[name] = least(lambda r: size(v, r), 8 * sqrt(N / 2 * v)), least(lambda x: sets(v, x), 256 * 256 * 241 * v), least(lambda x: half(v, x) if v > 1 or x < 49280 * (N - 1) else 0, 49280 * N * v)
    print("  %s: %.4g, %.4g, %.4g" % (name, *KEY[name]))
a = lg(size(mpf(1) / 2, mpf("902.5"), 15360, 15360))  # Lean counts all embeddings, and not the conjugate pairs
b = lg(half(mpf(1) / 16, 230680000))
ok("control: the tails of Lean for the opening key at 902.5 and for the specified key at 230,680,000, 2^%.2f and 2^%.2f" % (a, b), -134 < a <= -133 and -134 < b <= -133)
basis = [np.exp(2j * np.pi * np.outer(np.arange(1, r), np.arange(1, r)) / r) for r in (5, 7, 11)]


def sizes(s):
    z = np.fft.fft(s.reshape(4, 6, 10, 256) * np.exp(1j * np.pi * np.arange(256) / 256), axis=3)
    z = abs(np.einsum("ai,bj,ck,ijkx->abcx", *basis, z, optimize=True))**2
    return math.sqrt(z.max()), z.sum(3).max(), z.sum() / 2


rng, weight = np.random.default_rng(1), np.exp(-np.arange(-60, 61)**2 / (2 * 3.19**2))
draw = {"Pr[0] = 1/2": lambda: rng.choice([-1, 0, 1], N, p=[.25, .5, .25]), "uniform ternary": lambda: rng.integers(-1, 2, N),
        "Gaussian, 3.19": lambda: rng.choice(np.arange(-60, 61), N, p=weight / weight.sum())}
for name, v in LAWS.items():
    seen = np.array([sizes(draw[name]()) for _ in range(40)])
    near = least(lambda r: size(v, r), 2 * sqrt(N / 2 * v), mpf(1) / 8), least(lambda x: sets(v, x), 256 * 256 * 241 * v, mpf(1) / 8)
    above = lambda k: [int((seen[:, i] > near[i] * k**(i + 1)).sum()) for i in (0, 1)]
    ok("40 drawn keys, %s: at most %.2f, %.2f and %.2f of the bounds; %d and %d pass the first two at a tail of 1/8" % (name, *(seen.max(0) / KEY[name]), *above(1)),
       all(seen.max(0) < KEY[name]) and max(above(1)) <= 5)
    ok("control: with the deviation taken a fifth lower, %d and %d pass them" % tuple(above(0.8)), min(above(0.8)) > 20)

print("== Errors by the standard's method")
keygen = (here / "keygen.out").read_text()
width = lambda name: float(re.search(name + r": \d+ values, deviation ([\d.]+)", keygen)[1])
spectrum = [(1, 256)]
for r in (5, 7, 11):  # a reduced coefficient is the difference of two, so each odd prime r gives the covariance I + J of size r - 1
    spectrum = [(x * y, m * k) for x, m in spectrum for y, k in ((1, r - 2), (r, 1))]
trace, top = sum(x * m for x, m in spectrum), max(x for x, _ in spectrum)
edge = lambda sp: math.sqrt(min(512 / s + sum(m * x / (1 - s * x) for x, m in sp) for s in np.linspace(1e-6, 0.999 / max(x for x, _ in sp), 20000)) / 2)
usual, proved = edge(spectrum) / edge([(1, N)]), (math.sqrt(trace / 2) + math.sqrt(top) * (205.28 - math.sqrt(N / 2))) / 205.28
print("  norms grow %.2f times, and %.0f times at the standard's width" % (math.sqrt(trace / N), math.sqrt(trace / N * M)))
print("  masks follow the norm of the projection: %.2f times at its usual value, %.2f times by the bound of Appendix A at the same tail" % (usual, proved))
tested = lambda g: max(math.sqrt((s * s * trace / 2 + (g * t)**2) / (s * s * N / 2 + t * t))
                       for s, t in ((width("row error"), width("projection mask, long")), (width("seed error"), width("projection mask, seed"))))
print("  tested bounds grow %.2f and %.2f times; the second is %.0f at the standard's width" % (tested(usual), tested(proved), tested(proved) * math.sqrt(M)))
pi = rng.choice([-1., 0., 1.], (512, 4, 6, 10, 256), p=[.25, .5, .25]).astype(np.float32)
wide = pi
for axis in (1, 2, 3):
    wide = np.concatenate([wide, -wide.sum(axis, keepdims=True)], axis)
norm = lambda x: math.sqrt(np.linalg.eigvalsh(x.reshape(512, -1).astype(np.float64) @ x.reshape(512, -1).T.astype(np.float64)).max())
ok("control: one drawn projection has the norms %.0f and %.0f, beside %.0f and %.0f" % (norm(pi), norm(wide), edge([(1, N)]), edge(spectrum)), abs(norm(wide) / edge(spectrum) - 1) < 0.02)

print("== The runs")
P, digits = 769, sum(769**j for j in range(4))
lock = lambda v, b, product=-110.09: math.log2(2**11 * 384 * (729 * (digits * 2**-101.49 + 2**-118.41) + 31 * (digits * (9 * 729 * 2**v / 16 + 2**product) + 9 * 729 * 2**b / 16 + 2**product)))
printed = float(re.search(r"lock, whole error: 2\^(-[\d.]+)", (here / "proof-numbers.out").read_text())[1])
ok("control: the error at the lock is 2^%.4f, as proof-numbers.out prints it; the proof takes 2^-43.63" % lock(-118.55, -123.9), abs(lock(-118.55, -123.9) - printed) < 1e-4)
rows = {}
for run in (here / "../../prototypes/graupel-moduli/runs.txt").read_text().split("\n$ moduli")[1:]:
    head, first, *lines = run.splitlines()
    args, name = dict(x.split("=") for x in head.split("(")[0].split()), head[head.index("(") + 1:-1]
    law = min((k for k in LAWS if k in name), key=name.index, default="as specified")
    want = tested(proved) * (math.sqrt(M) if "standard's width" in name else 1) if "standard" in name else 1
    key = map(float, args.get("key", "643.8,2255000,230680000").split(","))
    assert all(x >= y for x, y in zip(key, KEY[law], strict=True)) and float(args.get("errors", 1)) >= want, name
    fixed = tuple(map(float, re.search(r"modulus ([\d.]+) .*at most (\d+);.*2\^(\S+), 2\^(\S+), .*2\^(\S+), 2\^(\S+)", first).groups()))
    rows.setdefault((name, fixed), []).extend([float(x) for x in re.search(r"\[(.*)\]", l)[1].split(",")] for l in lines if l.startswith("block"))
for (name, (bits, most, v, b, low_v, low_b)), rooms in rows.items():
    room = min(map(min, rooms))
    said = "%s: %.1f bits, %d of %d blocks pass, least room %.2f" % (name, bits, sum(min(r) > 0 for r in rooms), len(rooms), room)
    if name.startswith("tighter"):
        print("    ", said)
        continue
    ok(said, (room > 0) != name.startswith("control") and lock(low_v, low_b) < -43.63)
    if room > 0:
        need = "" if lock(v, b) < -43.63 else ", so this row needs the low Frobenius key, which gives 2^%.4f" % lock(low_v, low_b)
        print("       derived rows within %d; further terms 2^%.2f, 2^%.2f; error at the lock 2^%.4f%s" % (most, v, b, lock(v, b), need))
real, emulated = (np.mean(r, axis=0) for (name, _), r in rows.items() if "prime 9" in name)
ok("control: a real prime and its emulated size give mean rooms within %.2f bit" % abs(real - emulated).max(), abs(real - emulated).max() < 0.05)
small = math.log2(2 * math.sqrt(512 * 77))
bear = max(x / 10 for x in range(100) if lock(-118.55, -123.9, -110.09 + x / 10) < -43.63)
print("If the rows of the small ring take the standard's width too, their norms grow 2^%.1f times, a product by a lock secret has the error 2^%.1f" % (small, -110.09 + small))
print("or more, and the error at the lock is 2^%.3f. The special primes 29 and 30 then need %.1f bits more to keep 2^-43.63, and %.1f to keep 2^-110.09."
      % (lock(-118.55, -123.9, -110.09 + small), small - bear, small))
