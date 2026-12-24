"""The numbers that proofs/pingo-helpers-as-specified.md reads at the twenty parameter sets, and the share of streams that pass the
bounds on samplers in proofs/pingo-code-forms.md.

Run: python3 helped_as_specified.py   (seconds)

1. The sets of the specification, of the crate and of the proof (the module behind its tables) agree, and the derived numbers are the
   values of their formulas. Control: one number moved.
2. The lengths of masked entries and the word far are those of the proof. The level lies between all named groups and N - f.
3. The ranges that Lemma 4 on the code's forms reads.
4. The chances that SampleInBall passes 256 bytes and that an entry of ExpandA passes 336 candidates, and the terms paid once.
"""
import re
from fractions import Fraction
from math import comb, lcm, log2
from pathlib import Path

from mpmath import ceil, floor, log, mp, mpf

from _helped_rows import ROWS, key, steps

mp.prec = 400
NOTE, Q, failed = Path(__file__).absolute().parents[3], 8380417, []
need = lambda ok, what: failed.extend([] if ok else [what])
numbers = lambda text: [int(x.replace(",", "").replace("_", "")) for x in re.findall(r"\d[\d,_]*\d|\d", text)]
cells = [[x.strip() for x in line.strip("|").split("|")] for line in (NOTE / "specs/glaze-helped.md").read_text().splitlines() if line.startswith("|")]
KINDS = {"ramp": "ramp", "teams": "teams", "triangle": "triangle", "stock triangle": "stock"}

# the proof: kind, T, N, f, active, deviations, B, level, chain; piece; estimates
proof = {}
for r in ROWS:
    if "o" in r[10]:
        v, sizes = key(r)[:2]
        proof[r[0], r[2], r[4]] = (r[1:10], tuple(steps(v)) if v else (0, 0), tuple((s, *steps(w), *beta) for s, (w, beta) in sizes.items()))

printed, derived, keys = {}, {}, {}
for c in cells:
    if c[0] in KINDS and len(c) == 14:
        n, f, a, d1, d2 = (numbers(x)[0] for x in c[1:6])
        printed[KINDS[c[0]], n, a] = (2 * f + 1, n, f, a, d1, d2, int(Fraction(c[6]) * 10**4), int(Fraction(c[7]) * 100), int(c[8]))
        derived[KINDS[c[0]], n, a] = tuple(numbers(x)[0] for x in c[9:])
    if c[0] in KINDS and len(c) == 6:
        slots = tuple(tuple(numbers(x)) for x in re.split(r"\. (?=\d+:)", c[5])) if c[5] != "none" else ()
        keys[KINDS[c[0]], *(numbers(c[1]) if c[0] in ("ramp", "teams") else ())] = (tuple(numbers(c[4])) or (0, 0), slots, int(c[3]))
spec = {k: (x, *keys[k if k in keys else k[:1]][:2]) for k, x in printed.items()}
scale = {k: keys[k if k in keys else k[:1]][2] for k in printed}

source = (NOTE / "code/glaze/helped/src/rows.rs").read_text()
crate = {}
for kind, stock, row, piece, rest in re.findall(r"row\((\w+), (\w+), \[(.*?)\], \[(.*?)\],\s*\[(.*?)\]\),\n", source[source.index("pub const ROWS"):source.index("pub const DEALT_ROWS")], re.S):
    x, slots = tuple(numbers(row)), [numbers(e) for e in re.findall(r"estimate\((.*?)\)", rest)]
    crate["stock" if stock == "true" else kind.lower(), x[1], x[3]] = (x, tuple(numbers(piece)), tuple(tuple(e[:3 + e[0]]) for e in slots))
moved = {k: (x[:6] + (x[6] + 1,) + x[7:], *rest) if k == ("stock", 13, 7) else (x, *rest) for k, (x, *rest) in spec.items()}
need(len(proof) == 20 and proof == spec == crate and proof != moved, "the sets")

ln2 = log(mpf(2))
varpi, delta = 2**22 / ln2, ln2 / 256
SIZES = (0, 9, 11, 14, 15, 16, 19, 31, 32, 33, 57, 63)
lengths = ties = True
top = dict(bt=0, theta=0, d=0, gamma=0, extra=0)
for k, ((t, n, f, a, d1, d2, b, level, chain), _, slots) in spec.items():
    bt, v0, v1, sets = int(floor(varpi * b / 10**4)), int(ceil(mpf(level) / 100 / delta)), int(ceil((mpf(level) / 100 + 6) / delta)), comb(t - 1, f)
    extra = 44 + next(e for e in range(40) if 10**4 * 4**e > 2574**2 * sets)
    far = 256 * ((v0 + v1 + 8192) // 512)
    need(derived[k] == (bt, v0, v1, far, extra), f"derived numbers {k}")
    for m in SIZES:  # the least b with 2^(b - 1) >= 9 * 2.86 W sqrt(n_0) + 2^(m + 4), for W = 2^(m + 43)
        least = next(x for x in range(m + 6, 200) if 10**4 * (2**(x - 1) - 2**(m + 4))**2 >= 2574**2 * 4**(m + 43) * sets)
        lengths &= least == m + extra
    ties &= abs(Fraction(2 * far - (2 * (4096 - 128) + v0 + v1), 2)) < 128
    g = n - a + 1
    need(scale[k] == (lcm(*range(1, min(g, a) + 1)) if k[0] == "ramp" else 1 if k[0] == "teams" else 2), f"L {k}")
    theta = int(floor(2**63 * (1 + mpf("0.0226") * bt / 2**14 + mpf(10)**-5 / delta)))
    for name, x in (("bt", bt), ("theta", theta), ("d", scale[k] << 10 * (k[0] != "stock")), ("gamma", 1.01 * (b / 10**4)**2 / 49), ("extra", extra)):
        top[name] = max(top[name], x)
print(f"1. {len(spec)} sets; specification, crate and proof agree: {proof == spec == crate}; control seen: {proof != moved}; derived numbers and L are those of their formulas: {not failed}")

levels, seeds = True, 0
for k, ((t, n, f, a, *_), _, slots) in spec.items():
    for widest in ((n - a + 1,) if k[0] == "ramp" else range(-(-n // a), n - a + 2) if k[0] == "teams" else (2,)):
        g = max(widest, t - f)
        levels &= max([2, widest, t - f] + [s[0] for s in slots]) <= g <= n - f
        seeds = max(seeds, comb(n - 1, g - 1))
print(f"2. m + extra is the least length of the proof at all sizes m: {lengths}; far is the one nearest multiple of 256: {ties};"
      f" the level holds all named groups and is at most N - f: {levels}; at most {seeds:,} seeds are held")
need(lengths and ties and levels and seeds < 2**32, "lengths and levels")

print(f"3. Bt at most 2^{log2(top['bt']):.2f}; Theta 2^{log2(top['theta']):.2f}; D {top['d']:,}; 1.01 B^2 / 49 2^{log2(top['gamma']):.2f};"
      f" a rest on stock pieces at most {3 * 4} against 32 D = 64")
need(top["bt"] < 2**20 and top["theta"] < 2**65 and top["d"] <= 2**16 and top["gamma"] < 2**-10, "ranges")

bits = lambda x: log2(x.numerator) - log2(x.denominator)
placed = [Fraction(1)] + [Fraction(0)] * 49
for _ in range(248):  # a byte places term j + 1 with chance (208 + j) / 256
    moved = [x * Fraction(208 + j, 256) for j, x in enumerate(placed[:49])]
    placed = [x - (moved[j] if j < 49 else 0) + (moved[j - 1] if j else 0) for j, x in enumerate(placed)]
ball = 1 - placed[49]
entry = sum(comb(336, j) * Fraction(Q, 2**23)**j * Fraction(2**23 - Q, 2**23)**(336 - j) for j in range(256))
name = Fraction(2**64, 2**384) + Fraction(1, 2**424)
once = Fraction(2, 2**256) + name + Fraction(25 * (2**64 + 1), 2**512) + 25 * (3 + Fraction(5 * 2**64 + 2, 2**256)) / 2**256
rest = lambda r: log2(25 * (3.0001 * 2**17 * (r + 1) + r * r + r * 2**-61 + 2**-1.9 + 2**1.1)) - 256  # the signer's term, less its part in calls
print(f"4. SampleInBall 2^{bits(ball):.2f}; an entry of ExpandA 2^{bits(entry):.2f}; with the bytes of Name at 2^64 runs 2^{bits(name):.2f};"
      f" all terms in calls paid once, at 25 holders and 2^64 runs each, 2^{bits(once):.2f};"
      f" the rest of the term for rejected tries over 25 keys 2^{rest(2**64):.2f}, and at 2^10 runs 2^{rest(2**10):.2f}")
need(ball < Fraction(1, 2**424) and entry < Fraction(1, 2**424) and bits(name) < -319.9 and bits(once) < -249.7
     and rest(2**64) < -123 and rest(2**10) < -220, "the chances")
print("all checks and controls hold" if not failed else "FAILED: " + ", ".join(failed))
