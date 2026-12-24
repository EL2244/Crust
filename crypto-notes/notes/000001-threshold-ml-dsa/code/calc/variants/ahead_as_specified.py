"""The numbers that the theorem for the specified form of Pingo with helpers ahead reads at its seventeen parameter sets.

Run: python3 ahead_as_specified.py   (seconds)

1. The sets of the specification, of the crate and of the proof agree, and the derived numbers are the values of their formulas.
   Control: one number moved.
2. The lengths of masked entries and the word far are those of the proof. The level is N - f and holds all named groups.
3. The ranges that Lemma 4 on the code's forms reads, and the words in which the crate forms a rest, at 13 deviations of each draw.
4. The field values of a series with its share of the pool, and the terms that are paid once.
"""
import re
from fractions import Fraction
from math import comb, lcm, log2, sqrt
from pathlib import Path

from mpmath import ceil, floor, log, mp, mpf

from _helped_rows import ROWS, key, steps

mp.prec = 400
NOTE, failed = Path(__file__).absolute().parents[3], []
need = lambda ok, what: failed.extend([] if ok else [what])
numbers = lambda text: [int(x.replace(",", "").replace("_", "")) for x in re.findall(r"\d[\d,_]*\d|\d", text)]
table = lambda name: [[x.strip() for x in line.strip("|").split("|")] for line in (NOTE / name).read_text().splitlines() if line.startswith("|")]
KINDS = {"ramp": "ramp", "triangle": "triangle", "stock triangle": "stock"}
slots = lambda cell: tuple(tuple(numbers(x)) for x in re.split(r"\. (?=\d+:)", cell)) if cell != "none" else ()

proof = {}
for r in ROWS:
    v, sizes, centre = key(r)[:3]
    if "a" in r[10] and centre is None:
        proof[r[0], r[2], r[4]] = (r[1:10], tuple(steps(v)) if v else (0, 0), tuple((s, *steps(w), *beta) for s, (w, beta) in sizes.items()))

printed, derived, keys = {}, {}, {}
def row(kind, n, f, c):
    d1, d2 = (numbers(x)[0] for x in c[:2])
    printed[kind, n, f + 1] = (2 * f + 1, n, f, f + 1, d1, d2, int(Fraction(c[2]) * 10**4), int(Fraction(c[3]) * 100), int(c[4]))
    derived[kind, n, f + 1] = tuple(numbers(x)[0] for x in c[5:])
for c in table("specs/glaze-helped.md"):
    if c[0] in KINDS and len(c) == 14 and int(c[3]) == int(c[2]) + 1:
        row(KINDS[c[0]], int(c[1]), int(c[2]), c[4:])
    if c[0] in KINDS and len(c) == 6:
        keys[KINDS[c[0]], *(numbers(c[1]) if c[0] == "ramp" else ())] = (tuple(numbers(c[4])) or (0, 0), slots(c[5]), int(c[3]))
for c in table("specs/glaze-helped-ahead.md"):
    if c[0] in KINDS and len(c) == 13:
        row(KINDS[c[0]], int(c[1]), int(c[2]), c[3:])
    if re.fullmatch(r"\d+; \d+", c[0]) and len(c) == 5:
        keys["ramp", *numbers(c[0])] = (tuple(numbers(c[3])), slots(c[4]), int(c[2]))
spec = {k: (x, *keys[k if k in keys else k[:1]][:2]) for k, x in printed.items()}
scale = {k: keys[k if k in keys else k[:1]][2] for k in printed}

source = (NOTE / "code/glaze/helped/src/rows.rs").read_text()
crate = {}
for part in (source[source.index("pub const ROWS"):source.index("pub const DEALT_ROWS")], source[source.index("pub const LATER"):source.index("pub fn ahead")]):
    for kind, stock, x, piece, rest in re.findall(r"row\((\w+), (\w+), \[(.*?)\], \[(.*?)\],\s*\[(.*?)\]\),\n", part, re.S):
        x, e = tuple(numbers(x)), [numbers(y) for y in re.findall(r"estimate\((.*?)\)", rest)]
        if x[3] == x[2] + 1:
            crate["stock" if stock == "true" else kind.lower(), x[1], x[3]] = (x, tuple(numbers(piece)), tuple(tuple(y[:3 + y[0]]) for y in e))
moved = {k: (x[:6] + (x[6] + 1,) + x[7:], *rest) if k == ("ramp", 13, 7) else (x, *rest) for k, (x, *rest) in spec.items()}
need(len(proof) == 17 and proof == spec == crate and proof != moved, "the sets")

ln2 = log(mpf(2))
varpi, delta = 2**22 / ln2, ln2 / 256
SIZES = (0, 9, 11, 14, 15, 16, 19, 31, 32, 33, 57, 63)
lengths = ties = levels = True
top = dict(b=0, bt=0, theta=0, d=0, gamma=0, known=0, share=0, seeds=0, values=0, sums=0)
for k, ((t, n, f, a, d1, d2, b, level, chain), piece, est) in spec.items():
    bt, v0, v1, sets = int(floor(varpi * b / 10**4)), int(ceil(mpf(level) / 100 / delta)), int(ceil((mpf(level) / 100 + 6) / delta)), comb(t - 1, f)
    extra = 44 + next(e for e in range(40) if 10**4 * 4**e > 2574**2 * sets)
    far = 256 * ((v0 + v1 + 8192) // 512)
    need(derived[k] == (bt, v0, v1, far, extra), f"derived numbers {k}")
    for m in SIZES:
        least = next(x for x in range(m + 6, 200) if 10**4 * (2**(x - 1) - 2**(m + 4))**2 >= 2574**2 * 4**(m + 43) * sets)
        lengths &= least == m + extra
    ties &= abs(Fraction(2 * far - (2 * (4096 - 128) + v0 + v1), 2)) < 128
    widest = n - a + 1 if k[0] == "ramp" else 2
    g = max(widest, t - f)
    levels &= g == n - f and max([2, widest, t - f] + [s[0] for s in est]) <= g
    need(scale[k] == (lcm(*range(1, min(widest, a) + 1)) if k[0] == "ramp" else 2), f"L {k}")
    known = share = 0
    if k[0] == "ramp":  # a party holds each piece whose holders hold it; j of the holders, itself among them, are active
        for j in range(1, a + 1):
            count = comb(a - 1, j - 1) * comb(n - a, widest - j) if widest >= j else 0
            weight = sum(abs(s[3 + i]) * comb(j - 1, i) * comb(widest - j, s[0] - 1 - i) for s in est for i in range(s[0]) if s[0] - 1 - i >= 0)
            known += count * weight * 13 * sqrt(piece[0])
            share += count * scale[k] // j * 13 * sqrt(piece[0])
        known += sum(abs(s[3 + i]) * comb(a - 1, i) * comb(n - a, s[0] - 1 - i) * 13 * sqrt(s[1]) for s in est for i in range(s[0]))
    theta = int(floor(2**63 * (1 + mpf("0.0226") * bt / 2**14 + mpf(10)**-5 / delta)))
    places = 345 * a + 128 * a + 1  # modulo P, for a series in the plain form and a whole pool: pieces and hand pads
    values = places * f * a + (19 + 41) * a + 3 * a + 3 + a * (a + 2)
    for name, x in (("b", b), ("bt", bt), ("theta", theta), ("d", scale[k] << 10 * (k[0] != "stock")), ("gamma", 1.01 * (b / 10**4)**2 / 49),
                    ("known", scale[k] * known + 2**19), ("share", share), ("seeds", comb(n - 1, g - 1)), ("values", values), ("sums", sets)):
        top[name] = max(top[name], x)
print(f"1. {len(spec)} sets; specification, crate and proof agree: {proof == spec == crate}; control seen: {proof != moved}; derived numbers and L are those of their formulas: {not failed}")
print(f"2. m + extra is the least length of the proof at all sizes m: {lengths}; far is the one nearest multiple of 256: {ties};"
      f" the level is N - f and holds all named groups: {levels}; at most {top['seeds']:,} seeds are held")
need(lengths and ties and levels, "lengths and levels")
print(f"3. B at most {top['b'] / 10**4}; Bt 2^{log2(top['bt']):.2f}; Theta 2^{log2(top['theta']):.2f}; D {top['d']:,}; 1.01 B^2 / 49 2^{log2(top['gamma']):.2f};"
      f" L known 2^{log2(top['known']):.2f} and a share 2^{log2(top['share']):.2f}, each against 2^62; a sum of series bits at most {top['sums']:,}, against 2^14")
need(top["b"] <= 1294 and top["bt"] < 2**20 and top["theta"] < 2**65 and top["d"] <= 430080 and top["gamma"] < 2**-10
     and top["known"] < 2**62 and top["share"] < 2**62 and top["sums"] < 2**14, "ranges")
bits = lambda x: log2(x.numerator) - log2(x.denominator)
name = Fraction(2**64, 2**384) + Fraction(1, 2**424)
once = Fraction(2, 2**256) + name + Fraction(17 * (2**64 + 1), 2**512) + 17 * (3 + Fraction(5 * 2**64 + 2, 2**256)) / 2**256
print(f"4. field values of a series and its pool at most 2^{log2(top['values']):.2f}; the bytes of Name at 2^64 runs with the bounds on samplers 2^{bits(name):.2f};"
      f" all terms in calls paid once, at 17 holders and 2^64 runs each, 2^{bits(once):.2f}")
need(top["values"] < 2**19 and bits(name) < -319.9 and bits(once) < -250.2, "the terms")
print("all checks and controls hold" if not failed else "FAILED: " + ", ".join(failed))
