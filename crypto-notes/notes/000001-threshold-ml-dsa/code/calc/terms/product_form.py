#!/usr/bin/env python3
"""Rounds of the product form, and points where quantum bounds give out, for five proof pages.

Run: python3 product_form.py
Pages: proofs/product-form-test.md, quantum-database.md, adaptive-quantum-graupel.md, adaptive-quantum-gyre.md and quantum-lift.md.
Rates are read from stored outputs, and bounds come from the scripts of the pages. Each line ends with ok if the figure of the page is met.
"""
import re
import sys
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from math import comb, exp, lgamma, log, log2, pi, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
good = True


def load(name):
    spec = spec_from_file_location(Path(name).stem.replace("-", "_"), CALC / name)
    module = module_from_spec(spec)
    with redirect_stdout(StringIO()):
        spec.loader.exec_module(module)
    return module


def read(name, pattern):
    return float(re.search(pattern, (CALC / name).read_text()).group(1))


def show(label, values, met, digits=1):
    global good
    good &= met
    print(f"{label}: {', '.join(f'{v:.{digits}f}' for v in values)}; {'ok' if met else 'MISSED'}")


def root(f, low, high):
    """The point where the growing function f passes 0."""
    for _ in range(40):
        low, high = ((low + high) / 2, high) if f((low + high) / 2) < 0 else (low, (low + high) / 2)
    return low


near = lambda values, printed, digits=0: [round(v, digits) for v in values] == printed
CHALLENGES = log2(comb(256, 49)) + 49  # ML-DSA-65, FIPS 204

print("== product-form-test.md, section 4: rounds for a signature")
rate = {cut: read("obstacles/product_form.out", rf"cut 2\^-{cut}, slack 0.242:.*pass rate ([.\d]+)") for cut in (70, 131)}
test, signs = read("moulin/majority-rate.out", r"the test accepts ([.\d]+)"), read("moulin/majority-rate.out", r"_model.py take ([.\d]+)")
rounds = lambda each, p, k: each / (1 - (1 - p) ** k)
first = lambda p: next(k for k in range(1, 99) if rounds(2, p, k) < rounds(3, signs, k))
print(f"pass rates {rate[70]} and {rate[131]}; Moulin's test accepts {test} and an attempt signs with chance {signs}")
show("Moulin, 1 to 7 attempts at a time", [rounds(3, signs, k) for k in range(1, 8)], near([rounds(3, signs, k) for k in (1, 2, 3)], [5.2, 3.6, 3.2], 1), 2)
with_step = [rounds(2, rate[70] * signs / test, k) for k in (1, 2, 3)]
show("product form with Moulin's step and loss, 1 to 3 at a time", with_step, near(with_step, [6.5, 3.9, 3.0], 1), 2)
gains = [first(rate[cut] * loss) for loss in (1, signs / test) for cut in (70, 131)]
show("it gains from this many at a time, at both cuts, test alone and then with the loss", gains, gains == [3, 4, 3, 4], 0)
# Model: independent coefficients, a uniform low part of w, normal y' + c s2 of width 17,183 (Table 1), and c t0 normal with t0 uniform on 2^13 values.
width = sqrt(17183 ** 2 + 49 * (2 ** 26 - 1) / 12)
hint = width * sqrt(2 / pi) / (2 * 261888)
fits = sum(exp(lgamma(1537) - lgamma(j + 1) - lgamma(1537 - j) + j * log(hint) + (1536 - j) * log(1 - hint)) for j in range(56))
show("with no step, on a model: mean hints, chance of at most 55", [1536 * hint, fits], near([1536 * hint], [56]) and near([fits], [0.5], 1), 2)
show("rounds at 6 and 7 at a time, where it first gains", [rounds(2, rate[70] * fits, k) for k in (6, 7)], first(rate[70] * fits) == 7, 2)

print("== quantum-database.md, limitations: log2 for each stored query, at the three lengths of Table 1")
db = load("methods/_database_costs.py")
LENGTHS = ((1536, 960), (32768, 512), (64784, 512))
table = [db.costs(30, w, v, 190)["end"] for w, v in LENGTHS]
show("qubits of the table", table, near(table[:1], [12]) and near(table[2:], [16.5], 1), 2)
for cap in (30, 54):
    count = [k["end"] + k["deep"] + db.add(cap, k["d0"]) - cap for k in (db.costs(cap, w, v, 190) for w, v in LENGTHS)]
    above = [c - db.rate(cap, w, v) for c, (w, v) in zip(count, LENGTHS)]
    show(f"cap 2^{cap}, depth times width in a layer", count, all(37 <= round(c) <= 43 for c in count))
    show(f"cap 2^{cap}, bits above the rate", above, all(16 <= round(a) <= 18 for a in above))

print("== adaptive-quantum-graupel.md, after Table 4: log2 Q where a row with the ML-KEM term passes 1")
gr = load("security/adaptive-quantum-graupel.py")
ROWS = ((17, 0, log2(600)), (67, 0, log2(9900)), (17, 15, 25.9), (17, 22, 32.9), (65, 22, 37.6))


def row(q, d, t, sharings, slots):
    terms = gr.T(q, d)
    return gr.lg(terms.keys(t, one=gr.two(sharings) + (sharings > 0), ct=gr.two(slots), Kem=gr.two(slots) * 4 * terms.u ** 2))


cells = [row(128, 64, *r) for r in ROWS]
show("the column of Table 4 at depth 2^64, again", cells, near(cells, [-43.9, -39.8, -27.2, -20.2, -15.5], 1))
void = {d: [root(lambda q: row(q, d, *r), 128, 230) for r in ROWS] for d in (40, 64)}
show("depth 2^40", void[40], near(void[40], [197, 193, 181, 174, 169]), 2)
show("depth 2^64", void[64], near([a - b for a, b in zip(void[40], void[64])], [25] * 5), 2)
search = [CHALLENGES - d for d in (40, 64)]
show("the search over challenges reaches 1 at", search, near(search, [185, 161]) and all(v[1] > s > v[2] for v, s in zip(void.values(), search)))

print("== adaptive-quantum-gyre.md, opening and sections 2 and 7")
gy = load("security/adaptive-quantum-gyre.py")
total = lambda q, d, shape, rs=15, adv=None: gy.terms(q, d, 80, *shape, rs, adv)["total"]
gap = max(total(q, d, s) - gy.static_total(q, d, 80, *s, 15, None) for q, d in ((96, 64), (128, 40), (128, 64)) for s in gy.SIZES[1:])
show("largest gap of the hash terms, adaptive over static, sizes of Table 3", [gap], 2 < gap <= 2.1, 2)
under = [128 + d - 225 - total(128, d, s, None, 2 + 128 + d - 256) for s in gy.SIZES[1:3] for d in (40, 64)]
show("bits under DQ/2^225, one committee, 17 of 25 and 67 of 100, D = 2^40 and 2^64", under, near([min(under), max(under)], [7, 12]))
eps = lambda m, f: log2(max(comb(m, f + 2) * gy.ROWS, comb(m, f + 1) * gy.CLAIMS)) - gy.K
passes = lambda n: [f for f in range(1, (n + 1) // 2) if eps(n, f) > -CHALLENGES]  # f under n/2, and m = n, the largest case
least = next(n for n in range(3, 129) if passes(n))
show("the rate passes that of a challenge from this many members, and at 128 from this f", [least, passes(128)[0]], [least, passes(128)[0]] == [123, 48], 0)
show("127 of 128: the rate, and bits above a challenge", [eps(128, 63), eps(128, 63) + CHALLENGES], near([eps(128, 63) + CHALLENGES], [5.5], 1))
for d in (40, 64):
    ends = [d + root(lambda q: total(q, d, s), 128, 200) for s in gy.SIZES[3:]]
    show(f"log2 DQ where the bound passes 1, 86 and 127 of 128, D = 2^{d}, which the page rounds down", ends, all(0 <= e - p < 0.1 for e, p in zip(ends, (227.8, 217.8))), 2)

print("== quantum-lift.md, sections 5.9 and 5.10: log2")
show("challenges; D = Q where DQ passes them; the estimate at Q = 2^128, D = 2^96", [CHALLENGES, CHALLENGES / 2, 224 - CHALLENGES],
     112 < CHALLENGES / 2 < 113 and near([224 - CHALLENGES], [-1.3], 1), 2)
x = 1 + (200 - 256) / 2
show("D = Q = 2^100: x for 32-byte secrets, its square, the search", [x, 2 * x, 200 - CHALLENGES], near([x, 2 * x, 200 - CHALLENGES], [-27, -54, -25]))
gentle = lambda bits: log2(8 * (2.0 ** 128 + 2.0 ** 80)) + (80 - bits) / 2
binding = 2 * log2(pi * sqrt(2 * 2.0 ** 192) + 2 * sqrt(2) * 2.0 ** 80) + log2(2.0 ** 128 + 2.0 ** 81) - 384
show("Gentle at 48 bytes, its square, Gentle at 64 bytes, Binding at D = 2^64", [gentle(384), 2 * gentle(384), gentle(512), binding],
     near([gentle(384), 2 * gentle(384), gentle(512)], [-21, -42, -85]) and -60 < binding < -59)
sys.exit(0 if good else 1)
