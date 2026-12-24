#!/usr/bin/env python3
"""The terms, plateaus and margins of proofs/glaze-lasting-quantum-steps.md.
Run: python3 glaze_lasting_quantum_steps.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)

Part 1 compares a chain with a search on the three hashes of Lemma 4, and counts the entries of a witness.
Part 2 adds the terms of the tables to the terms in queries of glaze_lasting_quantum_keys.py.
Part 3 charges the load of the tables by the linear rule of security/margins.md: the plateau of the new terms, the work below which they
lie over the line of a stock key, and the margins of the whole bound, with the best length M of a table at each work: over all work,
where the bound reaches 1, and over the work at which the bound lies above a mark (the online error, or a named advantage).
The narrower instances take the stored price less the shift in core-SVP with a quantum sieve, as in three_tables.py.
Controls: with no table the margins are those of glaze_lasting_quantum_keys.py, and form (a) fails at 2^64 runs.
"""
import copy
import importlib
import os
import sys
from math import ceil, comb, floor, log, log2, sqrt
from multiprocessing import get_context

import mpmath as mp

import glaze_lasting_quantum_keys as gk
import three_tables as tt

mp.mp.prec = 300
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
above, below = (lambda x: ceil(10 * x - 1e-6) / 10), (lambda x: floor(10 * x + 1e-6) / 10)
P, QM, D0 = mp.mpf(240 * 8380417 * 8192 + 1), mp.mpf(2**132 - 10239), two(-512)
bad = 0


def check(name, ok):
    global bad
    bad += not ok
    print(f"  {name}: {'ok' if ok else 'FAIL'}")


# Part 1.
search = lambda q, d, n, e: (rt(n * e) + 2 * rt(d * q * e)) ** 2


def chain(q, d, n, e, w):
    a = 2 * (rt(e) + rt((2 * w + 2) * (q + n) * D0)) * rt(d * q) + n * rt(3 * (q + n) * D0)
    return (a + rt(n * e + 2 * a * rt(n * e))) ** 2


print("Part 1, a chain for a search; n = 2^104, 17 of 25, 2^10 set-ups")
rounds = max(max((n + 1) // 2, 1 + ((n + 1) // 2 - 1).bit_length(), 3) for n in range(4, 24))
print(f"  rounds of a program, at most {rounds}; entries of a witness for the weights of a coin, at most {rounds + 5}")
check("17 entries", rounds + 5 == 17)
phi = 9 * (1 + two(10) * ((1 + two(-11)) ** (31 * 16) - 1))
n = two(104)
worst = 0
for q, d, lanes in ((96, 32, 5), (96, 64, 5), (128, 32, 6), (128, 64, 6), (128, 96, 6)):
    row = []
    for e, w, f in ((P**-lanes, 5, phi), (QM**-2, 5, phi), ((2 / (P - 1)) ** lanes, 17, 1)):
        worst = max(worst, lg(chain(two(q), two(d), n, e, w) / search(two(q), two(d), n, e)))
        row.append((above(lg(f * search(two(q), two(d), n, e))), above(lg(f * chain(two(q), two(d), n, e, w)))))
    print(f"  {lanes} lanes, Q = 2^{q}, D = 2^{d}: lanes {row[0][0]} to {row[0][1]}, second hash {row[1][0]} to {row[1][1]}, coin {row[2][0]} to {row[2][1]}")
check(f"a chain adds {worst:.3f} bit at most at these counts, under a tenth", worst < 0.1)
peak = max(lg(chain(two(q / 4), 1, n, e, w) / search(two(q / 4), 1, n, e)) for q in range(0, 520) for e, w in ((P**-5, 5), (QM**-2, 5), ((2 / (P - 1)) ** 5, 17)))
check(f"and {peak:.2f} bit at most for each DQ up to 2^130, about one bit", peak < 1.01)
far = max(lg(chain(two(q), two(d), two(c), e, w) / search(two(q), two(d), two(c), e)) for c in range(41, 121) for q in range(0, 161, 8) for d in (0, min(q, 32), min(q, 64))
          for k in (5, 6) for e, w in ((P**-k, 5), (QM**-2, 5), ((2 / (P - 1)) ** k, 17)))
check(f"and {far:.2f} bit at most for each n up to 2^120, at five and six lanes", far < 1.2)
room = min(lg(o["all"] / x) for wide, q in ((False, 96), (True, 128)) for toss in (False, True) for d in (32, 64) for o in [gk.terms(two(q), two(d), wide=wide, toss=toss)] for x in (o["wt"], o["coin"]))
check(f"each of these terms lies {room:.1f} bits or more under the sum of its line", room > 15)

# Part 2.
print("Part 2, terms in queries with tables; row 142, n = 2^104, 2^10 set-ups, n_g = 64 Q_run + 2^64")
check("a session has 64 samples at most", 16384 // 256 == 64)
check("five more finite draws for each coefficient of a run cost under 2^-383", 5 * 16384 * two(-400) < two(-383))
late = tt.levers.engine.ROWS["late 256"]
width = min(next(float(v) for w, v, _, _ in tt.lpr.figures("", dict(late, lanes=k)) if "sigma_0" in w) - 1e-4 for k in (3, 5, 6))
print(f"  sigma_0 over {width:.3f}; exponent for a run in form (a) 2^{lg(16384 * tt.three(2, width)):.1f}")
check("the premise sigma_0 > 3.878 gives 2^-54; control, 3.87 does not", width > 3.878 and 16384 * tt.three(2, 3.878) < two(-54) < 16384 * tt.three(2, 3.87))
check("80 layouts of claims at most: 20 chains, two combs, a flag for the tree", len(range(4, 24)) * 2 * 2 == 80 < 2**7 and 2**7 * QM**-5 < two(-140) * D0)
check("under 2^-54 in form (a), and the bracket of form (b) under the printed one", 16384 * tt.three(2, width) < two(-54) and tt.real(1.7, width) < tt.printed(3.2, width))
factor = lambda form, runs, size: (mp.e ** (runs * two(-54)) if form == "a" else 1) / (1 - tt.miss(form, 64 * runs, size))


def total(q, d, form, runs, size, **k):
    """An upper bound on the nested sum: both roots of the tables stand outside, under the factors eta_E and eta'."""
    x = 2 * rt(mp.mpf("1.001") * two(0.25)) * tt.tab(q, d, 64 * runs + two(64), size)
    return factor(form, runs, size) * (rt(gk.terms(q, d, runs=runs, **k)["all"]) + x) ** 2


def void(d, form, runs, **k):
    lo, hi = float(d), 256.0 - d
    for _ in range(50):
        mid = (lo + hi) / 2
        size = max(16 * (two(mid) + 64 * runs + two(64)), two(112))
        lo, hi = (mid, hi) if total(two(mid), two(d), form, runs, size, **k) < 1 else (lo, mid)
    return below(lo)


for r in (36, 46, 55, 64):
    print(f"  2^{r} runs: least log2 M for eps_M <= 0.04: form (a) {next(e for e in range(20, 300) if tt.miss('a', two(r + 6), two(e)) <= 0.04)}, form (b) {next(e for e in range(20, 300) if tt.miss('b', two(r + 6), two(e)) <= 0.04)}; bits of the factor on noise in form (a) {float(two(r - 54) / mp.log(2)):.3f}")
for wide, q, e in ((False, 96, 112), (True, 128, 130)):
    for toss in (False, True):
        cells = []
        for d in (32, 64):
            new, was = above(lg(total(two(q), two(d), "b", two(64), two(e), wide=wide, toss=toss))), above(lg(gk.terms(two(q), two(d), wide=wide, toss=toss)["all"]))
            cells.append(f"D = 2^{d}: (2 x_tab)^2 {above(2 * lg(2 * tt.tab(two(q), two(d), two(70) + two(64), two(e))))}, all {new} for {was}, void from 2^{void(d, 'b', two(64), wide=wide, toss=toss)} for 2^{below(gk.void(d, wide=wide, toss=toss))}")
            bad += new > was + 0.11
        print(f"  form (b), 2^64 runs, {'wide' if wide else 'narrow'}, {'tossed' if toss else 'plain'}, Q = 2^{q}, M = 2^{e}: " + "; ".join(cells))
print("  at n_g = 2^104, D = 2^32: (2 x_tab)^2 " + ", ".join(f"{above(2 * lg(2 * tt.tab(two(q), two(32), two(104), two(e))))} at Q = 2^{q}, M = 2^{e}" for q, e in ((96, 112), (128, 130))))
print(f"  at M = 3 Q the count 3 M passes 2^180 from Q = 2^{below(180 - log2(9))}, and the load of form (b) passes its price from Q = 2^{below(204.75 - 1.59 - tt.BITS['b'][0] - log2(3))}")

# Part 3.
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "margins"))
margins = importlib.import_module("_margins")
files = ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")
instances, designs = margins.load([os.path.join(here, "..", "margins", "_data", f) for f in files])
sieve = lambda rank, sigma: min(v["bits"] for a, v in tt.spec.price(dict(kind="MLWE", n=256, log2_k=180, l=rank, q={"log2": 132}, secret={"type": "cbd", "eta": 1}, error={"type": "gaussian", "sigma": sigma}, problem="decision"))["quantum"].items() if a != "arora-ge")
SHIFT = {f: sieve(32, 3.2) - sieve(32, s) for f, s in (("a", 2.0), ("b", 1.7))}
print(f"Part 3, the load; shifts of the price {SHIFT['a']:.1f} and {SHIFT['b']:.1f} bits; 3 M samples take 2^{tt.BITS['a'][0]:.1f} M and 2^{tt.BITS['b'][0]:.1f} M bits")


def entry(form):
    """The entry of glaze_lasting_quantum_keys.py with tables of 2^lM entries, where off lengthens them beyond the premises."""
    e = copy.deepcopy(gk.entry())
    miss = "1.5*2**(2*cg - lM)" if form == "a" else "4.5*2**(3*cg - 2*lM)"
    least = "2*cg + log2(3)" if form == "a" else "(3*cg + log2(9))/2"
    let = {"cg": "Qe + 6", "sg": "max(20, log2(2**Qh + 2**cg))", "lM": f"max(sg + log2(3), {least}) + off", "xt": "1 + (sg - 3*lM)/2 + log2(6.2*2**((D + Qh)/2) + 3.5*2**cg)",
           "ft": f"-log2(1 - {miss}) + {'2**(Qe - 54)/ln(2)' if form == 'a' else '0'}"}
    let.update(e["let"])
    let["Fe"] += " + ft"
    let["load"] = f"log2(2**dbk + 2**(lM + max({tt.BITS[form][0]}, cv) - 21 - Qh))"
    e["let"], e["counts"]["off"], e["counts"]["cv"] = let, 0, 0
    hop = e["terms"][2]
    hop["runs"], hop["loss"] = "load", dict(hop["loss"], narrow=SHIFT[form])
    del e["terms"][3]
    e["hash"].append(dict(log2="2*xt", short="tables", under=dict(hop["loss"], stores=0, narrow=0), root=True))
    return e


class Tuned(margins.Pricer):
    def bound(self, d, w, over, only=None):
        if "off" not in d.get("counts", {}):
            return super().bound(d, w, over, only)
        f = lambda x: self._bound(d, w, {**over, "off": x}, only)
        lo, hi, g = 0.0, 48.0, 0.618  # the bound has one minimum in log M
        a, b = hi - g * (hi - lo), lo + g * (hi - lo)
        fa, fb = f(a), f(b)
        for _ in range(16):
            if fa[0] < fb[0]:
                hi, b, fb = b, a, fa
                a = hi - g * (hi - lo)
                fa = f(a)
            else:
                lo, a, fa = a, b, fb
                b = lo + g * (hi - lo)
                fb = f(b)
        return min(f(0.0), fa, fb, key=lambda r: r[0])


pricers = {k: Tuned(instances, designs, m) for k, m in margins.models().items() if k in ("q40", "q64")}
fill = lambda items, c: [dict(t, instance=t["instance"].format(**c)) for t in items]
cells = lambda e: {c["row"]: dict(e, setting=c, terms=fill(e["terms"], c), fixed_work=fill(e["fixed_work"], c)) for c in e["cells"]}
ours, theirs = {f: cells(entry(f)) for f in "ab"}, cells(gk.entry())


plain = lambda o: {k: v for k, v in o.items() if k != "cv"}


def readings(job):
    """Margins over all work, where the bound reaches 1, and over the work at which it lies above each mark (None: the online error)."""
    form, row, model, over, marks = job
    p, d, seen = pricers[model], (ours[form] if form else theirs)[row], {}
    at = lambda w: seen[w] if w in seen else seen.setdefault(w, p.bound(d, w, over)[0])
    ratio = lambda w: w - min(0.0, at(w))
    level, where, _, end = p.level(d, over)
    grid = [21 + (end - 21) * j / 40 for j in range(41)] + [where, 21.0 + (p.m.depth or 0)]
    base, online, out = margins.yardstick(p, False), p.online(theirs[row], plain(over)), []  # long tables leave the online error as it is
    for m in marks:
        lo, hi = 21.0, end
        for _ in range(20):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if at(mid) < (online if m is None else m) else (lo, mid)
        best = min([hi] + [w for w in grid if hi <= w <= end], key=ratio)
        for step in (2, 1, 0.5, 0.25, 0.1):
            best = min((w for w in (best - step, best, best + step) if hi <= w <= end), key=ratio)
        out.append(ratio(best) - base)
    return [min([level] + [ratio(w) for w in grid]) - base, end - base, online] + out


price = pricers["q40"].price("mlwe-glaze-lasting-late")


def alone(form, q, d, runs, stores):
    """The new terms alone, at the best M: the hops with their load, and both roots."""
    g = 64 * runs
    start = max(3 * max(q + g, two(20)), 3 * g * g if form == "a" else 3 * g * rt(g))
    f = lambda size: factor(form, runs, size) * two(0.25) * (rt(stores * (q * two(21) + size * two(tt.BITS[form][0])) * two(SHIFT[form] - price)) + 2 * rt(max(q + g, two(20)) / size**3) * (mp.mpf("6.2") * rt(d * q) + mp.mpf("3.5") * g)) ** 2
    return min((f(start * two(j / 4)), lg(start) + j / 4) for j in range(200))


def flat(job):
    r, st, form = job
    low, cross = alone(form, 1, 1, two(r), two(st)), []
    for depth, level in ((30, 191.8), (54, 189.9)):
        over = [x / 2 for x in range(0, 321) if lg(alone(form, two(x / 2), two(min(x / 2, depth)), two(r), two(st))[0]) > x / 2 + 21 - level]
        top = max(over) + 0.5
        cross.append("all" if top > 160 else f"{top:.1f}, {above(lg(alone(form, two(top), two(min(top, depth)), two(r), two(st))[0]))}")
    return f"    2^{r}, 2^{st}, ({form}) | {above(lg(low[0]))} ({low[1]:.0f}) | {'; '.join(cross)}"


name = lambda o: f"{'wide' if o.get('wd') else 'narrow'}, {'tossed' if o.get('toss') else 'plain'}"
lines = []
for wd, toss, row in ((0, 0, 142), (0, 1, 142), (0, 0, 211), (1, 0, 142), (1, 1, 142), (1, 0, 211)):
    for st in (0, 10):
        lines.append((f"2^64 runs, 2^{st} stores, (b)", "b", row, dict(wd=wd, toss=toss, Qe=64, Rs=st, ns=st), (None, -60, -50, -68, -70) if (toss, row) == (0, 142) else (None, -60)))
for wd in (0, 1):
    for c in "b36 b46 b55 a36 a46".split():
        for st in (0, 10):
            lines.append((f"2^{c[1:]} runs, 2^{st} stores, ({c[0]})", c[0], 142, dict(wd=wd, Qe=int(c[1:]), Rs=st, ns=st), (None, -60)))
    for g in (1, 4, 10, 14):
        lines.append((f"2^64 runs, one store, (b), R = 2^{g}", "b", 142, dict(wd=wd, Qe=64, G=g), (None, -60, g - 60)))
    lines.append(("2^64 runs, one store, (b), the guess at 17 of 25", "b", 142, dict(wd=wd, Qe=64, fall=1), (None, -60, -39)))
for cv in (27.6, 30.6):
    lines.append((f"2^64 runs, one store, (b), a load of 2^{cv} M gates", "b", 142, dict(wd=1, Qe=64, cv=cv), (None, -60)))
lines.append(("2^64 runs, one store, (b), databases as circuits, bare", "b", 142, dict(wd=1, Qe=64, db=2), (None, -60)))
jobs = [(f, row, m, o if f else plain(o), marks if f else (-60,)) for _, form, row, o, marks in lines for f in (form, "") for m in ("q40", "q64")]
with get_context("fork").Pool(min(12, os.cpu_count())) as pool:
    flats = pool.map_async(flat, [(r, st, f) for r in (36, 46, 55, 64) for st in (0, 10) for f in "ab" if f == "b" or r <= 55], 1)
    done = pool.map(readings, jobs, 1)
    flats = flats.get()
print(f"  stored price {price:.1f}; runs, stores, form | plateau with free starts (log2 M) | log2 Q under which the new terms lie over the stock line, and their value there, at depths 2^40, 2^64")
print("\n".join(flats))
check("control: form (a) at 2^64 runs has no bound under 1", alone("a", 1, 1, two(64), 1)[0] > 1)
print("  margins at depths 2^40, 2^64, to the nearest tenth: constants, proof, row, counts | over all work | where the bound reaches 1 | online error | above it | above each further mark | tossed name: over all work; above 2^-60")
pair = lambda x, y, j: "%+.1f, %+.1f" % (x[j], y[j])
for i, (text, form, row, o, marks) in enumerate(lines):
    x, y, u, v = done[4 * i:4 * i + 4]
    more = "; ".join(f"2^{m}: {pair(x, y, 4 + j)}" for j, m in enumerate(marks[1:]))
    print(f"    {name(o)}, {row}, {text} | {pair(x, y, 0)} | {pair(x, y, 1)} | {above(x[2])} | {pair(x, y, 3)} | {more} | {pair(u, v, 0)}; {pair(u, v, 3)}")
low = pricers["q40"].bound(ours["b"][142], 21, dict(wd=0))[0]
print(f"    the bound at one call, narrow, plain, 142, one store, (b): 2^{above(low)}")
check("control: with no table row 142 has -26.8, -32.3 (narrow) and +12.9, +4.6 (wide)", (pair(*done[2:4], 0), pair(*done[26:28], 0)) == ("-26.8, -32.3", "+12.9, +4.6"))
print("FAIL" if bad else "all checks ok")
sys.exit(1 if bad else 0)
