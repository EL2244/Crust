"""The list of keys and rows of Graupel with no key cycle, and the calls of a block on it.

Run: python3 acyclic_order.py   (about a minute)
Controls: with one key the builder gives the two lists that Lean prints, the base's worst case of the last stage and Lean's three tails.
Each planted fault must be found. No test here runs a ciphertext.
"""
import math
import pathlib
import re
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np

import _acyclic_base as base
import _acyclic_check as check
import _acyclic_clear as clear
from _acyclic_program import BOUNDS, ORDER, P, P4, Program

here = pathlib.Path(__file__).parent
body = lambda path: [l for l in path.read_text().splitlines() if not l.startswith("#")]


def ok(what, test):
    print("ok  " if test else "FAIL", what)
    assert test


vectors = here / "../../graupel/fhe/vectors"
ok("control: one key gives the 1,619 calls of circuit.txt", base.lines() == body(vectors / "circuit.txt"))
ok("control: one key gives the lists split and heads of last-stage.txt", base.last_lines() == body(vectors / "last-stage.txt")[:len(base.last_lines())])
p = Program()
text = p.text()
ok("the stored list is that of the builder, with the digest of all calls", body(here / "_acyclic_keys.txt") == p.keys() + ["digest " + p.digest()])
ok("primes and units are those of the base", (p.q, p.F, p.H) == (base.BASE, 117630092161, 259))
ok("order, names, shapes, types and levels", not check.faults(text))
switch = p.B.switch.values()
print("secret keys in the large ring %d, squared %d, products of two keys %d" % (len(ORDER) - 1, len({a for a, b, _ in switch if b == "sq"}), sum(b[:5] == "times" for _, b, _ in switch)))
print("switches %d, their rows %d, calls %d" % (len(switch), sum(len(d) for _, _, d in p.shape.values()), len(p.B.calls)))
print("bits of modulus and samples:", ", ".join("%s %.1f %d" % (k, *v) for k, v in check.instances(text).items()))


B = base.Build(base.BASE)
B.marks["out"], p.B.marks["out"] = base.block(B)[0], p.out
one = clear.read("\n".join(base.lines()))
front = [l for l in body(vectors / "circuit.txt") if l.split()[0] in ("eps", "giant", "along")]
ok("exponents, rows read, the eight bounds on seeds, the ten joins at a lift, the order of outputs; one input and scalars for each look-up and lift",
   not check.joins(text, p.B.marks, front) and not check.joins("\n".join(base.lines()), B.marks, front))
ok("the 17 outputs and the one-hot vector have the units of the base",
   [x.factor for x in p.out] == [x.factor for x in B.marks["out"]] and len(p.out) == 17 and p.B.marks["hot"][0].factor % P == B.marks["hot"][0].factor % P)
apart = np.stack([np.arange(30720) % P, np.arange(30720) // P])
scaled = lambda v, k, e: clear.mul(v, np.array([[k % P4], [0]]), e)
cut = lambda what, *at: [(what, i) for i in at]


def same(text, ins, outs, draw, trials=1, junk=False):
    """Both programs from the cut ins to the cut outs, on the same free values times the unit of each wire."""
    for t in range(trials):
        rng, got = np.random.default_rng([int(p.digest()[:32], 16), t]), []
        free = [draw(rng, B.marks[w][i].e) for w, i in ins]
        for (head, calls, _), m in ((clear.read(text), p.B.marks), (one, B.marks)):
            given = {m[w][i].wire: scaled(x, m[w][i].factor, m[w][i].e) for (w, i), x in zip(ins, free)}
            v = clear.piece(head, calls, [m[w][i].wire for w, i in outs], given, rng if junk else None)
            got.append([scaled(x, pow(m[w][i].factor, -1, P4), m[w][i].e) for x, (w, i) in zip(v, outs)])
        if not all((x == y).all() for x, y in zip(*got)):
            return False
    return True


distinct = lambda rng, e: apart[:, rng.permutation(30720)] + P * rng.integers(0, P**(e - 1), (2, 30720))
uniform = lambda rng, e: rng.integers(0, P**e, (2, 30720))
runs = lambda rng, e: (np.stack([rng.permutation(30720) % 31 - 15, np.zeros(30720, int)]) + P * rng.integers(0, P**3, (2, 30720))) % P4


def test(what, ins, outs, draw, trials=0, junk=False):
    """With no trials named, the piece reads each point alone and its degree lies under the count of points of distinct residue, so the test is exact."""
    d = [clear.degree(h, c, [m[w][i].wire for w, i in outs], [m[w][i].wire for w, i in ins], junk) for (h, c, _), m in ((clear.read(text), p.B.marks), (one, B.marks))]
    D, alone = max(x for x, _ in d), all(y for _, y in d)
    n = 30720 // 31 if junk else trials
    ok("%s: degree %d, %s" % (what, D, "%d trials, error under 2^%d" % (n, math.ceil(n * math.log2(D / P**2))) if n else "30,720 points of distinct residue, exact"),
       (trials or alone and D < 30720) and same(text, ins, outs, draw, trials or 1, junk))


below = cut("table", *range(6)) + cut("lifted", *range(4)) + cut("hot", 0) + cut("sbar", *range(5)), cut("out", *range(17))
ok("residues: both programs sum the same 16 images of eight inner products (exact)", check.whole_seeds(text) and check.whole_seeds("\n".join(base.lines()), B.marks["residue"]))
test("look-ups and quarters", cut("residue", *range(8)), cut("looked", *range(8)), distinct)
test("lifts of maps and signs", cut("wide", *range(10)), cut("table", *range(6)) + cut("lifted", *range(4)), distinct)
test("lifts of maps at each of the 31 numbers of runs, with free upper digits and free multiples in short scalars", cut("wide", *range(6)), cut("table", *range(6)), runs, junk=True)
ok("control: on free inputs these multiples show", not same(text, cut("wide", 0), cut("table", 0), distinct, junk=True))
test("signs", cut("looked", 6, 7), cut("sign", *range(4)), uniform, 3)
test("one-hot vectors", cut("sign", 3), cut("hot", 0), uniform, 3)
test("mixing, heads, coefficients and products with the key rows", *below, uniform, 3)
print("the factor from norms to 16 images is %.3f" % ((61440 + 256) / 2)**0.5)
ok("strands and packed heads equal those of the base as sums of images", check.same_last(text))
a, b = check.further(), check.further(text, BOUNDS[0])
ok("control: further terms of the base 2^%.2f and 2^%.2f" % a, -118.57 < a[0] <= -118.55 and -123.92 < a[1] <= -123.9)
ok("further terms of the chain 2^%.2f and 2^%.2f" % b, b[0] <= -118.55 and b[1] <= -123.9)

swap = lambda x, y: text.replace(x, y, 1)
first = text[text.index(" k=s1:"):].split(",")[0]
plants = {"a lock row under a large key": swap("row lock 3 under=ok", "row lock 3 under=K2"), "a 49th seed row": swap("row sbar 0 ", "row seed 48 under=A0 lvl=29\nrow sbar 0 "),
          "a back edge": swap("from=K2 by=sq to=K3", "from=K3 by=sq to=K2"), "a square under its own key": swap("from=K2 by=sq to=K3", "from=K3 by=sq to=K3"),
          "two keys in another order": swap("secret L2 large\nsecret L3 large", "secret L3 large\nsecret L2 large"),
          "a shared name": swap("row seed 7 ", "row seed 6 "), "a shared name of switches": swap("switch K2.sq.K3 ", "switch K2.id.K3 ").replace("K2.id.K3,K2.sq.K3", "K2.id.K3"),
          "a switch from another key": swap("from=L5 by=map:5,0,0,0 to=L6", "from=L4 by=map:5,0,0,0 to=L6"),
          "a switch to another key": swap("from=L5 by=map:5,0,0,0 to=L6", "from=L5 by=map:5,0,0,0 to=L7"), "a missing switch": swap("keys=K7.id.K8,K7.sq.K8", "keys=K7.sq.K8"),
          "a row under another key": swap("row gamma 0 under=U", "row gamma 0 under=W"), "a special prime inside the level": swap("lvl=16 sp=32,", "lvl=16 sp=15,"),
          "a switch below its use": swap("to=L5 lvl=15", "to=L5 lvl=14"), "another shape under ok": swap("to=ok lvl=6 sp=29,30", "to=ok lvl=6 sp=29,31"),
          "a seed row under ok": swap("row seed 7 under=A0", "row seed 7 under=ok"), "a 25th row under ok at level 6": swap("row gamma 0 under=U", "row gamma 0 under=ok"),
          "the exponent 14": swap(" e=1", " e=14")}
for what, t in plants.items():
    ok("planted %s: %s" % (what, (check.faults(t) or ["not found"])[0]), t != text and check.faults(t))
w = lambda k, i: p.B.marks[k][i].wire
moved = lambda count: re.sub(r" in=%d " % w("residue", 3), " in=%d " % w("residue", 0), text, count=count)
for what, t in {"look-up 3 on residue 0": moved(0), "one reader of residue 3 on residue 0": moved(1)}.items():
    ok("planted %s, found in the calls and on values" % what, check.joins(t, p.B.marks, front) and not same(t, cut("residue", 0, 3), cut("looked", 3), distinct))
plants = {"the lift of map 3 on look-up 0": swap("widen in=%d " % w("looked", 3), "widen in=%d " % w("looked", 0)),
          "the lift of sign 1 on sign 0": swap("widen in=%d " % w("sign", 1), "widen in=%d " % w("sign", 0)),
          "seed wire 6 on row 7": swap("6 seed b=6 ", "6 seed b=7 "), "conjugate wire 0 on row 1": swap("sbar i=0 ", "sbar i=1 "),
          "outputs 0 and 1 swapped": swap("outputs %d %d " % (w("out", 0), w("out", 1)), "outputs %d %d " % (w("out", 1), w("out", 0))),
          "an exponent": swap("eps 1 5 25 ", "eps 1 25 5 "), "the factors of output 1 in the bound of output 0": swap(" i=0 trace=1", " i=1 trace=1"),
          "eight images in a bound on seeds": swap(" i=0 trace=1", " i=0")}
for what, t in plants.items():
    ok("planted %s: %s" % (what, (check.joins(t, p.B.marks, front) or ["not found"])[0]), t != text and check.joins(t, p.B.marks, front))
ok("planted constant in an inner product", not check.whole_seeds(swap("a0.0.47 k0=0", "a0.0.47 k0=5")))
at = text.index(" k0=0", text.index("\noutputs "))
ok("planted constant in the last stage", not check.same_last(text[:at] + " k0=5" + text[at + 5:]))
for what, t in {"a drop before the bound on seeds": swap(" in=%d " % w("residue", 0), " in=%d " % (w("residue", 0) - 2)),
                "a strand left out": re.sub(r"(strands u0) \d+", r"\1", text),
                "a key with no carry": swap("from=S5 by=id to=ok", "from=S5 by=map:5,0,0,0 to=ok")}.items():
    ok("planted %s: %s" % (what, (check.faults(t) or ["not found"])[0]), t != text and check.faults(t))
ok("planted map in the block", not same(swap("from=M3 by=map:417,0,0,0", "from=M3 by=map:385,0,0,0"), *below, uniform))
ok("planted scalar in a look-up", not same(swap(first, first[:-1] + str((int(first[-1]) + 1) % 10)), cut("residue", 0), cut("looked", 0), distinct))
ok("planted map before the bound on the seed rows", not check.whole_seeds(swap("from=A0 by=map:321,0,0,0", "from=A0 by=map:257,0,0,0")))
ok("planted map in the last stage", not check.same_last(swap("from=S4 by=map:321,0,0,0", "from=S4 by=map:257,0,0,0")))
ok("planted sign in the last stage", not check.same_last(swap("k=x511,-x511,-x511,x511", "k=x511,-x511,x511,-x511")))
ok("planted: six special primes at the first sum of the last stage pass the bound on 1 - b",
   check.further(Program(want=lambda u: 12 if u.at == 6 else 0).text(), BOUNDS[0])[1] > -123.9)

mp.mp.dps = 60
growth = lambda x: x / 32 + mp.mpf(22) / 10000 * x * x
radial = lambda count, weight, u, r: count * mp.exp(weight * growth(mp.mpf(u)**2)) / mp.besseli(0, mp.mpf(u) * r)
heavy = lambda etot, t: mp.exp(-t * (mp.floor(mp.mpf(etot) / 49280) + 1)) * (mp.mpf(15) / 16 + mp.exp(t) / 16)**61440


def line(ex, count, cut, d, u, mix):
    lam, f = Fr(31, 1000), lambda m: Fr(int(mp.factorial(m)))
    mixed = lambda m: sum(Fr(s) * (Fr(r)**2 / 4)**m for r, s in mix) / f(m)**2
    top = mixed(d)
    assert all(lam**m / f(m) <= mixed(m) for m in range(d)) and mp.exp(mp.mpf("0.031") * cut) / mp.mpf(cut)**d <= mp.mpf(top.numerator) / top.denominator
    mean = sum(mp.mpf(s) * mp.exp(mp.mpf("120.5") * growth(mp.mpf(r)**2)) for r, s in mix)
    return count * mp.exp(-mp.mpf("0.031") * ex / 256) * mean**256 + radial(256 * count, mp.mpf("120.5"), u, mp.sqrt(cut))


lg = lambda x: float(mp.log(x, 2))
lean = [radial(61440, 30720, "0.33", mp.mpf("643.8")), line(2255000, 240, 2960, 92, "3.08", [("0.25", "0.7911"), ("0.59", "0.2069"), ("1", "2628e-6"), ("1.7", "1386e-11"), ("2.89", "2073e-28")]),
        heavy(230680000, mp.log(mp.mpf(99) / 80))]
ok("control: the three tails of Lean, 2^%.2f, 2^%.2f and 2^%.2f" % tuple(map(lg, lean)), max(lean) <= mp.mpf(2)**-133)
mix = list(zip("0.15 0.35 0.55 0.8 1.1 1.45 1.85 2.35 3.25".split(), "0.3988 0.4124 0.1682 0.02075 0.0003288 3.99e-7 1.361e-11 2.504e-18 1.571e-34".split()))
tails = lambda smax, ex, etot: [radial(30720, 30720, "0.332", mp.mpf(smax)), line(ex, 120, 3150, 98, "3.13", mix), heavy(etot, mp.mpf("0.217"))]
for name, bounds in (("the base's bounds", ("643.8", 2255000, 230680000)), ("the list's bounds", BOUNDS)):
    t = tails(*bounds)
    whole = (len(ORDER) - 1) * sum(t) + mp.mpf(2)**-133 + 400 * mp.mpf(2)**-1000
    print("%s: tails of one key 2^%.2f, 2^%.2f, 2^%.2f; all keys with ok and the rows 2^%.2f" % (name, *map(lg, t), lg(whole)))
ok("bad keys under 2^-130.91", whole <= mp.mpf(2)**mp.mpf("-130.91"))
near = 1 - mp.mpf(2)**-20
second = lambda r: 15360 * mp.exp(1920 * mp.mpf("0.235")**2) / mp.besseli(0, mp.mpf("0.235") * r)
long = lambda n, y: mp.exp(n * (mp.log(y / n) + 1) / 2 - y / 2)
ok("control: the tail of ok in Lean, 2^%.2f" % lg(second(mp.mpf("902.5"))), second(mp.mpf("902.5")) <= mp.mpf(2)**-133)
parts = [(len(ORDER) - 1) * sum(tails(*(near * b for b in BOUNDS))), second(near * mp.mpf("902.5")), 5 * sum(mp.binomial(960, k) for k in range(729, 961)) / mp.mpf(2)**960,
         400 * max(long(61440, (near * 42200 / mp.mpf("4.53"))**2), long(61440, (near * 9380 * mp.mpf("284.2") / mp.mpf("284.3"))**2))]
ok("at 1 - 2^-20 times the bounds: large keys 2^%.2f, ok 2^%.2f, lock secrets 2^%.1f, errors under 2^-1000; in all 2^%.2f, under 2^-130" % (*map(lg, parts[:3]), lg(sum(parts))),
   parts[3] < mp.mpf(2)**-1000 and sum(parts) < mp.mpf(2)**-130)
single = sum(tails(near * mp.mpf("643.8"), near * 2255000, near * 230680000)) + sum(parts[1:])
ok("the base at 1 - 2^-20 times its bounds: 2^%.2f, under 2^-130.9" % lg(single), single < mp.mpf(2)**mp.mpf("-130.9"))
