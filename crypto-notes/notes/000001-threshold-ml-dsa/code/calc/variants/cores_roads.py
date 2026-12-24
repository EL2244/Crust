"""Roads that did not pay on cores (proofs/cores.md, end of section 6), in the units of _cores.py.

Run:  python3 cores_roads.py

Loads are those used there: one party's share when all preparers share it evenly, at b = 18 (20 for nonces), r = 11 and r2 = 9, with a core
in the ring form and a batch of 128 attempts and 24 new cores. A signature is priced by nunatak_cores_costs.py, with a binary top, three stages and
batches of 32. The sizes of the covering families come from coverings_sets.out, whose script tests them. A family of sets of u leaves 13 - u wires
on a polynomial among 25, all u members of a set count as corrupt for dealers, dithers and tag keys, and u + 1 parties sign. For u = 9 and 11 a
matrix for u + 1 loses one dealer. Work is a rough count in the units of _cores.py: streams at 4.7 GB/s, which is most of the work on seeds, and
15 ns a row and 62 ns a leaf for check and link, which is most of it on group keys and is counted low there. So the ratios of work lie high. The last
column counts streams at the rate of the engine's crate, from cores_engine.out.
"""
import re
import sys
from itertools import combinations
from pathlib import Path

import _cores as CO
from _cores import Q, Engine, cut, shows

HERE, bad = Path(__file__).resolve().parent, []
NU = {"__file__": str(HERE / "nunatak_cores_costs.py")}
exec(re.sub(r"^(sys\.path|_coresvp).*$", "", (HERE / "nunatak_cores_costs.py").read_text().split("def plain")[0], flags=re.M), NU)
EN = {"Q": Q, "combinations": combinations}
exec("def det" + (HERE / "cores_engine.py").read_text().split("def det")[1].split("print(")[0], EN)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def shorter(m):
    """The matrices with one dealer less."""
    for i in range(len(m["cols"])):
        cols = [[p, c - (i == j)] for j, (p, c) in enumerate(m["cols"]) if c - (i == j)]
        yield dict(f=m["f"] - 1, k=m["k"], dealers=m["dealers"] - 1, weight=max(sum(abs(p[r]) * c for p, c in cols) for r in range(m["k"])), cols=cols)


def load(e):
    """A core (kB sent, kB received, seconds), an attempt with a ring and a binary top, a nonce, a batch, and the batch with its cores and attempts (kB, seconds)."""
    one, (pre, low, mk) = lambda l, n=1536: e.total([(l, 1, n)]), e.digits(9)[-1]
    m = min(e.matrices(), key=lambda m: one(e.core(18, m, "ring", pre))[0] * (1 + cut(m["weight"], 18) * 1536 / Q))
    c, a = e.core(18, m, "ring", pre), e.attempt(11, 9, "ring", low, mk)
    fx = e.batch(1536 * (24 * c["rows"] + 128 * low), 1536 * 24 * c["leaves"], 1536 * (72 + 128))
    whole = e.total([(c, 24, 1536), (a, 128, 1536)], 0, fx)
    return (*one(c), one(a)[0], one(e.attempt(11, 9, "binary", low, mk))[0], one(e.nonce(20, m), 1280)[0], fx["sent"] / 1e3, whole[0], whole[2], m)


def covering(u, T, whole=True):
    e = Engine(25, 8, T, k=13 - u, u=u)
    own = [m for m in CO.MATRICES if m["f"] == u] or [x for m in CO.MATRICES if m["f"] == u + 1 for x in shorter(m)]
    e.f = u if whole else e.f
    e.matrices = lambda: [dict(k=1, dealers=u + 1, weight=u + 1)] + [m for m in own if m["dealers"] <= 25]
    return e


def faster(make):
    """The work of a core over that on keys of five, with streams at the crate's rate."""
    keep, CO.AES = CO.AES, CRATE * 8e9
    ratio, CO.AES = load(make())[2] / load(Engine(25, 8, 25, 5, 5))[2], keep
    return ratio


CRATE = float(re.search(r"from 13 to 17 ([\d.]+)", (HERE / "cores_engine.out").read_text())[1])
CO.BLOCKS.update({int(u): int(n) for u, n in re.findall(r"d = (\d+): each set of 8 lies in one of (\d+) sets", (HERE / "coverings_sets.out").read_text())})
stored = {a.strip(): [float(x) for x in b] for a, *b in re.findall(
    r"^(.{29}) keys.*core (\d+) sent, (\d+) received.*attempt ([\d.]+) ring, ([\d.]+) binary \| nonce (\d+) \| batch (\d+)", (HERE / "cores_engine.out").read_text(), re.M)}
same = lambda x, row: all(abs(a - b) <= (0.051 if i in (2, 3) else 0.51) for i, (a, b) in enumerate(zip(x[:2] + x[3:7], stored[row])))
signs = lambda e: NU["best"](e, "binary", 3, among=17)
turns = re.search(r"packed, keys of 5, nine in turns among 17 \|.*?\| (\d+)/(\d+)", (HERE / "nunatak_cores_costs.out").read_text())
five, sign5 = load(Engine(25, 8, 25, 5, 5)), signs(Engine(25, 8, 9, 5, 5))
show = lambda x, y: ("core %.1f sent, %.0f received, %.2g s | attempt %.1f ring, %.1f binary | nonce %.1f | batch %.0f, in all %.0f, %.2g s" % x[:9] + " | signature %.0f/%.0f, %.2g s" % y[:3]
                     + " | %.2f, %.2f, %.2f; %.0f, %.0f, %.0f" % (x[0] / five[0], x[7] / five[7], y[0] / sign5[0], x[2] / five[2], x[8] / five[8], y[2] / sign5[2]))
print("1. Covering sets beside 8 corrupt among 25: size of a set, sets, seeds at a party in the mean, wires, dealers and outputs | loads in kB | a signature by signers in turns among 17 |")
print(f"   over keys of five, for a core, a whole batch and a signature: bytes sent; work | work of a core with streams at {CRATE} GB/s")
check("the rows of cores_engine.out return for keys of five, for all seeds and for sets of 10 with nine dithers",
      same(five, "packed, keys of 5") and same(load(Engine(25, 8, 25, k=5)), "packed") and same(load(covering(10, 25, False)), "packed by 3, blocks of 10"))
check("the row of nunatak_cores_costs.out returns for keys of five", all(abs(x - int(y)) <= 0.51 for x, y in zip(sign5, turns.groups())))
check("control: keys of three miss both rows", not same(load(Engine(25, 8, 25, 3, 5)), "packed, keys of 5") and signs(Engine(25, 8, 9, 3, 5))[0] > int(turns[1]) + 10)
work = re.search(r"packed, keys of 5 .*? received, ([\d.]+) s", (HERE / "cores_engine.out").read_text())[1]
check(f"a core on keys of five takes the {work} s of that row", f"{five[2]:.2g}" == work)
check("the matrices in use keep their rank off any u dealers, and those for u = 9 and 11 have the distances 10 and 12",
      [EN["distance"](m["cols"], m["k"]) for u in sorted(CO.BLOCKS) for m in [load(covering(u, 25))[9]]] == [u + 1 for u in sorted(CO.BLOCKS)])
check("control: with nine dithers in place of u + 1 an attempt on sets of 12 is counted shorter", load(covering(12, 25, False))[4] < load(covering(12, 25))[4] - 0.5)
print("   keys of five, five wires |", show(five, sign5))
print("   all seeds, five wires |", show(load(Engine(25, 8, 25, k=5)), signs(Engine(25, 8, 9, k=5))), "| %.0f" % faster(lambda: Engine(25, 8, 25, k=5)))
for u in sorted(CO.BLOCKS):
    e = covering(u, 25)
    x = load(e)
    print(f"   {u}, {CO.BLOCKS[u]:,}, {e.keys:,.0f}, {e.k}, {x[9]['dealers']} and {x[9]['k']} |", show(x, signs(covering(u, u + 1))), "| %.0f" % faster(lambda: covering(u, 25)))

print("2. One place of a core with a binary top, on all seeds among 2f + 1, in bits from each party: f | Shows, inputs, both | on leaders | a further digit | the bits a_p")
for f in (4, 8, 12):
    e = Engine(2 * f + 1, f, 2 * f + 1)
    bits = lambda m, b=18: e.total([(e.core(b, m), 1, 8000)])[0]
    m = min(e.matrices(), key=bits)
    print(f"   {f} | {shows(m, 22):.0f}, {bits(m) - shows(m, 22):.1f}, {bits(m):.0f} | {bits(e.matrices()[0]):.0f} | {bits(m, 19) - bits(m):.1f} | {3 * m['dealers'] / m['k'] / e.M:.2f}")
lifted = lambda n: sum(range(2, n + 1))      # bit i is lifted modulo 2^(n - i) by a Show of n - i bits, and the top bit needs no lift
ring = e.core(18, m, "ring")["show"] - e.core(18, m)["show"] - 3 * (f + 1) / (2 * f + 1)      # less the three Shows of degree one
check(f"this count gives the {ring:.0f} bits that the ring form takes for its lifts modulo 16, 8 and 4", abs(lifted(4) - ring) < 1e-9)
print(f"   bits from squares modulo 2^k: {lifted(23)} for the 23 bits of a value and {lifted(22)} for 22 digits, at each f, with no step to a residue modulo q")
print(f"   a joint bit modulo q opens one square: {Q.bit_length()} bits from each of 2f + 1 parties")
wide = lambda weight, b: cut(weight, b) + 15 * weight      # a summand 16 eta_p lies up to 16 points under its cell, where X_p lies up to one
print("   points that the cut loses at weight 14: %d at b = 18; with an encoding of xi_p / 16, %d at b = 18 and %d at b = 19" % (cut(14, 18), wide(14, 18), wide(14, 19)))
sys.exit(1 if bad else 0)
