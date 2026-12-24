#!/usr/bin/env python3
"""Writes ProgramLayerCertificates.lean of lean/short-proofs/recursive-backend-block-proof to standard output.

For the program layer of each named shape (its only level, or its second), it fills the tables that the checker
Row of flat-wallet-proof/PinRowChecker.lean reads. The tables are hints: Lean's kernel checks them.
Usage: lean_rows.py SHAPE..
"""
import os
import re
import sys
from fractions import Fraction as Fr

SHAPES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "shapes")
G, CHUNK = 5, 4  # classes in a block, blocks in a theorem


def fl(x, up):
    """x as (mantissa, exponent), rounded up or down, with a mantissa below 2^62"""
    num, den = x.numerator, x.denominator
    e = max(0, num.bit_length() - den.bit_length() - 61)
    den <<= e
    return (-(-num // den) if up else num // den, e)


def table(a, step, up):
    t = [(1, 0)]
    for i in range(a):
        t.append(fl((t[-1][0] << t[-1][1]) * step(i), up))
    return t


def pack(t):
    return hex(sum((m | e << 64) << 96 * i for i, (m, e) in enumerate(t)))


def up(x, y, p, q):
    return (x << max(p - q, 0)) // (y << min(max(q - p, 0), 400)) + 1


class Row:
    def __init__(s, p):
        s.L, s.eta, s.kap, s.a, s.t0, s.t, s.D, s.s0 = p["L"], 2, p["k"] - 1, p["a"], p["t0"], p["t"], p["D"], p["sig0"]
        s.n = p["n"]
        s.ltau = s.lmu = 117
        s.lal, s.l0, s.l1 = 116, 116, 115
        s.lp, s.off, s.nb = s.L * s.t - 1, 2**20 + 3, -(-s.t0 // G)
        s.FU = table(s.a, lambda i: Fr(i + 1), True)
        s.FL = table(s.a, lambda i: Fr(i + 1), False)
        s.CN = table(s.a, lambda i: Fr(s.n - i, i + 1), True)
        s.NU = table(s.a, lambda i: Fr(s.n, i + 1), True)
        s.S = 0
        top = max(s.term(g, u) for g in range(s.t0) for u in range(s.t0 - g))
        s.S = max(0, top.bit_length() - 40)
        s.RH = [fl(Fr(sum(s.term(g, u) for g in range(G * b, G * b + G) for u in range(s.t0 - g))), True) for b in range(s.nb)]

    def rt(s, y1, x, y, z, mx, p, q):
        return up(s.CN[y1][0] * s.FU[y][0] * s.FU[z][0] * mx, s.FL[x][0], s.CN[y1][1] + s.FU[y][1] + s.FU[z][1] + p, s.FL[x][1] + q)

    def term(s, g, u):
        m = min(2 * g + 1, s.a - s.kap - u)
        y, x, p = s.kap + m, s.a - u, s.L * (2 * g + 1 - m)
        return min(s.rt(y, x, y, x - y, 1, p, s.ltau + s.S),
                   s.rt(y, x, y, x - y, s.NU[u][0], p + s.NU[u][1], s.L * s.eta * (g + u) + s.S))


def layer(name):
    line = open(os.path.join(SHAPES, name + ".txt")).read().split("\nlayer ")[1]
    p = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)(?= |$)", line)}
    depth, trees = map(int, re.search(r"\bdep=(\d+)x(\d+)", line).groups())
    p["n"] = trees * 5**depth
    p["mask"] = p.get("zk", 0) if "jc" not in p else 0  # over two levels the first level holds the mask
    return p


print("import FastBlockTerms\nimport TerminalLayersClosed")
print("/-! The program layers of shipped shapes meet their bounds. Written by bounds/lean_rows.py of the code folder.\n"
      "These layers have no γ1 round, so e1 repeats the label of the pin round and adds no condition on the thresholds. -/")
print("set_option maxRecDepth 100000")
for name in sys.argv[1:]:
    p = layer(name)
    r = Row(p)
    ns = "SampledLists.ProgramLayer." + name.replace("-", "_")
    print(f"namespace {ns}\nopen TerminalLayers")
    for t in ("FU", "FL", "CN", "NU", "RH"):
        print(f"def {t} : ℕ := {pack(getattr(r, t))}")
    print(f"def r : Row := ⟨{r.L}, 2, {r.n}, {r.kap}, {r.a}, {r.t0}, {r.t}, {r.D}, {r.s0}, 1, {r.lp}, {r.off}, {r.ltau}, {r.lmu}, "
          f"{r.lal}, {r.l0}, {r.l1}, {G}, {r.nb}, {r.S}, FU, FL, CN, NU, RH⟩")
    c = -(-r.nb // CHUNK)
    print(f"def B (i : ℕ) : Bool := allN (fun b => decide ({r.nb} ≤ {CHUNK} * i + b) || r.blkF ({CHUNK} * i + b)) {CHUNK}")
    for i in range(c):
        print(f"theorem b{i} : B {i} = true := by decide +kernel")
    print(f"theorem b : ∀ i < {c}, B i = true := fun i h => by\n  interval_cases i\n  exacts [{', '.join(f'b{i}' for i in range(c))}]")
    print(f"theorem ok : r.OK := r.ok (by decide +kernel) (fun x (h : x < {r.nb}) => by\n"
          f"  have := allN_spec (b (x / {CHUNK}) (by omega)) (x % {CHUNK}) (by omega)\n"
          f"  rw [Nat.div_add_mod, decide_eq_false (by omega), Bool.false_or] at this\n"
          f"  exact r.blk_of this) (by decide +kernel)")
    j = (p["k"] - p["mask"] * (p["q"] + 1)) // (p["k2"] * p["D"])
    print(f"/-- shapes/{name}.txt -/\ndef s : Sh := ⟨{r.n}, {p['k']}, {r.a}, {r.L}, {r.D}, {p['k2']}, {j}, {r.t}, {p['q']}, {p['mask']}, {r.s0}, {r.s0}, "
          f"{p['thrpin']}, {p['thrgam']}, {p['thrq']}, 1 / 2 ^ {r.l0}, 1 / 2 ^ {r.l0} + 1 / 2 ^ 200, 1 / 2 ^ {r.l1}⟩")
    print(f"theorem closed : s.Closed false := Sh.closed (l0 := {r.l0}) (l1 := {r.l1}) (by decide +kernel)\n"
          f"  ⟨certT_of r ok (by decide +kernel), le_rfl, le_rfl⟩")
    print(f"end {ns}\n#print axioms {ns}.closed")
