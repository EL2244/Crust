#!/usr/bin/env python3
"""Writes lean/Sylvanite/Spec/Lemmas/Math/Projection/Certs.lean (certificates for Projection/Check.lean) and
Suites.lean (every projection of params/suites.json).

To try another (c, t, mu), add it to CERTS;
'jl_cells.py scan C' prints the smallest mu and the resulting x for a range of t.
Floats only choose the cell boundaries; Lean's kernel checks the result.
"""
import re, sys
from fractions import Fraction as Fr
from math import comb, exp, floor, log, sqrt
from put import J, put

CERTS = [("3", "2.38", "0.54637"), ("3", "2.46", "0.5428"), ("3", "2.72", "0.533"),
         ("3", "2.98", "0.52545"), ("3", "3.14", "0.5217"), ("3", "3.4", "0.51675"), ("3", "3.9", "0.51019"),
         ("3", "4.7", "0.50461")]
ROWS = sorted({(k, s["lam"]) for s in J["suites"] for k in (s["j1"], s["j2"], s["pk"]["jg"])}, reverse=True)
MARGIN = 1e-9
DEN = 10**5  # M in Check.lean

def thup(a, d, t, c):
    e = exp(-t*c*c)
    return exp(-t*a*a) + (exp(-t*d*d) + e)/(1 - e)
def thcell(ua, ub, k, t, c):
    return thup(ua*k, c - ub*k, t, c) if ub*k <= c else thup(0, c, t, c)
def acell(n, ua, ub, t, c):
    return sum(comb(2*n, i)*thcell(ua, ub, abs(i - n), t, c) for i in range(2*n + 1))/4**n
def cell(ua, ub, t, c):
    p = max(1, 1/ub**2); n = floor(p); f = p - n
    return (1 - f)*acell(n, ua, ub, t, c) + f*acell(n + 1, ua, ub, t, c)
def phi(g, t, c):
    s = 1 + g*t; e = exp(-t*c*c/s)
    return (1 + 2*e/(1 - e))/sqrt(s)
def tail(u, t, c, b): return phi(1, t, c) + phi(-b, t, c)*exp(-b*9.8696/(4*u*u))
def head(u, t, c): return (thup(0, c, t, c) + thup(u, c/2, t, c))/2

def points(t, c, mu):
    """(beta, cell boundaries in units of 1/DEN), or None if mu is too small."""
    m = mu - MARGIN
    best = max(((u, b) for b in range(20, int(100/t)) for u in range(15, 50)
                if tail(u/100, t, c, b/100) < m - 1e-7), default=None)
    if best is None: return None
    u = best[0]*DEN//100; pts = [u]
    while head(u/DEN, t, c) >= m:
        lo, hi = 0, DEN//2
        while lo < hi:
            s = (lo + hi + 1)//2
            if cell(u/DEN, (u + s)/DEN, t, c) < m: lo = s
            else: hi = s - 1
        if lo == 0 or u > 2*DEN: return None
        u += lo; pts.append(u)
    return Fr(best[1], 100), pts

def best_x(k, lam, t, mu): return floor(100*(k*log(1/mu) - lam*log(2))/t - 1e-6)
def q(x): x = Fr(x); return str(x.numerator) if x.denominator == 1 else f"{x.numerator} / {x.denominator}"
def tag(s): return s.replace(".", "")
def lo_sqrt(x): return Fr(floor(sqrt(x)*10**9) - 1, 10**9)

def cert(name, c, t, mu, beta, pts):
    rows = [", ".join(map(str, pts[i:i + 12])) for i in range(1, len(pts), 12)]
    body = ",\n    ".join(rows)
    n = lambda x: int(Fr(x)*DEN)
    return (f"def {name} : Cert where\n  t := {n(t)}\n  c := {n(c)}\n  μ := {n(mu)}\n  β := {q(beta)}\n"
            f"  r₁ := {q(lo_sqrt(1 + Fr(t)))}\n  r₂ := {q(lo_sqrt(1 - beta*Fr(t)))}\n"
            f"  u₀ := {pts[0]}\n  pts := [{body}]\n")

def main():
    out, used = [], set(re.findall(r"valid_\w+", suites()))
    for c, t, mu in CERTS:
        if not any(u.endswith("_c" + tag(c)) for u in used): continue
        beta, pts = points(float(t), float(c), float(mu))
        name = f"cert_c{tag(c)}_t{tag(t)}"
        print(name, len(pts), "points", file=sys.stderr)
        out.append(cert(name, c, t, mu, beta, pts))
        out.append(f"theorem {name}_ok : {name}.check = true := by decide +kernel\n")
    for c in dict.fromkeys(c for c, _, _ in CERTS):
        for k, lam in ROWS:
            x, t = max((best_x(k, lam, float(t), float(mu)), t) for c2, t, mu in CERTS if c2 == c)
            if f"valid_{k}_{lam}_c{tag(c)}" not in used: continue
            name = f"cert_c{tag(c)}_t{tag(t)}"
            print(f"c={c} k={k} lambda={lam} x={x/100}", file=sys.stderr)
            out.append(f"theorem valid_{k}_{lam}_c{tag(c)} : Valid {k} {lam} ({q(c)}) ({x} / 100) :=\n"
                       f"  {name}.valid {name}_ok (by decide +kernel)\n")
    put("\n".join(out), "Spec/Lemmas/Math/Projection/Certs")

def suites():
    out = []
    for s in J["suites"]:
        lam, qq, pk = s["lam"], s["q"], s["pk"]
        for nm, k, b, t in (("xi", s["j1"], s["b_sq"], s["t1_sq"]), ("w", s["j2"], s["w_sq"], s["t2_sq"]),
                            ("guard", pk["jg"], pk["B2"], pk["tg2"])):
            out.append(f"theorem sound_{s['name']}_{nm} : Sound {k} {lam} {qq} {b}\n    {t} :=\n"
                       f"  ⟨_, _, valid_{k}_{lam}_c3, by norm_num, by norm_num, by norm_num⟩\n")
    put("\n".join(out), "Spec/Lemmas/Math/Projection/Suites")
    return "".join(out)

def scan(c):
    for i in range(230, 350, 4):
        t = i/100
        mu = floor(max(cell(u/1000, u/1000, t, c) for u in range(280, 1100))*1e5 + 6)/1e5
        p = points(t, c, mu)
        print(t, mu, p and len(p[1]), [best_x(k, l, t, mu)/100 for k, l in ROWS])

if __name__ == "__main__":
    scan(float(sys.argv[2])) if sys.argv[1:2] == ["scan"] else main()
