#!/usr/bin/env python3
"""Frazil under adaptive corruption and quantum queries, beside second committees: terms of proofs/second-committees-frazil.md.

Command: python3 calc/security/second-committees-frazil-quantum.py   (from code/; exit code 0 if each case ends as wanted)

All terms are base-2 logarithms, and totals are rounded up. Advantages are put to zero, or each advantage against ML-KEM is priced as a search for 32 bytes, at 4u^2.
The far end is left in. Each total takes the worse of the two forms, three rounds and two.
"""
import os
import sys
import types
from math import comb, log2

here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, "..", "variants", "falls_quantum_terms.py")
FQ = types.ModuleType("ledger")      # the rules of the ledger for one list, without its tables
FQ.__dict__["__file__"] = path
exec(open(path).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck
DEL, LQ, n, W, NU, NONE = FQ.DEL, FQ.LQ, FQ.n, FQ.W, FQ.NU, FQ.NONE
N, f, A = 25, 8, 65
ok = True


def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")


def bound(form, Q, D, cells, pairs, setups, keys, total, shut, nek=None, priced=False, named=False, hashed=False, kem=True, parts=False):
    """Theorem 1. cells: n_ct; pairs: n_pk; setups: R_1; keys: n_key; total: Q_Sigma; shut: m_L; nek: ML-KEM keys that are shown."""
    g, s, th = FQ.SIGNER[form], add(Q, n), theta(Q, D, n)
    u, v, T, more = (D + Q) / 2 - 128, s / 2 - 128, log2(N), total - A
    n0, n1 = log2(comb(N, f)), log2(sum(comb(N, j) for j in range(f + 1)))
    lk = luck(g["luck"], W, NU, Q, D, n, FQ.NS + more)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, cells - 174.8, 2 * cells - 256)
    xk, ek = FQ.kem(cells, Q, D, priced, named) if kem else (NONE, NONE)
    first = add(pairs, T + keys)
    second = add(setups + add(n0, log2(FQ.COVERS[N, f])), keys + log2(comb(N, 2)), T + keys)
    both, ns = add(first, second), T + total
    x2 = add(1.5 + u, 1 + u, v + first / 2, v + second / 2, (s + ns - 384) / 2, x0)
    e2 = add(2 + n - 256, s + both - 256, 2 * both - 256, add(s, ns) + ns - 384, e0, col(Q, D, n))
    xl = add(1 + (D + Q + add(log2(shut) - 256, n + DEL)) / 2, n + (1 + s + DEL) / 2)
    el = add(n + log2(shut) - 256, 1 + 2 * n + DEL, s + n + DEL)
    tests = FQ.TESTS + more + add(-256, -256, -11 * LQ)
    layouts = n - 265
    sw = s + A + add(DEL, -627)
    y = add(luck([n1 - 319], W, NU, Q, D, n, FQ.NS + more), n + DEL, A - 370, g["far"])
    core = add(col(Q, D, n), th + DEL, keys + g["k"] + add(-216, root((1 + sw) / 2, add(y, 1 + sw))))
    out = add(lk, root(x0, add(e0, ek, root(add(xk, x2, xl), add(e2, tests, layouts, el, core)))), NONE if nek is None else 2 * nek - 250)
    if hashed:
        out = root(x0, add(e0, out))
    return dict(luck=lk, kem=2 * xk, keys=2 * x2, shut=2 * xl, core=core) if parts else out


worse = lambda *a, **k: max(bound(form, *a, **k) for form in ("Frazil 3", "Frazil 2"))
one = dict(cells=log2(600), pairs=log2(600), setups=0, keys=0, total=A)

print("1. Controls: one list, one set-up and one key return the figures of the ledger, at Q = 2^128 and D = 2^64")
want("three rounds, plain and named", [up(bound("Frazil 3", 128, 64, shut=2, named=x, **one)) for x in (False, True)], ["-49.2", "-54.1"])
want("two rounds with turns, plain and named", [up(bound("Frazil 2", 128, 64, shut=18, named=x, **one)) for x in (False, True)], ["-49.1", "-53.8"])
want("priced", up(bound("Frazil 3", 128, 64, shut=2, priced=True, **one)), "-43.5")
want("control, with no term for ML-KEM the first figure is missed", up(bound("Frazil 3", 128, 64, shut=2, kem=False, **one)) == "-49.2", False)

TWO = 11      # profiles of the specification in two rounds
SHUT = 2 * max(f + 1, TWO)
print(f"2. Profiles named in the run: m_L = {SHUT}, against 18 for one profile with turns")
for D in (40, 64):
    a, b = (bound("Frazil 2", 128, D, shut=m, named=True, **one) for m in (18, SHUT))
    print(f"  D = 2^{D}, named inputs: {a:.2f} to {b:.2f}")
want("the move lies under 0.1 bit", bound("Frazil 2", 128, 64, shut=SHUT, named=True, **one) - bound("Frazil 2", 128, 64, shut=18, named=True, **one) < 0.1, True)

L, K, TOTAL = 20, 22, 70
made = L + log2(600)
print(f"3. 2^{L} fit lists of 25 with f = 8 and one set-up each, 2^{K} names of key generations, 2^{TOTAL} attempts in all, salts hashed")
for name, cells, nek in (("ML-KEM keys for one list", made, L + log2(25)), ("1,024 long-term ML-KEM keys", 10 + log2(24) + L, 10)):
    print(f"  {name}: cells {cells:.1f}")
    for D in (40, 64):
        c = dict(cells=cells, pairs=made, setups=L, keys=K, total=TOTAL, shut=SHUT, nek=nek, hashed=True)
        p = bound("Frazil 3", 128, D, parts=True, **c)
        row = [up(worse(128, D, priced=pr, named=nm, **c)) for pr in (False, True) for nm in (False, True)]
        print(f"    D = 2^{D}: as specified {row[0]}, named {row[1]}; priced {row[2]}, named {row[3]}; search among challenges {D + 128 - 225}")
        print(f"      parts: checks {up(p['luck'])}, ML-KEM {up(p['kem'])}, keys {up(p['keys'])}, shut values {up(p['shut'])}, bracket {up(p['core'])}")
        plain = worse(128, D, **{**c, "hashed": False})
        want(f"      hashed salts move the total by under 0.01 bit at D = 2^{D}", worse(128, D, **c) - plain < 0.01, True)
sets = log2(sum(comb(N, j) for j in range(f + 1)) + comb(N, 2))
print(f"  factor on key-only forgery beside the index of the key: {log2(comb(N, f)) / 256:.2f} bit, against {sets:.1f} bits for a guess of list and set ({K + log2(comb(N, f)) / 256:.1f} and {K + sets:.1f} in all, at four names on each list)")


def cross(fn):
    """log2 of the number of lists at which the bound reaches the search among challenges."""
    lo, hi = 0.0, 80.0
    if fn(hi) <= -33:
        return "none up to 80"
    for _ in range(40):
        lo, hi = (lo, (lo + hi) / 2) if fn((lo + hi) / 2) > -33 else ((lo + hi) / 2, hi)
    return f"{lo:.1f}"


print("4. Lists, with one set-up and four names of key generations on each, at which the bound reaches the search among challenges, Q = 2^128, D = 2^64")
for name, cells in (("ML-KEM keys for one list", lambda r: r + log2(600)), ("1,024 long-term ML-KEM keys", lambda r: r + 10 + log2(24))):
    at = lambda **k: cross(lambda r: worse(128, 64, cells=cells(r), pairs=r + log2(600), setups=r, keys=r + 2, total=max(TOTAL, r), shut=SHUT, hashed=True, **k))
    print(f"  {name}: {at()}, priced {at(priced=True)}; named {at(named=True)}, priced {at(named=True, priced=True)}")
sys.exit(0 if ok else 1)
