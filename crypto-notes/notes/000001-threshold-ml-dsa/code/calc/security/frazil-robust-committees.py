#!/usr/bin/env python3
"""Robust Frazil beside second committees: sizes of proofs/frazil-robust-committees.md.

Command: python3 calc/security/frazil-robust-committees.py   (from code/; exit code 0 if each case ends as wanted)

All terms are base-2 logarithms, and totals are rounded up. Advantages are put to zero, or each advantage against ML-KEM or
ML-DSA-87 is priced as a search for 32 bytes, at 4u^2. The far end is left in.
"""
import os
import sys
import types
from math import comb, e, log2

here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, "..", "variants", "falls_quantum_terms.py")
FQ = types.ModuleType("ledger")      # the rules of the ledger for one list, without its tables
FQ.__dict__["__file__"] = path
exec(open(path).read().split('\nprint("1. Controls')[0], FQ.__dict__)
add, root, col, theta, up, luck, kem = FQ.add, FQ.root, FQ.col, FQ.theta, FQ.up, FQ.luck, FQ.kem
DEL, LQ, n, W, NU, NONE = FQ.DEL, FQ.LQ, FQ.n, FQ.W, FQ.NU, FQ.NONE
N, f, A = 25, 8, 65
CALL = log2(14) + add(-256, -11 * LQ, -6 * log2(FQ.PF))
sets = lambda k, low=0: log2(sum(comb(N, j) for j in range(low, k + 1)))
ok = True


def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")


def bound(Q, D, cells, pairs, setups, names, served, claims, nek=None, salts=69, tests=76, items=80, priced=False, fields=False, parts=False):
    """Theorem 1 (c). cells: n_ct; pairs: n_pk; setups: R_1; names: n_key; served: R'; claims: n_cl; nek: ML-KEM keys that are shown.
    fields: firm-key names the set-up and firm-pad the key, so that one string meets an input."""
    s, th, T = add(Q, n), theta(Q, D, n), log2(N)
    u, v, n0 = (D + Q) / 2 - 128, s / 2 - 128, log2(comb(N, f))
    c, adv = col(Q, D, n), 2 + 2 * u if priced else NONE
    lk = add(luck([CALL], W, NU, Q, D, n, T + salts), -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, cells - 174.8, 2 * cells - 256)
    xk, ek = kem(cells, Q, D, priced, False)
    counts = [pairs, setups + n0, served + sets(f + 2, 2), served + log2(comb(N, 2))]
    m1, m2 = (0, 0) if fields else (setups, served)
    x2 = add(1 + u, 1.5 + u, 1 + u + m1 / 2, 1 + u + m2 / 2, *[v + x / 2 for x in counts], x0)
    e2 = add(log2(4 + 2.0**m1 + 2.0**m2) + n - 256, s + add(*counts) - 256, 2 * add(*counts) - 256, e0, c)
    xl = add(1 + (D + Q + add(-255, n + DEL)) / 2, n + (1 + s + DEL) / 2)
    el = add(n - 255, 1 + 2 * n + DEL, s + n + DEL)
    cc = 2 * add((tests + add(-11 * LQ, s + DEL)) / 2, 1 + (D + Q + log2(2 + N * (N + 2)) + s + DEL) / 2, n + (log2(N + 1) + s + DEL) / 2)
    tal = root(1 + u, add(n - 256, c, T + cc))
    lay = n0 + add(12 + items, 14 + names, 20 + items) - 265
    sw, k = s + A + add(DEL, -627), log2(1.0018) + N * 2.0 ** (A - 88.4) * log2(e)
    known = luck([sets(f) - 319], W, NU, Q, D, n, T + salts)
    core = add(c, th + DEL, names + k + add(-216, root((1 + sw) / 2, add(known, n + DEL, A - 370, 1 + A - 160, 1 + sw))))
    rest = add(tests + add(-256, -11 * LQ), tal, lay, el, 2 * v, core)
    y = add(lk, root(x0, add(e0, ek, root(add(xk, x2, xl, v), add(e2, rest)))))
    xp = add(2 + (D + Q + n + DEL) / 2, 1 + (s + n + DEL) / 2)
    out = add(c, 2 * n + DEL, root(xp, add(1 + 2 * n + DEL, s + n + DEL, claims + adv, y)), NONE if nek is None else 2 * nek - 250)
    return dict(kem=2 * xk, keys=2 * x2, claims=claims + adv, core=core) if parts else out


P, T = log2(N * (N - 1)), log2(N)
lists = lambda r, cells, names: dict(cells=cells, pairs=r + P, setups=r, names=names, served=r, claims=r + T)

print("1. Controls: one list of 25 returns the figures of the quantum bound for one list, at Q = 2^128")
want("one set-up and one key, D = 2^64, plain and priced", [up(bound(128, 64, priced=p, **lists(0, P, 0))) for p in (False, True)], ["-49.2", "-43.5"])
want("the same at D = 2^40", [up(bound(128, 40, priced=p, **lists(0, P, 0))) for p in (False, True)], ["-73.2", "-68.5"])
want("2^20 set-ups with one key each, D = 2^64", up(bound(128, 64, **lists(20, 20 + P, 20))), "-29.3")
want("control, with the cells of one set-up the last figure is missed", up(bound(128, 64, **lists(20, P, 20))) == "-29.3", False)

L, K = 20, 22
print(f"2. 2^{L} fit lists of 25 with f = 8, one set-up and one key in service on each, 2^{K} names of key generations, counts of honest work 2^5 times those of one key")
more = dict(salts=74, tests=81, items=85)
for name, cells, nek in (("ML-KEM keys for one list", L + P, L + T), ("1,024 long-term ML-KEM keys", 10 + log2(24) + L, 10)):
    print(f"  {name}: cells {cells:.1f}")
    for D in (40, 64):
        c = dict(lists(L, cells, K), nek=nek, **more)
        p = bound(128, D, parts=True, priced=True, **c)
        a, b, g = bound(128, D, **c), bound(128, D, priced=True, **c), bound(128, D, fields=True, **c)
        print(f"    D = 2^{D}: {up(a)}, priced {up(b)}; search among challenges {D + 128 - 225}; keys {up(p['keys'])}, claims priced {up(p['claims'])}, bracket {up(p['core'])}")
        want(f"      the two labels that name their key by a digest add under 0.1 bit ({a - g:.3f})", a - g < 0.1, True)


def cross(fn):
    lo, hi = 0.0, 80.0
    for _ in range(40):
        lo, hi = (lo, (lo + hi) / 2) if fn((lo + hi) / 2) > -33 else ((lo + hi) / 2, hi)
    return f"{lo:.1f}"


print("3. Lists, with one set-up, one key and four names on each, at which the bound reaches the search among challenges, Q = 2^128, D = 2^64")
for name, cells in (("ML-KEM keys for one list", lambda r: r + P), ("1,024 long-term ML-KEM keys", lambda r: r + 10 + log2(24))):
    print(f"  {name}: " + ", priced ".join(cross(lambda r: bound(128, 64, priced=p, **lists(r, cells(r), r + 2), **more)) for p in (False, True)))

sys.exit(0 if ok else 1)
