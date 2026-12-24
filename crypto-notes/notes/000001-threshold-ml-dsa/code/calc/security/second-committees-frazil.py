#!/usr/bin/env python3
"""Frazil beside second committees: counts and terms of proofs/second-committees-seeds.md.

Command: python3 calc/security/second-committees-frazil.py   (from code/; exit code 0 if each case ends as wanted)

Part 1: reports after key generation. A list of N operators has at most f corrupt ones. The honest ones all hold a share
from one run on some list of keys, under some profile of the specification, and the corrupt ones report anything.
A rule fails if it accepts a key whose list has more foreign lines than its bound.
Part 2: the terms that many lists change, as base-2 logarithms, with the advantages put to zero. Totals are rounded up.
"""
import os
import sys
import types
from math import comb, log2

here = os.path.dirname(os.path.abspath(__file__))
QT = types.ModuleType("terms")      # the rules of the lift, without its tables
exec(open(os.path.join(here, "..", "variants", "engine_quantum_terms.py")).read().split("\ncontrols()")[0], QT.__dict__)
add, root = QT.add, QT.root
ok = True


def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")


print("1. Reports")
ROWS = [(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 9, 4), (9, 13, 4), (13, 13, 6), (13, 19, 6), (17, 17, 8), (17, 25, 8)]


def falls(meant, names):
    """The rows of a run that the rule accepts for the meant row although its list is unfit, with the fewest cheaters."""
    out = []
    for run in ROWS:
        for c in range(meant[2] + 1):
            honest = meant[1] - c
            same_lines = run[1] == meant[1]
            accepted = honest <= run[1] and ("profile" not in names or run == meant) and ("holders" not in names or same_lines)
            if accepted and run[1] - honest > run[2]:
                out.append((run, c))
                break
    return out


show = lambda r: f"{r[0]} of {r[1]}"
for meant in ROWS:
    got = falls(meant, ())
    print(f"  meant {show(meant)}, f = {meant[2]}: kid and tr alone accept " + (", ".join(f"{show(r)} ({c} corrupt)" for r, c in got) or "no unfit row"))
want("control, rows at which reports of kid and tr accept an unfit list", sum(bool(falls(m, ())) for m in ROWS), 10)
want("control, the same with the digest of the holders added", [show(m) for m in ROWS if falls(m, ("holders",))], ["13 of 13"])
want("with the profile added", sum(bool(falls(m, ("profile",))) for m in ROWS), 0)

print("2. Terms among 25 holders, f = 8, n = 2^100")
P = 60392640 * QT.q + 1
call = add(log2(14) + add(-256, log2(3) - 256, -11 * QT.LQ, -6 * log2(P)), 1 - 6 * log2(P))
N, f, n, A = 25, 8, QT.N_, 65
M, sets = log2(N), log2(sum(comb(N, j) for j in range(f + 1)) + comb(N, 2))


def terms(Q, D, slots, steps, keys, total, shut, a=5, lists=0, per_list=0, used=None):
    """slots: n_ek c; used: slots that are taken; steps: pair keys with a string of a slot; keys: n_key; total: Q_Sigma; shut: values at one point."""
    used = slots if used is None else used
    s, th = add(Q, n), QT.theta(Q, D, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    more = total - A
    lk = QT.luck([call], QT.W, QT.NU, Q, D, n, QT.NS + more)
    xl = add(1 + (D + Q + add(log2(shut) - 256, n - 512)) / 2, n + (1 + s - 512) / 2)
    known = QT.luck([-319], QT.W, QT.NU, Q, D, n, QT.NS + more)
    core = lambda k: k + add(-217, -240, A + 1 - 160, known)
    rest = lambda k, ct: add(QT.col(Q, D, n) + 1, th - 512, 76 + more - 251.9, log2(a) + th - 256, M + total + th - 384, add(log2(7) + n, 2 * ct) - 256, core(k))
    xk = add(2 + u, 0.5 + steps + v)
    late = root(add(xk, xl), rest(keys, slots))
    xd = add(1.5 + u + used / 2, 0.5 + v + used / 2)
    plain = root(add(xd, xl), add(rest(keys, slots), add(1 + n + used, 1 + s + used, 2 * used - 1) - 256))
    static = add(lk, min(late, plain))
    # Falls: weak tests on all slots first, then cells for a list and a set.
    xw = 2 + u + (1 + slots) / 2
    cells = lists + sets + root(xl, rest(per_list, 0))
    falls_ = add(lk, root(xw, add(slots + th - 255, 2 * slots - 256, cells)))
    return dict(luck=lk, xk=2 * xk, plain=2 * xd, xl=2 * xl, static=static, xw=2 * xw, cells=cells, falls=falls_, guess=add(lk, sets + late))


one = lambda Q, D, **k: terms(Q, D, log2(600), log2(1200), 0, A, 2, **k)
r1 = lambda x: round(x, 1)
want("control, one list returns the printed static totals", [r1(one(128, D)["static"]) for D in (40, 64)], [-78.3, -54.3])
want("control, and the printed guess", [r1(one(128, D)["guess"]) for D in (40, 64)], [-60.2, -36.2])
want("control, with no term for shut values the printed total is missed", r1(terms(128, 64, log2(600), log2(1200), 0, A, 2**-40)["static"]) == -54.3, False)
moved = [r1(terms(128, 64, log2(600), log2(1200), 0, A, m)["static"] - one(128, 64)["static"]) for m in (9, 54, 78)]
print(f"  shut values at one point 9, 54, 78: the total moves by {moved} (printed: 0.2, and up to 0.8)")
want("control, these lie within the printed moves", moved[0] <= 0.2 and moved[2] <= 0.8, True)

L, K, TOTAL, SHUT = 20, 22, 70, 54
made = L + log2(600)
print(f"2^{L} fit lists with one set-up each, 2^{K} key generations, 2^{TOTAL} attempts in all, {SHUT} shut values at a point")
print(f"  classical, 2^128 calls: far end {K + A + 1 - 160}, checks {128 + call:.1f}, shut values {128 - 254}, margin {K + 128 - 319}, coin {K + A + 128 - 379}, private seeds {128 + TOTAL + M - 384:.1f}")
for name, slots in (("fresh ML-KEM keys", made), ("1,024 lasting keys", 10 + log2(24) + L)):
    print(f"  {name}: cells {slots:.1f}, failures {slots - 174.8:.1f}")
    for out in (made, 40, 56):
        steps = add(1 + made, out)
        line = []
        for D in (40, 64):
            t = terms(128, D, slots, steps, K, TOTAL, SHUT, lists=L, per_list=K - L, used=made)
            line.append(f"D = 2^{D}: pair keys {t['xk']:.1f} or {t['plain']:.1f}, shut values {t['xl']:.1f}, luck {t['luck']:.1f}, static {QT.up(t['static'])}")
        print(f"    outer pair keys 2^{out:.1f}; " + "; ".join(line))
    for D in (40, 64):
        t = terms(128, D, slots, 1 + made, K, TOTAL, SHUT, lists=L, per_list=K - L)
        print(f"    falls, D = 2^{D}: weak tests {t['xw']:.1f}, lists and sets {t['cells']:.1f}, all {QT.up(t['falls'])}; search among challenges {D + 128 - 225}")
by_labels = terms(128, 64, made, 1 + made, K, TOTAL, SHUT, a=3 + 2 * 2**K)["static"]
print(f"  with layer and own keys counted key by key, a = 3 + 2^{K + 1}: static {QT.up(by_labels)} at D = 2^64")
both = [add(t["luck"], root(t["xl"] / 2, add(log2(7) + QT.theta(128, D, n) - 256, K + A + 1 - 160))) for D in (40, 64) for t in [terms(128, D, made, 1 + made, K, TOTAL, SHUT)]]
print(f"  with both ciphertexts in the input of a pair key: static {QT.up(both[0])} and {QT.up(both[1])}")
sys.exit(0 if ok else 1)
