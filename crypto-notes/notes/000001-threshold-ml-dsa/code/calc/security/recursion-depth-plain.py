#!/usr/bin/env python3
"""A second count of the depths in security/recursion-tree.md: Tables T1, T2 and T3.
Run: python3 recursion-depth-plain.py   (half a minute)

It shares no code with recursion-depth.py and compares its cells with the stored output of that script. It takes the sizes
and prices as the text prints them, computes in plain doubles where that script uses logarithms, walks the sizes of the
attacker in quarter bits where that script takes half bits, and finds the weights a and b of Lemma 9 in proofs/aggregate.md
by golden sections. It is not independent of that script in the reading of the text: both count calls for salts on the
attacker's own gates and cap, keep the text at level 0 at its first length, add the term for a preimage of zero to Psi^2, and put
the factor 2e of the bounds for a permutation on all terms of Lemma T1. It tests arithmetic and grids, and neither the formulas nor the estimates
of gates. A depth is a whole number, so its match shows agreement within one level; the rooms of Table T1 are the finer test.
"""
import re
from pathlib import Path

import numpy as np

KEYS = (10, 14, 20, 24, 28)
LINES = ((None, 2.0**-143), (2.0**40, 2.0**(40 - 157)), (2.0**64, 2.0**(64 - 157)), (2.0**96, 2.0**(73 - 157)))  # cap, chance per gate
ROUNDS, PLACES, E2 = 911, 41243424, 2.0**-448
HONEST, DRAWN, CHAIN, STARTS, LAST = 2.0**85, 2.0**54, 2.0**13, 2.0**6, 32
GOLD = (5**0.5 - 1) / 2


def least(f, lo, hi, steps):
    """The point of least f on [lo, hi], for f with one valley, at each place of an array."""
    a, b = hi - GOLD * (hi - lo), lo + GOLD * (hi - lo)
    fa, fb = f(a), f(b)
    for _ in range(steps):
        left = fa < fb
        lo, hi = np.where(left, lo, a), np.where(left, b, hi)
        new = np.where(left, hi - GOLD * (hi - lo), lo + GOLD * (hi - lo))
        fn = f(new)
        a, b, fa, fb = np.where(left, new, b), np.where(left, a, new), np.where(left, fn, fb), np.where(left, fa, fn)
    return (a + b) / 2


def psi_squared(kappa, q, d, qc):
    """Lemma 9 in its form for the inner proof. Each pair a, b > 0 gives a bound, and log Psi is convex in log a and log b."""
    lam2 = (160 * PLACES + 3) * E2
    wide = np.sqrt(E2 * PLACES)
    xi = lambda k: (np.sqrt(k) + np.sqrt(ROUNDS * (q + qc) * 2.0**-507))**2 + lam2 * (q / 2 + qc)
    amp = lambda k: np.sqrt(2 * d * q * xi(k)) + q * (np.sqrt(lam2) + np.pi * wide)
    one, zero, third = amp(kappa), amp(0.0), wide * np.sqrt(qc * q)
    luck, y2 = qc * kappa, 161 * (2 * (PLACES + ROUNDS + 1) + 4) * (qc * E2) * (q + qc / 2)

    def psi(u, v):
        a, b = np.exp2(u), np.exp2(v)
        phi = 1 + a + b
        return (phi + b) * one + a * zero + phi * third + np.sqrt(phi * (1 + b) * luck / a + phi * phi * y2 / b)
    lo, hi = np.full_like(q, -90.0), np.full_like(q, 90.0)
    u = v = np.zeros_like(q)
    for _ in range(3):
        v = least(lambda x: psi(u, x), lo, hi, 22)
        u = least(lambda x: psi(x, v), lo, hi, 22)
    return psi(u, v)**2


class Reading:
    """One reading of the premise: slack s, growth of gates, of quantum gates and depth, and of calls for salts."""

    def __init__(self, s, chi, chi_q=1.0, chi_s=1.0, salt=443, grows=True, proved=False, kappa=2.0**-218):
        self.s, self.chi, self.chi_q, self.chi_s, self.kappa = s, chi, chi_q, chi_s, kappa
        self.salt, self.grows, self.proved = salt, grows, proved
        self.sizes = [np.append(np.exp2(np.arange(0, -np.log2(per), 0.25)), 1 / per) for _, per in LINES]
        self.levels = [[] for _ in LINES]

    def level(self, i, k):
        """The gates at level k on line i, and for each kind of salt the errors for knowledge and for folds, and alpha."""
        done, cap, ga = self.levels[i], LINES[i][0], self.sizes[i]
        while len(done) <= k:
            n = len(done)
            g = 13.6 * ga + 2**109.4 if n == 0 else self.chi * done[-1][0] + 2.0**103
            qc = g * min(1.0, 2**(self.s - 16.2)) + HONEST
            salt_calls, steer = (ga / 2**17.2 + HONEST) * self.chi_s**n, 0.0
            if cap is None:
                ideal = lambda kappa: qc * kappa + 161 * (qc * 2.0**-449) * qc + qc * E2
                search = qc
            else:
                q = np.maximum(5 * ga * self.chi_q**n * min(1.0, 2**(self.s - 17.0)), 1.0)
                d = np.clip(np.minimum(12 * cap, 5 * ga) * self.chi_q**n * min(1.0, 2**self.s / 63), 1.0, q)
                ideal = lambda kappa: psi_squared(kappa, q, d, qc) + (q + qc) * E2
                search = (np.sqrt(qc) + 2 * np.sqrt(d * q))**2
                qs = ga / 2**18.0
                steer = np.where(qs >= 1, 2 * np.sqrt(np.clip(np.minimum(cap, ga) / 126, 1.0, np.maximum(qs, 1.0)) * qs), 0.0) * self.chi_s**n
            text = 2**10 * g if self.grows and n else 2**10 * ga + 2.0**30
            know, fold, terms = ideal(self.kappa), ideal(2.0**-251), {}
            for kind, count in (("drawn", DRAWN * self.chi_s**n), ("hashed", (np.sqrt(salt_calls) + steer)**2)):
                if self.proved and cap is None:      # the bounds for a permutation, which add to chances
                    more = text * 2.0**-507 * qc * (4 * np.e * qc + 4 * np.e**2 * count * STARTS) + 2 * np.e * text * 2.0**-self.salt * count
                    terms[kind] = (2 * np.e * know + more, 2 * np.e * fold + more, 0.0)
                else:
                    terms[kind] = (know, fold, np.sqrt(text * 2.0**-self.salt * count) + np.sqrt(text * 2.0**-507 * CHAIN * search))
            done.append((g, terms))
        return done[k]

    def game(self, i, depth, kind):
        """Theorem T3 at this depth."""
        errors = roots = 0.0
        for k in range(depth):
            know, fold, alpha = self.level(i, k)[1][kind]
            errors, roots = errors + know + (np.sqrt(fold) + alpha)**2, roots + alpha
        know, _, alpha = self.level(i, depth)[1][kind]
        return (np.sqrt(errors + (np.sqrt(know) + alpha)**2) + roots)**2

    def room(self, depth, keys, kinds=("drawn", "hashed")):
        floor, gaps = max(2.0**-50, 2.0**(keys - 67)), []
        for i, (_, per) in enumerate(LINES):
            share = floor / 2 + self.sizes[i] * per / 8
            gaps.append(np.log2(share / (2.0**keys * sum(self.game(i, depth, kind) for kind in kinds))).min())
        return min(gaps)

    def depths(self, *kinds):
        out = []
        for keys in KEYS:
            depth = -1
            while depth < LAST and self.room(depth + 1, keys, kinds or ("drawn", "hashed")) >= 0:
                depth += 1
            out.append(depth)
        return out


def paid(s, **k):
    return Reading(s, 1 + 2**s * (1 + 2**4.1), 1 + 2**s, **k)


stored = (Path(__file__).parent / "recursion-depth.out").read_text()
bad = 0


def check(text, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + text, flush=True)


def row(name):
    """The five depths that recursion-depth.py printed under this name."""
    return [int(x) for x in re.search(r"^  %s +([-\d ]+)$" % re.escape(name), stored, re.M).group(1).split()]


first = {float(s): ([int(x) for x in d.split()], [float(x) for x in r.split()])
         for s, d, r in re.findall(r"^  slack (\S+), chi .*?: ([\d ]+); room ([-\d. ]+);", stored, re.M)}
print("Table T1: slack | depth at keys 2^%s | room at depth 7" % list(KEYS))
gap = 0.0
for s, (depths, rooms) in first.items():
    p = paid(s)
    got, room = p.depths(), [p.room(7, u) for u in KEYS]
    gap = max(gap, *(abs(x - y) for x, y in zip(room, rooms)))
    check("%.1f | %s | %s" % (s, " ".join("%2d" % x for x in got), " ".join("%5.1f" % x for x in room)), got == depths)
check("six rows; the rooms lie within %.1f bit of the printed ones" % (np.ceil(gap * 10) / 10), len(first) == 6 and gap < 0.2 and all(len(r) == len(KEYS) for _, r in first.values()))

print("Table T2")
one, gate = 1 + 2 * (1 + 2**4.1), 17.0
for name, p in (("no growth, slack 1", Reading(1, 1)), ("no growth, a call for each gate", Reading(gate, 1)),
                ("calls paid, filing free (chi = chi_q = 5), slack 2", Reading(2, 5, 5)),
                ("all counts double, slack 1", Reading(1, 2, 2, 2)), ("all counts double, a call for each gate", Reading(gate, 2, 2, 2)),
                ("growth as paid at slack 1, errors at slack 9", Reading(9, one, 3)),
                ("growth as paid at slack 1, a call for each gate", Reading(gate, one, 3)),
                ("all counts grow by 37, slack 1", Reading(1, one, one, one)),
                ("a call costs one gate, and an entry 2^9 gates", Reading(gate, 2 + 2**9, 2)),
                ("a call costs one gate, and an entry 2^20.3 gates", Reading(gate, 2 + 2**20.3, 2))):
    got = p.depths()
    check("%-52s %s" % (name, " ".join("%2d" % x for x in got)), got == row(name))

print("Table T3")
for grows in (True, False):
    short, how = paid(1.0, grows=grows, salt=320), dict(grows=grows, proved=True)
    for tail, got in (("known attacks; 443 bits", paid(1.0, grows=grows).depths()),
                      ("known attacks; 320 bits, drawn", short.depths("drawn")), ("known attacks; 320 bits, hashed", short.depths("hashed")),
                      ("proved for a permutation; 443 bits", paid(1.0, **how).depths()),
                      ("proved for a permutation; 443 bits; a call for each gate", Reading(gate, one, 3, **how).depths()),
                      ("proved for a permutation; counts double, a call for each gate", Reading(gate, 2, 2, 2, **how).depths())):
        name = "text %s; %s" % ("grows" if grows else "stays", tail)
        check("%-74s %s" % (name, " ".join("%2d" % x for x in got)), got == row(name))

print("Controls")
check("control: with gates that grow a fifth faster the row at slack 1 is not met", Reading(1, 1.2 * one, 3).depths() != first[1.0][0])
check("control: with a round error of 2^-217 the room at slack 1 and 2^14 keys moves by over half a bit",
      abs(paid(1.0, kappa=2.0**-217).room(7, 14) - first[1.0][1][1]) > 0.5)
check("control: with quantum gates that do not grow the row at slack 4 is not met", Reading(4, 1 + 16 * (1 + 2**4.1), 1).depths() != first[4.0][0])
q, d = np.array([2.0**82]), np.array([2.0**33])
lone = float(psi_squared(2.0**-218, q, d, np.array([1.0]))[0] / (2 * d[0] * q[0] * 2.0**-218))
check("with one classical call Psi^2 is 2 d Q kappa, times %.2f" % lone, 1 <= lone < 1.04)
raise SystemExit(1 if bad else 0)
