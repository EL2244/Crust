"""Terms, margins and toys of proofs/gyre-helped-quantum.md.

Run: python3 gyre-helped-quantum.py
The margins take the classical entries for helped Gyre from ../margins and put the terms of the two theorems in their place.
"""
import copy
import importlib
import itertools
import os
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, factorial, lgamma, log, log2, sqrt

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
mg = importlib.import_module("_margins")
add = lambda *t: mg.lsum(list(t))
LQ = log2(8380417)
up = lambda x: ceil(x * 10 - 1e-9) / 10  # bounds round up to a tenth


def load(h):
    """The least L with log2 L! >= 368 (h + 1) + 930."""
    n = 1
    while lgamma(n + 1) / log(2) < 368 * (h + 1) + 930:
        n += 1
    return n


def contexts(m, h):
    """log2 of contexts times values times 2^256, for one shape: digest, label and index, set, points and spare lanes."""
    worst = max(-(-16 // k) * h + k * -(-16 // k) - 16 for k in range(1, h + 2))
    return 512 + log2(27) + 21 + log2(comb(m, h)) + (worst + 16) * LQ + 256 + 1


def check(m, h, static):
    return (0 if static else log2(mg.subsets(m, h))) + log2(2 ** 24 + 256) - 16 * LQ


def terms(q, d, n, np_, m, h, t, rk, adv, static, named=False, qb=62, nn=64, nb=62):
    """All as base-2 logarithms; rk is log2 R_k, adv the IND-CCA advantage or None for 0."""
    s = add(q, n)
    u, v = (d + q) / 2 - 128, s / 2 - 128
    nr, nct = rk + log2(np_), 1 + rk + log2(np_ * (np_ - 1))
    kem = nct + adv if adv is not None else mg.NEG
    big = lambda eps: 2 * add(1 + (d + q) / 2, n / 2) + eps
    pair = lambda cnt, mm: (add(1 + u + mm / 2, v + cnt / 2), add(s + cnt, n + mm, 2 * cnt - 1) - 256)
    (xa, ea), (xb, eb) = pair(nr, log2(m) + rk), pair(nr + log2(3), rk)
    x0 = add(xa, xb)
    e0 = add(ea, eb, add(2 * add(log2(np_), nr) - 1, nct + nr) - 249, nct - 174.8, 2 * nct - 256)
    xc, ec = pair(add(nct, nr), 1 + rk)
    x1 = add(xc, 1 + (d + q - 11 * LQ) / 2)
    col = min(2 * add(1.5 + (d + q) / 2, n), 2 + 2 * add(1.5 + (d + q) / 2, n / 2)) + s - 512
    chk = add(add(qb, rk + log2(3)) + log2(load(h)) + check(m, h, static), -256)
    e1 = add(ec, n - 11 * LQ, col, big(-256), n - 256, log2(np_) + add(2 * nb - 257, 2 * nn - 513), chk)
    if static:
        xk, ek = add(2 + u, 1.5 + nct + v), kem
        e1 = add(e1, add(2 + n, 2 * nct - 1) - 256)
    elif named:
        mu = -255 - log2(1 - 2.0 ** (n - 255))
        if 3 + d + q + mu >= 0:
            return None
        a = 1 + q + mu + add(0, kem) - log2(1 - 2.0 ** (3 + d + q + mu))
        a1 = 1 + n + mu + add(0, kem, 2 + d + a)
        xk, ek = add(log2(mg.weak(d)) + kem / 2, 2 + (d + a) / 2), add(kem, 2 * add(1 + (d + a) / 2, a1 / 2))
    else:
        xk = add(log2(mg.weak(d)) + kem / 2, 2.5 + u + nct / 2)
        ek = add(1 + kem, nct + big(-255), 2 * nct - 256)
    total = 2 * add(x0, add(e0, ek, 2 * add(xk, x1, e1 / 2)) / 2)
    return dict(total=total, x0=2 * x0, xk=2 * xk, x1=2 * x1, e0=e0, ek=ek, e1=e1, col=col, chk=chk, nct=nct, u2=2 * u)


def phases(q, d, n, np_, m, h, t, rk, adv, falls):
    """The bound for repeated exposure in place of the bound for one exposure, for at most this many times of exposure."""
    r = terms(q, d, n, np_, m, h, t, rk, None, False)
    eta = 2 * add(1 + (d + q) / 2, n / 2) - 255
    both = r["nct"] + add(adv, eta)
    y = 1 + (log2(2 * falls + 1) + both) / 2
    ek = add(both, r["nct"] + adv, 2 * r["nct"] - 256)
    return 2 * add(r["x0"] / 2, add(r["e0"], ek, 2 * add(y, r["x1"] / 2, r["e1"] / 2)) / 2)


def void(fn, d):
    lo, hi = d, 256.0
    while hi - lo > 0.01:
        q = (lo + hi) / 2
        r = fn(q, d)
        lo, hi = (q, hi) if r is not None and r < 0 else (lo, q)
    return lo


print("The load L of the coins: the least L with log2 L! >= 368 (h + 1) + 930")
for h in (1, 2, 6, 8, 12, 33, 63):
    print("  h = %d: L = %d = 2^%.1f" % (h, load(h), log2(load(h))))
print("  the count of contexts stays under 368 (h + 1) + 930 for all shapes:",
      all(contexts(m, h) <= 368 * (h + 1) + 930 for m in range(1, 129) for h in range((m + 1) // 2)))
print("  control, with 900 in place of 930:",
      all(contexts(m, h) <= 368 * (h + 1) + 900 for m in range(1, 129) for h in range((m + 1) // 2)))
print("  control, the classical check must read -217 and -229 at M = 128:", ceil(check(128, 63, False)), ceil(check(128, 42, False)))
print("  control, c_D must read 11.26 and 21.51 at 2^32 and 2^64: %.2f %.2f" % (mg.weak(32), mg.weak(64)))

# name, parties, helpers, h, T
SIZES = [("3 of 5", 5, 5, 2, 3), ("13 of 25", 25, 25, 12, 13), ("9 of 25", 25, 25, 8, 9), ("17 of 25, 25 helpers", 50, 25, 8, 17),
         ("34 of 100", 100, 100, 33, 34), ("64 of 128", 128, 128, 63, 64)]
print("\nSmall terms, log2, at n = 2^84 classical calls and tags, 2^62 batches, 2^64 nonces a party, one key generation")
for q, d in ((96, 64), (128, 40), (128, 64)):
    print("Q = 2^%d, D = 2^%d, u^2 = 2^%d, c_D^2 + 2 = 2^%.1f" % (q, d, q + d - 256, log2(mg.weak(d) ** 2 + 2)))
    for name, *z in SIZES:
        a, st = terms(q, d, 84, *z, 0, None, False), terms(q, d, 84, *z, 0, None, True)
        nm = terms(q, d, 84, *z, 0, None, False, named=True)
        adv = min(0, 2 + q + d - 256)
        print("  %s: n_ct 2^%.1f; no advantage: static %.1f, adaptive %.1f, named %.1f; priced: static %.1f, adaptive %.1f, named %.1f, phases %.1f;"
              " checks %d (static %d), Col %d, x0^2 %.1f, x1^2 %.1f, e0 %d"
              % (name, a["nct"], up(st["total"]), up(a["total"]), up(nm["total"]), up(terms(q, d, 84, *z, 0, adv, True)["total"]),
                 up(terms(q, d, 84, *z, 0, adv, False)["total"]), up(terms(q, d, 84, *z, 0, adv, False, named=True)["total"]),
                 up(phases(q, d, 84, *z, 0, adv, z[2] if z[0] == z[1] else z[2] + z[3] - 1)),
                 ceil(a["chk"]), ceil(st["chk"]), ceil(a["col"]), up(a["x0"]), up(a["x1"]), ceil(a["e0"])))
print("Factors on u^2 = D Q / 2^256 with no advantage, 13 of 25: static %.1f bits, adaptive %.1f, named %.1f"
      % tuple(up(terms(128, 40, 84, 25, 25, 12, 13, 0, None, st, named=nm)["total"] + 88) for st, nm in ((True, False), (False, False), (False, True))))
for d in (40, 64):
    f = lambda st: void(lambda q, d_: terms(q, d_, 84, 25, 25, 12, 13, 0, min(0, 2 + q + d_ - 256), st)["total"], d)
    print("13 of 25, priced, D = 2^%d: void from 2^%.1f (static), 2^%.1f (adaptive)" % (d, f(True), f(False)))
print("13 of 25, 2^20 key generations, Q = 2^128, D = 2^40, priced: static %.1f, adaptive %.1f"
      % tuple(up(terms(128, 40, 84, 25, 25, 12, 13, 20, -86, st)["total"]) for st in (True, False)))
print("A guess of the corrupt set, log2:", [(n, round(log2(mg.subsets(z[1], z[2])), 1)) for n, *z in SIZES if z[0] == z[1]])

FILES = [os.path.join(HERE, "..", "margins", "_data", n + ".json")
         for n in ("yardstick", "hidden", "rime-gyre", "short-keys", "aggregates-seeds", "explored")]
instances, designs = mg.load(FILES)
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}
entry = lambda i, t, n: copy.deepcopy(next(d for d in designs if d["id"] == i and d["setting"]["T"] == t and d["setting"]["N"] == n))


def quantum(d, static):
    """All roots are added outside one square, which is at least the bound of the theorem."""
    d["model"] = "QROM"
    d["let"].update(P="log2(2*N*(N - 1)) + G", Hn="Qa + log2(N) + 14", S="log2(2**Qh + 2**Hn)", L=str(load(d["setting"]["f"])))
    root = lambda x: {"log2": x, "root": True, "short": "search on 32-byte strings"}
    d["hash"] = [root("2 + D + Qh + log2(N) + G - 256"), root("2 + D + Qh + G - 256"), root("3 + D + Qh + G - 256"),
                 root("2 + D + Qh - 11*lq"), root("S + log2(N) + G - 256"), root("S + log2(3*N) + G - 256"), root("S + P + 1 - 256"),
                 {"log2": "S + P + 2 - 256", "short": "writes"}, {"log2": "3 + D + Qh - 256", "short": "equal tasks of batches"},
                 {"log2": "2 + 2*log2(2**(1.5 + (D + Qh)/2) + 2**(Hn/2)) + S - 512", "short": "collisions of digests"}]
    if static:
        d["hash"] += [root("4 + D + Qh - 256"), root("3 + 2*P + S - 256")]
    else:
        kem = next(x for x in d["terms"] if x["instance"] == "mlkem-1024")
        kem["loss"] = {"hybrid": "P + 1"}
        d["terms"].append(dict(kem, loss={"hybrid": "P", "weak": "2*log2(weak(D))"}, root=True))
        d["hash"] += [root("5 + P + D + Qh - 256"), {"log2": "4 + P + D + Qh - 256", "short": "search on link secrets"}]
    sets = "0" if static else "log2(subsets(N, f))"
    d["stat"] = [x for x in d["stat"] if not any(w in x["log2"] for w in ("subsets", "log2(T)", "log2(N)"))] + [
        {"log2": "log2(2**Qb + 3*2**G) + log2(L) + " + sets + " + 24.01 - 16*lq"}, {"log2": "Hn + log2(N) + G + P - 253"},
        {"log2": "log2(N) + 2*Qb - 257"}]
    if static:  # the part of honest calls in the root for late cells
        d["stat"].append({"log2": "3 + 2*P + Hn - 256", "root": True})
    return d


print("\nMargins in bits, 2^64 signatures")
r = mg.row(entry("gyre-helped", 13, 25), pricers)
print("  control, the classical row at 13 of 25 must read -68.0 in gates: %+.1f" % r["gates"]["margin"])
for t, n in ((7, 13), (13, 25), (9, 25), (34, 100)):
    for i, name in (("gyre-helped-masks", "masks at their own width"), ("gyre-helped", "masks on MLWE-65")):
        for g in (0, 10):
            for st in (True, False):
                r = mg.row(quantum(entry(i, t, n), st), pricers, {"G": g})
                print("  %d of %d, %s, 2^%d key generations, %s: " % (t, n, name, g, "static" if st else "adaptive")
                      + "; ".join("%s %+.1f binds %s" % (k, r[k]["margin"], r[k]["binds"]) for k in ("q40", "q64"))
                      + "; online 2^%d" % ceil(r["q40"]["online"]))


def weights(nodes, at, p):
    return _weights(tuple(nodes), at, p)


@lru_cache(maxsize=None)
def _weights(nodes, at, p):
    out = []
    for a in nodes:
        w = 1
        for b in nodes:
            if b != a:
                w = w * (at - b) * pow(a - b, -1, p) % p
        out.append(w)
    return out


def solve(rows, rhs, p):
    """The solution of a square system modulo p."""
    n = len(rows)
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    for c in range(n):
        piv = next(r for r in range(c, n) if a[r][c] % p)
        a[c], a[piv] = a[piv], a[c]
        inv = pow(a[c][c], -1, p)
        a[c] = [x * inv % p for x in a[c]]
        for r in range(n):
            if r != c:
                a[r] = [(x - a[r][c] * y) % p for x, y in zip(a[r], a[c])]
    return [r[n] for r in a]


@lru_cache(maxsize=None)
def inverse(dealers, o, p):
    """Weights on these dealers that move output o of a dealing and keep the other outputs."""
    return solve([[pow(i + 1, k, p) for i in dealers] for k in range(len(dealers))], [int(k == o) for k in range(len(dealers))], p)


@lru_cache(maxsize=None)
def root(c, k, p):
    return next(y for y in range(p) if pow(y, k, p) == c)


def kernel(vectors, n, p):
    """A basis of the linear forms on F_p^n that vanish on all vectors."""
    a, pivots = [list(v) for v in vectors], []
    for c in range(n):
        piv = next((r for r in range(len(pivots), len(a)) if a[r][c] % p), None)
        if piv is None:
            continue
        k = len(pivots)
        a[k], a[piv] = a[piv], a[k]
        inv = pow(a[k][c], -1, p)
        a[k] = [x * inv % p for x in a[k]]
        for r in range(len(a)):
            if r != k:
                a[r] = [(x - a[r][c] * y) % p for x, y in zip(a[r], a[k])]
        pivots.append(c)
    return [[1 if c == f else (-a[pivots.index(c)][f] % p if c in pivots else 0) for c in range(n)] for f in range(n) if f not in pivots]


def fall_toy(j, early, mode):
    """Three helpers, h = 1, field of 5. Two bits s1, s2 from opened squares, t = s1 + s2 opens, helper j falls before or
    after that. Returns whether key and view have one distribution in the real game and under the simulator. The covers
    enter the view linearly, so their part is compared modulo the span of their coins."""
    p, m = 5, 3
    lane = weights([1, 2, 3], 0, p)
    out = lambda tab, o, b: sum(pow(i + 1, o, p) * tab[i][b] for i in range(m)) % p

    def sharing(i, x, y):
        a, b = (i + 1) % m, (i + 2) % m
        w = weights([a + 1, b + 1], i + 1, p)
        return [{a: x, b: y, i: (w[0] * x + w[1] * y) % p}[k] for k in range(m)]

    def cover(i, x, y):
        a, b = (i + 1) % m, (i + 2) % m
        return [{a: x, b: y, i: -(lane[a] * x + lane[b] * y) * pow(lane[i], -1, p) % p}[k] for k in range(m)]

    leak = lambda tab: tuple(tab[j]) + tuple(tab[i][j] for i in range(m) if i != j)
    seen = lambda sent, tab: tuple(sent) + leak(tab)
    span = []
    for i in range(m):
        for x, y in ((1, 0), (0, 1)):
            tab = [cover(i, x, y) if k == i else [0] * m for k in range(m)]
            span.append(seen([-out(tab, o, b) % p for o in (0, 1) for b in range(m)], tab))
    forms = kernel(span, 11, p)
    syndrome = lambda v: tuple(sum(a * b for a, b in zip(f, v)) % p for f in forms)

    def move(tab, dealers, e):
        w = inverse(tuple(dealers), 1, p)
        return [[(tab[i][b] + (w[dealers.index(i)] * e[b] if i in dealers else 0)) % p for b in range(m)] for i in range(m)]

    real, ideal = Counter(), Counter()
    fallen = [j] if early else []
    free = [b for b in range(m) if b not in fallen]
    one = [1] * m if not early or mode == "no zero" else [(b - j) * pow(-1 - j, -1, p) % p for b in range(m)]
    for c in itertools.product(range(p), repeat=6):
        r = [sharing(i, c[2 * i], c[2 * i + 1]) for i in range(m)]
        a = [[out(r, o, b) for b in range(m)] for o in (0, 1)]
        const = [sum(l * x for l, x in zip(lane, a[o])) % p for o in (0, 1)]
        if 0 in const:
            continue
        beta = [min(x, p - x) for x in const]
        bit = lambda o, x: (1 + x * pow(beta[o], -1, p)) * 3 % p
        sent = [a[o][b] ** 2 % p for o in (0, 1) for b in range(m)]
        zero = [[0] * m for _ in range(m)]
        s = (bit(0, const[0]), bit(1, const[1]))
        real[(s, tuple((bit(0, a[0][b]) + bit(1, a[1][b])) % p for b in range(m)), leak(r), syndrome(seen(sent, zero)))] += 4
        for key in itertools.product((0, 1), repeat=2):
            e = [2 * beta[1] * (sum(key) - sum(s)) * one[b] % p for b in range(m)]
            r2 = move(r, free[:2], e)
            a1 = [(a[1][b] + e[b]) % p for b in range(m)]
            want = [(a1[b] ** 2 - a[1][b] ** 2) % p for b in range(m)]
            star = free[0]
            z = [0 if b == star or mode == "no covers" else want[b] for b in range(m)]
            z[star] = -sum(lane[b] * z[b] for b in range(m)) * pow(lane[star], -1, p) % p
            cov = move(zero, free[:2], z)
            if not early and j == star and mode not in ("no hop", "no covers"):
                rest = [b for b in free if b != star]
                hop = [0] * m
                hop[star] = (want[star] - z[star]) % p
                hop[rest[0]] = -lane[star] * hop[star] * pow(lane[rest[0]], -1, p) % p
                cov = move(cov, rest, hop)
            shown_r, shown_c = (r, zero) if early else (r2, cov)
            ideal[(key, tuple((bit(0, a[0][b]) + bit(1, a1[b])) % p for b in range(m)), leak(shown_r), syndrome(seen(sent, shown_c)))] += 1
    return real == ideal


print("\nToy for Lemma 4, exact: three helpers, h = 1, field of 5; equal distributions of key and view")
print("  a fall after the opening, of helper 0, 1, 2:", [fall_toy(j, False, "lemma") for j in range(3)])
print("  a fall before the opening:", [fall_toy(j, True, "lemma") for j in range(3)])
print("  control, the defect does not hop:", [fall_toy(j, False, "no hop") for j in range(3)])
print("  control, covers are not moved:", [fall_toy(j, False, "no covers") for j in range(3)])
print("  control, the move does not vanish on a helper that fell before:", [fall_toy(j, True, "no zero") for j in range(3)])


def whole_toy(rng, order, mode):
    """Five helpers, h = 2, one bit for rho, four trits for s1 and s2, the check with one masked fold and the degree test.
    After the move, helpers fall in the given order. True if each shown state explains all messages of its helper, all
    dealings keep their form, and no shown entry changes."""
    p, m, h = 10009, 5, 2
    lane = weights(range(1, m + 1), 0, p)
    at0 = lambda v: sum(l * x for l, x in zip(lane, v)) % p
    root3 = root(p - 3, 2, p)
    nr, nc = 9 + 23, 9 + 18
    poly = lambda: (lambda c: [sum(x * pow(b + 1, k, p) for k, x in enumerate(c)) % p for b in range(m)])([rng.randrange(p) for _ in range(h + 1)])

    def cover(i):
        v = [rng.randrange(p) if b != i else 0 for b in range(m)]
        v[i] = -at0(v) * pow(lane[i], -1, p) % p
        return v
    rt = [[poly() for _ in range(-(-nr // 3))] for _ in range(m)]
    ct = [[cover(i) for _ in range(-(-nc // 3))] for i in range(m)]
    outs = lambda tab, n, b: [sum(pow(i + 1, u % 3, p) * tab[i][u // 3][b] for i in range(m)) % p for u in range(n)]

    def run(r, z, pub):
        """All messages of one helper from its points r, z and the public values; the lanes come from pub."""
        msg, tape, mask = [], r[:5], r[5:9]
        msg += [(tape[0] ** 2 - z[0]) % p] + [(tape[1 + i] ** 2 - mask[i] - z[1 + i]) % p for i in range(4)]
        if len(pub) < 1:
            return msg
        sq = [(mask[i] + pub[0][1 + i]) % p for i in range(4)]
        msg += [(tape[1 + i] * sq[i] - z[5 + i]) % p for i in range(4)] + [r[9]]
        if len(pub) < 2:
            return msg
        cubes, g = pub[1][:4], pub[1][4] + 7
        u = [r[29]] + [pow(g, t + 1, p) * x % p for t, x in enumerate(tape + tape[1:])]
        v = [r[30]] + tape + sq
        total = sum(pow(g, t + 1, p) * x for t, x in enumerate([pub[0][0]] + sq + cubes)) % p
        ev = lambda w, c: sum(a * b for a, b in zip(weights(range(10), c, p), w)) % p
        nodes = [c for c in range(19) if c != 9]
        msg += [(ev(u, c) * ev(v, c) - r[11 + k] - z[9 + k]) % p for k, c in enumerate(nodes)] + [r[10]]
        if len(pub) < 3:
            return msg
        kept = {c: (r[11 + k] + pub[2][k]) % p for k, c in enumerate(nodes)}
        kept[9] = (total - sum(kept[c] for c in range(1, 9))) % p
        x = pub[2][18] % (p - 40) + 30
        last = sum(a * kept[c] for c, a in enumerate(weights(range(19), x, p))) % p
        msg += [ev(u, x), ev(v, x), last, (r[31] + sum(pow(x + 1, k + 1, p) * y for k, y in enumerate(r[:9]))) % p]
        beta = root(pub[0][0], 2, p)
        roots = [root(c, 3, p) for c in cubes]
        trit = [(tape[1 + i] * pow(roots[i], -1, p) - sq[i] * pow(roots[i], -2, p)) * pow(root3, -1, p) % p for i in range(4)]
        return msg, ((1 + tape[0] * pow(beta, -1, p)) * pow(2, -1, p) % p, (3 * trit[0] + trit[1]) % p, (3 * trit[2] + trit[3]) % p), (beta, roots, g, x)
    state = lambda b, pub: run(outs(rt, nr, b), outs(ct, nc, b), pub)
    pub, done = [], 0
    for _ in range(3):
        rows = [state(b, pub) for b in range(m)]
        pub.append([at0(col) for col in list(zip(*rows))[done:]])
        done = len(rows[0])
    if pub[0][0] == 0 or 0 in pub[1][:4]:
        return True
    first = [state(b, pub) for b in range(m)]
    sent = [f[0] for f in first]
    assert at0([s[-4] for s in sent]) * at0([s[-3] for s in sent]) % p == at0([s[-2] for s in sent])
    beta, roots, g, x = first[0][2]
    rho, t = rng.randrange(2), rng.randrange(p)
    dummy = [at0([f[1][k] for f in first]) for k in range(3)]
    w, step = weights(range(10), x, p), [0] * nr
    step[0] = 2 * beta * (rho - dummy[0]) % p
    step[3] = (t - (2 + rho) * dummy[1] - dummy[2]) * roots[2] * root3 * pow(3, -1, p) % p
    if mode != "no chunks":
        step[29] = -sum(w[k + 1] * pow(g, k + 1, p) * y for k, y in enumerate(step[:5] + step[1:5])) * pow(w[0], -1, p) % p
        step[30] = -sum(w[k + 1] * y for k, y in enumerate(step[:5])) * pow(w[0], -1, p) % p
    if mode != "no mask":
        step[31] = -sum(pow(x + 1, k + 1, p) * y for k, y in enumerate(step[:9])) % p

    def move(tab, dealers, u, e):
        for i, a in zip(dealers, inverse(tuple(dealers), u % 3, p)):
            tab[i][u // 3] = [(y + a * d) % p for y, d in zip(tab[i][u // 3], e)]
    shows = list(range(9)) + list(range(10, 28))

    def mend(free, star, dealers):
        now = [state(b, pub)[0] for b in range(m)]
        for v, k in enumerate(shows):
            e = [(now[b][k] - sent[b][k]) % p if b in free and b != star else 0 for b in range(m)]
            e[star] = -at0(e) * pow(lane[star], -1, p) % p
            move(ct, dealers, v, e)
    free, shown, good = list(range(m)), {}, True
    for u in range(nr):
        move(rt, free[:3], u, [step[u]] * m)
    mend(free, 0, free[:3])
    opened = [state(b, pub)[1] for b in range(m)]
    good &= at0([o[0] for o in opened]) == rho and at0([((2 + rho) * o[1] + o[2]) % p for o in opened]) == t
    entries = lambda j: (copy.deepcopy((rt[j], ct[j])), [[d[j] for d in tab[i]] for tab in (rt, ct) for i in range(m)])
    for j in order:
        if j == free[0] and mode != "no hop":
            mend(free, free[1], free[1:4])
        free.remove(j)
        msg, own, _ = state(j, pub)
        good &= msg == sent[j] and own == opened[j]
        shown[j] = entries(j)
    fits = lambda v: all(sum(a * y for a, y in zip(weights([1, 2, 3], b + 1, p), v)) % p == v[b] for b in (3, 4))
    return good and all(entries(j) == e for j, e in shown.items()) and all(fits(d) for i in range(m) for d in rt[i]) \
        and all(at0(d) == 0 for i in range(m) for d in ct[i])


rng = random.Random(1)
orders = list(itertools.permutations(range(5), 2))
print("\nToy for Lemma 4, with the check: five helpers, h = 2, all 20 orders of two falls; orders in which each state explains its messages")
for mode in ("lemma", "no hop", "no chunks", "no mask"):
    print("  %s: %d" % ("as in the lemma" if mode == "lemma" else "control, " + mode, sum(whole_toy(rng, o, mode) for o in orders)))


def unitary(rs, n):
    return np.linalg.qr(rs.normal(size=(n, n)) + 1j * rs.normal(size=(n, n)))[0]


def swap_toy(rs, size, read):
    """One address, strings 0 to size - 1, values of one bit, and one entry under the symbol. The joint state over all tables after
    one query, which with read also reads the entry under the symbol. Returns two means over the hidden string r: the weight
    that the swap of the two entries moves, and twice the weight off the uniform entry of r."""
    v = unitary(rs, 2 * size)[0]
    psi = np.array([[v[2 * x + (y ^ tab[x] ^ read * tab[size])] for x in range(size) for y in (0, 1)]
                    for tab in itertools.product((0, 1), repeat=size + 1)]).reshape((2,) * (size + 1) + (-1,))
    mean = lambda move: sum(np.linalg.norm(move(r) - psi) ** 2 for r in range(size)) / size / 2 ** (size + 1)
    return mean(lambda r: psi.swapaxes(r, size)), 2 * mean(lambda r: psi.mean(axis=r, keepdims=True))


def ask(state, size):
    """One query, with the answer bit in the Hadamard basis. state[S] is the factor of the product of the signs of the entries in S."""
    out = defaultdict(lambda: np.zeros(2 * size, complex))
    for part, v in state.items():
        out[part][:size] += v[:size]
        for x in range(size):
            out[part ^ {x}][size + x] += v[size + x]
    return out


def late_gap(size, start, mid):
    """One query on start. Then the cell of the hidden string r is given to honest code, which shows its value y. Then the unitary
    mid(r, y) and one more query, unless mid is None. Returns the largest gap between the roots of the chances in the real and
    the late game, in either order, over tests that read y and, at the end, r. The means over all tables are exact."""
    first, real, late = ask({frozenset(): start}, size), [], []
    for r in range(size):
        for y in (0, 1):
            u = mid and mid(r, y)
            end = first if mid is None else ask({part: u @ v for part, v in first.items()}, size)
            late.append(sum(np.outer(v, v.conj()) for v in end.values()))
            real.append(late[-1] + (-1) ** y * sum(np.outer(end[part ^ {r}], v.conj()) for part, v in end.items() if part ^ {r} in end))
    best = 0
    for one, other in ((np.array(real), np.array(late)), (np.array(late), np.array(real))):
        for lam in np.geomspace(1, 4096, 25):
            val, vec = np.linalg.eigh(one - lam * other)
            keep = vec * (val > 1e-9)[:, None, :]
            p, p1 = (max(0, (keep.conj() * (m @ keep)).sum().real / (2 * size)) for m in (one, other))
            best = max(best, sqrt(p) - sqrt(p1))
    return best


rs = np.random.default_rng(1)
print("\nToy for Lemma 1 (b), one address, values of one bit")
runs, spoiled = ([swap_toy(rs, 4, read) for _ in range(150)] for read in (0, 1))
print("  four strings, 150 random states after one query; the swap moves twice the weight off the uniform entry: %s; control, the entry"
      " under the symbol was read: %s" % tuple(all(abs(a - b) < 1e-9 for a, b in x) for x in (runs, spoiled)))
print("  this weight is at most 2 s / 4 for s = 1: %s; control, at most s / 4: %s" % tuple(all(a <= c + 1e-9 for a, _ in runs) for c in (0.5, 0.25)))
size = 32
hide, swap = 2 * sqrt(1 / size), sqrt(2 / size)
draws = [(unitary(rs, 2 * size)[0], unitary(rs, 2 * size), unitary(rs, 2 * size)) for _ in range(4)]
gaps = [late_gap(size, start, lambda r, y: turn[y]) for start, *turn in draws]
print("  32 strings, one query before the cell is given and one after: largest gap of roots in 4 random runs %.3f, bound %.3f + %.3f: %s"
      % (max(gaps), hide, swap, max(gaps) <= hide + swap))
eye = np.eye(2 * size)
mirror = lambda w: eye - 2 * np.outer(w, w) / (w @ w)
a = late_gap(size, eye[0], lambda r, y: mirror(eye[0] - (eye[r] + eye[size + r]) / sqrt(2)))  # the second query reads the entry of r
print("  control, the string is shown before the second query: gap %.3f: %s" % (a, a <= hide + swap))
a = late_gap(size, np.concatenate([sqrt(1 / 8) * eye[0, :size], sqrt(7 / 8 / size) * np.ones(size)]), None)
print("  one aimed query before and none after: gap %.3f, bound %.3f: %s; control, half the weight, bound %.3f: %s"
      % (a, swap, a <= swap, swap / sqrt(2), a <= swap / sqrt(2)))


def lock_toy(mode):
    """K in F_3^2, two attempts with false claims. The best chance of any program to name a point (attempt, seed)."""
    p, seen, count = 3, defaultdict(Counter), 0
    gaps = {"true claim": ((0, 0), (1, 2))}.get(mode, ((1, 0), (2, 0)))
    for k0, k1, g0, g1 in itertools.product(range(p), repeat=4):
        view = tuple((g + k0 * a + k1 * b) % p for g, (a, b) in zip((g0, g1), gaps))
        view += {"key shown": (k0, k1), "one seed shown": (g0,)}.get(mode, ())
        count += 1
        for name, g in ((0, g0), (1, g1)):
            if not (mode == "one seed shown" and name == 0):
                seen[view][(name, g)] += 1
    return Fraction(sum(max(v.values()) for v in seen.values()), count)


print("\nToy for Lemma 3, field of 3")
print("  as in the lemma:", lock_toy("lemma"))
for mode, what in (("true claim", "a true claim stays in the set"), ("key shown", "the key of the lock is shown"),
                   ("one seed shown", "the seed of one false claim leaves the set")):
    print("  control, %s: %s" % (what, lock_toy(mode)))

size, maps = 1024, 2000
loads = np.array([np.bincount(rs.integers(size, size=size), minlength=size) for _ in range(maps)])
print("\nToy for Lemma 2, %d random maps on %d points" % (maps, size))
print("  the share of values with L or more preimages is at most 1/L!, for L = 2 to 6:",
      all((loads >= n).mean() <= 1 / factorial(n) for n in range(2, 7)))
best = np.sort(loads, axis=1)[:, -8:].sum(axis=1).mean() / size
print("  control, a bad set of the 8 most popular values has the share %.4f, above 8/%d = %.4f and under L = %d times that"
      % (best, size, 8 / size, loads.max()))
