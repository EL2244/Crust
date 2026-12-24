#!/usr/bin/env python3
"""How often honest runs end on the lasting engine key: sessions (proofs/glaze-lasting-pool.md, under Table 3), the test K2 of the classes (specs/glaze-lasting-levers.md, section 2),
the set-up on samples (specs/glaze-lasting-samples.md, section 10) and the set-up on modules (proofs/glaze-lasting-setup-modules.md, under Table 2).
Run: python3 lasting_honest_rates.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Constants come from the modules of these files. Gaussian draws, entries of matrices and sums of products are read as normal values, and residues and roundings as uniform ones.
For an m by n matrix of standard normal entries the largest singular value passes sqrt(m) + sqrt(n) + t with chance at most exp(-t^2/2) (Davidson and Szarek, Local operator theory,
random matrices and Banach spaces, 2001, Theorem II.13). K5 and K6 are in lasting_pool_rows.py. No step of a proof reads these rates. Each part has a control that must miss its bound.
"""
import re
import sys
from dataclasses import replace
from math import comb, erfc, exp, factorial, log, log2, pi, sqrt
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy import optimize, stats

import _carries_lasting as carry
import _lasting_modules as modules
import _lasting_samples as sampled
from _lasting_pool import P, ROWS, bt, wide
from lasting_pool_rows import long_noise, width
from lasting_samples_levers import CLASSES

good = True
NAMES = (("A", "A"), ("B", "B"), ("C", "C"), ("A'", "HashedA"), ("B'", "HashedB"), ("C'", "HashedC"))      # in the specification and in the crate


def check(what, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", what, flush=True)


def long_matrix(rows, columns, factor):
    """The bound on the chance that G G^T has an eigenvalue over factor * columns, in units of the variance of an entry."""
    t = sqrt(factor * columns) - sqrt(columns) - sqrt(rows)
    return exp(-t * t / 2) if t > 0 else 1.0


def residues(n, factor):
    """K1 at one party: n squares of uniform values pass factor times their mean. Saddlepoint form of Lugannani and Rice."""
    u, w = np.polynomial.legendre.leggauss(200)
    x, w = ((u + 1) / 4) ** 2, w / 2
    moment = lambda s, k: float((w * x ** k * np.exp(s * x)).sum())
    s = optimize.brentq(lambda s: moment(s, 1) / moment(s, 0) - factor / 12, 1e-6, 200)
    r = sqrt(2 * n * (s * factor / 12 - log(moment(s, 0))))
    v = s * sqrt(n * (moment(s, 2) / moment(s, 0) - (factor / 12) ** 2))
    return stats.norm.sf(r) + stats.norm.pdf(r) * (1 / v - 1 / r)


def rest_long(parties, rows, bar, draws=20000):
    """K3 at some party: the union bound, and the chance itself with its error. Entries have variance 1, and bar is beta_z.
    The total is independent of the parts less their mean. For drawn differences each party passes on an interval of the total's length, whose square is chi-squared."""
    rng, out = np.random.default_rng(parties), []
    for _ in range(draws // 2000):
        z = rng.standard_normal((2000, parties, rows))
        z -= z.mean(1, keepdims=True)
        room = (parties - 1) * bar - (z[..., 1:] ** 2).sum(2)
        most = ((z[..., 0] + np.sqrt(np.maximum(room, 0))) * (room > 0)).min(1) * parties / (parties - 1)
        out.append(stats.chi2.sf(np.maximum(most, 0) ** 2 / parties, rows))
    out = np.concatenate(out)
    return parties * stats.chi2.sf(bar, rows), out.mean(), out.std() / sqrt(draws)


def uniform_sum(parties, x):
    """The chance that a sum of uniform values on [-1, 1] passes x in size."""
    y = (parties - mp.mpf(x)) / 2
    return 0.0 if y <= 0 else float(2 * sum((-1) ** k * comb(parties, k) * (y - k) ** parties for k in range(int(y) + 1)) / factorial(parties))


def session(form, s):
    """The tests other than K5 and K6, each at its worst count of slots."""
    r = ROWS[form]
    n, phase = r["slots"], float(width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12)
    row = sqrt(float(width(r["y"])) ** 2 + r["s"] ** 2 * n * phase)
    out = dict(K2=long_matrix(r["m"], n, r["gram"][0] / r["gram"][1]), bits=s * r["m"] * erfc(2.0 ** (r["zbits"] - 1) / row / sqrt(2)), C7=n / P)
    if form == "final":
        out["K1"] = s * residues(r["deg"], r["res"][0] / r["res"][1])      # one sample is the worst count
        length = sqrt(float(1 + long_noise(n, 136)) * n) * float(width(r["nz"])) + sqrt(r["res"][0] / r["res"][1] * n / 12) * 2.0 ** r["t"]
        terms = r["bdi"] * (s * length) ** 2 + sqrt(n) * P / 2 * s * length + s * P + 8 * sqrt(s) * float(width(r["lg"]))      # all but the interval values, the masks at 8 deviations
        out["K7"] = r["lanes"] * r["digits"] * (uniform_sum(s, wide(s) - terms / r["hL"]) + erfc(8 / sqrt(2)))
    else:
        out["K9"] = s * r["lanes"] * r["groups"] * erfc(r["bW"] * sqrt(s - 1) / sqrt(float(width(r["Y"])) ** 2 + n * P ** 2 / 12 * phase) / sqrt(2))
    return out, r["b1"] / row ** 2


def decode(form, s, more):
    """A false Decode on 16,384 slots, by the count of _carries_lasting.py, with this many further bits."""
    dev, h, (y, f) = float(carry.spread(form, s)) / s, P / 2 ** (bt(s) + more), carry.irwin(s)
    return 16384 * float(f.dot([erfc((0.5 - h * (v - s / 2)) / (dev * sqrt(2))) for v in y])) / 1024


def differences(c, parties):
    """The set-up on samples: some difference passes its bits, by depth of the tree, over all ordered pairs."""
    count = parties * (parties - 1) * c["columns"] * c["rank"] * c["deg"]
    return [count * float(mp.erfc(2 ** (c["diff"] - 1) / mp.sqrt(2 * (2 ** d * width(c["leaf"]) ** 2 + width(c["s"]) ** 2)))) for d in c["trees"]]


def too_long(bar, mask, parts):
    """256 projections pass the squared length bar. Given the list, an entry has the variance mask + half of its squared length, which is mixed over its widest part (count, variance)."""
    (count, var), rest = parts[0], sum(a * b for a, b in parts[1:])
    x = np.linspace(max(0, count - 12 * sqrt(2 * count)), count + 14 * sqrt(2 * count) + 150, 4001)
    w = stats.chi2.pdf(x, count)
    return float((w * stats.chi2.sf(bar / (mask + (x * var + rest) / 2), 256)).sum() / w.sum())


def projections(f):
    """The set-up on modules: G1 on its eight blocks, and the own tests and G2 over all parties and pairs."""
    W, D, s, n = modules.width, modules.DEG, f.sizes, f.parties
    blocks = (s[0], s[1], D, f.aux * D, s[3], f.digits, f.digits * f.aux * D, s[5])
    g1 = sum(long_matrix(256, x, 2 * modules.cap(x) / x) for x in blocks)      # entries have the variance 1/2
    summed, handed, value = W(f.noise) ** 2 + 4.0 ** f.cut / 12, W(f.pair_noise) ** 2 + 4.0 ** f.pair_cut / 12, W(f.value) ** 2
    lists = ([(s[0], f.small ** 2)], [(s[1], summed)], [(D, value), (s[2] - D, f.small ** 2)], [(s[3], handed)], [(f.digits, value), (s[4] - f.digits, f.small ** 2)], [(s[5], handed)])
    own = [too_long(b, W(y) ** 2, x) for b, y, x in zip(f.bound, f.y, lists)]
    return g1, n * (2 * own[0] + 2 * own[1] + own[4] + own[5]) + comb(n, 2) * (own[2] + own[3])      # a sum of N - 1 parts fails no more often than one part


if __name__ == "__main__":
    print("1. A session: form, signers | K3: union bound; the chance itself (one deviation) | other tests | sum, without K5 and K6")
    worst = {}
    for form in ROWS:
        for s in range(2, 33):
            other, bar = session(form, s)
            union, k3, err = rest_long(s, ROWS[form]["m"], bar)
            worst[form, s] = k3 + 3 * err + sum(other.values()), union + sum(other.values())
            if s in (2, 7, 17, 25, 32):
                print("   %s, %d | %.1e; %.1e (%.0e) | %s | %.3f%%" % (form, s, union, k3, err, ", ".join("%s %.0e" % x for x in other.items()), 100 * (k3 + sum(other.values()))))
    top = max(worst, key=lambda k: worst[k][0])
    check("the largest sum over all forms and 2 to 32 signers, with three deviations, is %.3f%% (%s, %d signers), under 0.2%%; by the union bound it is %.3f%%" % (100 * worst[top][0], *top, 100 * max(x[1] for x in worst.values())), worst[top][0] < 0.002)
    bar = session("final", 17)[1]
    low, rng = rest_long(17, 48, 0.8 * bar), np.random.default_rng(5)
    z = rng.standard_normal((40000, 17, 48))
    seen = (((z.sum(1, keepdims=True) - z) ** 2).sum(2) > 16 * 0.8 * bar).any(1).mean()
    check("control: with beta_z a fifth lower K3 fails with %.4f at 17 signers, and in %.4f of 40,000 played sessions, over 0.2%%" % (low[1], seen), abs(seen - low[1]) < 4 * sqrt(low[1] / 40000) and seen > 0.002)
    seen = (((rng.random((40000, 1024)) - 0.5) ** 2).sum(1) > 1.07 * 1024 / 12).mean()
    check("control: at the factor 1.07 K1 fails with %.4f by the formula, and in %.4f of 40,000 draws" % (residues(1024, 1.07), seen), abs(seen - residues(1024, 1.07)) < 4 * sqrt(seen / 40000))
    print("2. Decode on 16,384 slots: form | the largest chance from 5 signers on (at) | 2, 3 and 4 signers | 2 and 4 with no further bit")
    for form in ("late 256", "late 1024"):
        most, few, bare = max((decode(form, s, 0), s) for s in range(5, 33)), [decode(form, s, s != 3) for s in (2, 3, 4)], [decode(form, s, 0) for s in (2, 4)]
        check("%s | %.1e (%d) | %s | %s; control, these pass 10^-4" % (form, *most, ", ".join("%.1e" % x for x in few), ", ".join("%.1e" % x for x in bare)), max(most[0], *few) < 1e-4 < min(bare))
    room = min(0.5 - s * P / 2 ** (bt(s) + 1) - float(carry.room("final", s)) / s for s in range(2, 33))
    check("in the main form the roundings and the largest masks and phases leave %.4f of a step at least, so Decode does not err" % room, room > 0)
    print("3. K2 at the cap of a class, with 2^-25 of the bound given up: slots, rows, factor | bound | the crate's count of refused matrices")
    counted = dict(re.findall(r"^(\w+): (\d+ of \d+)$", (Path(__file__).parent / "../../glaze/lasting-levers/runs/long-matrices.txt").read_text(), re.M))
    bound = lambda c, n: long_matrix(c["m"], n, c["gram"][0] / c["gram"][1] * c["slots"] / n * (1 - 2.0 ** -25))
    for c, name in zip(CLASSES, NAMES):
        print("   %s: %d, %d, %d/20 | %.1e, and %.0e at three quarters of the cap | %s" % (name[0], c["slots"], c["m"], c["gram"][0], bound(c, c["slots"]), bound(c, c["slots"] * 3 // 4), counted[name[1]]))
    check("the largest bound is %.2f%%, under 0.4%%" % (100 * max(bound(c, c["slots"]) for c in CLASSES)), max(bound(c, c["slots"]) for c in CLASSES) < 0.004)
    tops = np.array([np.linalg.eigvalsh(g @ g.T)[-1] for g in rng.standard_normal((300, 70, 4096))]) / 4096
    rate = lambda f: (tops > f).mean()
    check("on 300 normal matrices of 70 by 4,096 the factors 1.28, 1.30 and 1.40 are passed in %.2f, %.2f and %.2f, under the bounds %.2f, %.2f and %.4f; control, the bound with no term for the rows gives %.0e at 1.25, passed in %.2f"
          % (*map(rate, (1.28, 1.3, 1.4)), *[long_matrix(70, 4096, f) for f in (1.28, 1.3, 1.4)], long_matrix(0, 4096, 1.25), rate(1.25)),
          all(rate(f) <= long_matrix(70, 4096, f) for f in (1.28, 1.3, 1.4)) and rate(1.25) > long_matrix(0, 4096, 1.25))
    print("4. The set-up on samples: some difference passes its 14 bits")
    for n in (10, 19, 25, 32):
        print("   %d parties: 2^%.1f, of which trees of depth 5 give 2^%.0f" % (n, log2(sum(differences(sampled.C, n))), log2(differences(sampled.C, n)[1])))
    check("control: at 13 bits most set-ups among 25 end, by a count of %.0f differences" % sum(differences(dict(sampled.C, diff=13), 25)), sum(differences(dict(sampled.C, diff=13), 25)) > 1)
    print("5. The set-up on modules, the worst of all 2 <= T <= N <= 32: r, k | G1 | own tests and G2 | a missed transfer | a false entry")
    high = modules.HIGH
    forms = [modules.Form(), modules.Form(key=35), modules.Form(aux=32, **high), modules.Form(key=35, aux=35, **high), modules.Form(key=35, aux=20, **dict(high, k1=4096))]
    for f in forms:
        g = max(projections(replace(f, parties=n)) for n in range(2, 33)), [modules.conditions(replace(f, parties=n, signers=t)) for n in range(2, 33) for t in range(2, n + 1)]
        both, miss, wrong = max(sum(projections(replace(f, parties=n))) for n in range(2, 33)), max(c["misfit"] for c in g[1]), max(c["wrong"] for c in g[1])
        check("%d, %d | %.1e | %.1e | %.1e | %.1e" % (f.aux, f.key, g[0][0], both - g[0][0], miss, wrong), both < 1e-3 and miss < 1e-7 and wrong < 1e-9)
    tight = replace(forms[0], parties=32, bound=tuple(b * 3 // 4 for b in forms[0].bound))
    cut, step = (modules.conditions(replace(forms[0], parties=32, signers=32, **x)) for x in (dict(hand_cut=106), dict(step=91)))
    low = 8 * long_matrix(256, 4864, (sqrt(4864) + 19) ** 2 / 4864)
    check("controls: with all bounds a quarter lower G2 fails with %.2f; with 19 for 22 in the caps the bound on G1 is %.2f; with the cut of handed products two bits higher a transfer is missed with %.0e; at half the step %.0f entries are false"
          % (min(1, projections(tight)[1]), low, cut["misfit"], step["wrong"]), min(projections(tight)[1], low) > 1e-3 and cut["misfit"] > 1e-7 and step["wrong"] > 1e-9)
    sys.exit(0 if good else 1)
