"""Glaze's coins on the engine over modules: layouts, caps, stream numbers, the bound's small terms, bytes and prices (proofs/glaze-modules.md).

Run: python3 glaze_modules.py              prints the tables and checks
     python3 glaze_modules.py --controls   adds a ciphertext to each group and to the empty pool, three pairs to the base group and nine ciphertexts
                                           to Moulin's block, doubles a term of a run, shortens the stride of rows, gives long pools the constants of
                                           short ones, lengthens each shift by a tenth, stops the count after one pass and takes an assumed profile
                                           for the pass of a centred row; each check must then fail
Layouts follow specs/glaze.md, section 7. Bytes of a session are those of moulin/costs.py and moulin/engine_modules.py, field by field. A short
pool keeps the caps of Theorem M (176 ciphertexts, 192 pairs) and a long pool those of Theorem C' (648 and 728), whose constants fit() tests
again. The check on streams reads the caps and the stride of rows, and lists no names. Prices take the model of Glaze under a cap
(_capped_joint_glaze.py) with the bytes of a proof and a response from Table 2 of the specification, level with a stock key in gates, in eight
rounds or fewer after the message with spare commitments ready, at the cheapest pool of each form. They are good to about 5%. A centred row takes the measured pass (_centred.py).
Keys take Glaze's widths, or the hard pair that sends least. A cap is a number of signatures, and A stands for a proof that covers 2^44 attempts.
The time to commit a block is the row commit-ms at security 192 in benchmarks/rows/glaze.jsonl.
"""
import json
import sys
from fractions import Fraction
from functools import lru_cache
from importlib import import_module
from math import ceil, comb, exp, hypot, log, log2, sqrt
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

import _capped_joint_glaze as GL
import _centred as CE
import capped_joint as CJ
from _rime_capped import a1_of

HERE, CONTROLS = Path(__file__).resolve().parent, "--controls" in sys.argv
sys.path.append(str(HERE.parent / "moulin"))
costs, engine_modules = import_module("costs"), import_module("engine_modules")
own_checks, EF = import_module("engine_layouts").own_checks, import_module("engine_figures")

q, LN2, SLOTS, checks = 8380417, log(2), 16384, []
P, STRETCH = 240 * q * 8192 + 1, 1.1 if CONTROLS else 1.0
CAPS = {"ring": (176, 192), "short": (176, 192), "long": (648, 728), "long ring": (656, 728)}
KINDS = {"one": (2, [(0, 0), (0, 1)]), "pair": (2, [(0, 0), (1, 1), (0, 1)]),
         "base": (4, [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)] + CONTROLS * [(0, 3), (1, 3), (3, 3)]),
         "five": (6, [(0, 0)] + [(0, j) for j in range(1, 6)]), "stack": (6, [(l, 3 + g) for g in range(3) for l in range(3)])}


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name, flush=True)


def layout(attempts, n):
    """Ciphertexts and pairs of a pool."""
    units = {"one": n - 1, "pair": 1, "base": 1, "five": 3, "stack": 2}
    groups = {k: -(-u * attempts // SLOTS) for k, u in units.items()}
    return sum(g * (KINDS[k][0] + CONTROLS) for k, g in groups.items()), sum(g * len(KINDS[k][1]) for k, g in groups.items())


@lru_cache(None)
def most(n, form):
    lo, hi = 1, 16 * SLOTS
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if all(a <= b for a, b in zip(layout(mid, n), CAPS[form])) else (lo, mid - 1)
    return lo


def norm(kind):
    size, pairs = KINDS[kind]
    b = np.zeros((size, size))
    for x, y in pairs:
        b[x, y] = b[y, x] = 2 if x == y else 1
    return np.linalg.norm(b, 2), (b @ b).sum(axis=1).max()


def fields(t, shape, squares, form):
    costs.EXPECTED["pool"] = shape
    out = list((costs.engine if "ring" in form else engine_modules.engine)(t, "pool", squares))
    if form == "long":  # the projection of the phases takes 68 bits
        out[2] = costs.add(out[2], (32, 32))
    return out


def session(t, attempts, n, form):
    """Bytes sent and received for one pool: the engine, the program's openings, and steps 1 to 7 of the pool."""
    c = costs.HASHED
    up, key, products, first, response = fields(t, layout(attempts, n), (n + 7) * attempts, form)
    return costs.add(costs.listed(t, 2 * costs.NONCE + 3 * c["toss"]), up, costs.echo(t, c["opening"]), key, products, costs.summed((n + 18) * attempts),
                     costs.final_check(t, c, first, response), (370 + 24 * attempts, 36 + 372 * t + 24 * attempts))


@lru_cache(None)
def coin(form, t, n, block):
    """kB sent and received for one attempt, kB of a proof with its leaf and two paths, and the pool; failed sessions are made again."""
    if form == "model":  # the count of rime_capped_costs.py on the ring: pools of 10,000 and a proof of 56 kB
        return (815 + 49.7 * n) / 1e3 + .214, .95 * ((815 + 49.7 * n) / 1e3 + .214), 56.0, 10000
    top, out = min(most(n, form), 65535 * block), []
    for size in {top} | {k * SLOTS // u for u in (n - 1, 1, 3, 2) for k in range(1, top * u // SLOTS + 1)}:
        size -= size % min(block, size)
        if top // 3 <= size <= top:
            own = 1 - (1 - 4.10e-4)**t if form == "long ring" else max(own_checks(t), 2e-4 * t)  # Table 4 of proofs/block-sessions.md
            keep = (1 - own) * (1 - (n + 7) * size / P)
            s, r = session(t, size, n, form)
            out.append((s / size / keep / 1e3, r / size / keep / 1e3, 56.298 + .128 * ceil(log2(size + size / block)), size))
    return min(out)


def fit(rows, pairs, norm, ym, pb, bits, m_l, normals, iota):
    """The conditions of Theorems M and C' that read the caps, the norm or the four constants; the names of those that fail."""
    F, two, weights, width, sm = mp.mpf, mp.mpf(2), EF.weights, EF.width, EF.sm
    chain = lambda m, last=0: weights(m) + ([int(Fraction(last) * weights(m)[-1])] if last else [])
    e, c, D, bdi, s, norm, ym = EF.constants(), engine_modules.module_constants(), 256, 22 * 182, F("4.2"), F(norm), chain(*ym)
    p, n = e["p"], e["n"]
    q1, s2 = F(p[0] * p[1] * p[2] * p[3]), (F("7.66111") * P)**2 + F(p[0])**2 / 12
    ln, bph, lin = 128 * mp.sqrt(pb) / 5, mp.sqrt(F("1.01596") * rows * n * s2), mp.sqrt(rows * n) * P / 2
    lr, tail = ln + bph, lambda k, d: mp.e**(-k * (d - mp.log(1 + d)) / 2)
    od, tt, r = norm / 2 * bdi * bph**2, norm / 2 * bdi * ln**2 + lin * ln, norm * bdi * lr
    sums = [sum(x * x for x in ym[:i]) for i in range(1, len(ym) + 1)]
    prec = lambda op2, w: op2 * P**2 / (width(w)**2 - F("6.25"))
    size = dict(sk=64 * D, wk=128 * D, e6=2752 * D)
    rest = 8 * (8 * 128 * D + 8 * 129 * D)
    g = {1: rows * n, 2: size["sk"] + rest, 3: 45056, 4: 2 * (n + 128 * 78), 5: size["wk"] + size["e6"]}
    masks, cnt = 8256 * D + g[3] + g[4] + g[5], lambda law: len(engine_modules.chain(law))
    ch = [(rows * n, 17), (pairs * n, 45), (256, len(ym)), (256, 6), (24, 51), (masks, 3), (16 * 256, cnt(c["ym"]["block"]))]
    ch += [(256, cnt(c["ym"][k])) for k in ("sk", "wk", "e6")] + [(2080 * D, cnt(c[k])) for k in ("kd", "kd2", "drl", "drf")]
    i_s = (g[2] + g[3] + g[4] + g[5]) * two**F("-100.48") + sum(a * b for a, b in ch) * two**F("-104.04") + sum(a * (b - 1) for a, b in ch) * two**F("-104.62")
    pr = {k: F(v) for k, v in c["prec"].items()}

    def fac(count, sigma, spent):
        s0 = 1 / mp.sqrt(sigma**-2 + spent)
        sf = mp.sqrt(s0**2 - F("3.2")**2)
        return count * mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(F("3.2") * sf / s0))))

    rws = 256 * 21 + pairs * n + 24 + 4 * 2080 * D + masks
    i_h = (fac(g[1], width(chain(16, 3)) / P, F("0.0363")) + fac(size["sk"], s, 4 * pr["key"] + pr["sk"] + pr["answer"]) + fac(rest, s, 2 * pr["key"] + pr["block"] + pr["answer"])
           + fac(g[3], s, F("0.0039")) + fac(g[4], s, pr["answer"]) + fac(g[5], s, F("0.0026") + pr["answer"]) + rws * mp.log(1 + sm(F("2.5"))))
    finite = 3 * sum(g.values()) + 2 * rws + 3 * g[1] + 6 * size["sk"] + 4 * rest + 2 * g[3] + g[4] + 2 * g[5]
    own = 24 * F(m_l) / e["hL"] + (64 * D * c["m_square"] + 2016 * D * c["m_cross"]) / F(c["hlk"]) + 2080 * D * c["m_noise"] / F(c["hfk"])
    tests = {"tail": (tail(rows * n, F("0.01596")) + 8 * F("0.096")**2048 + 17 * tail(16384, F("0.3")), two**-261), "od": (od, m_l), "lanes": (tt + 128 * e["bL"], q1 / 2),
             "lengths": (max(4 * ln, 2 * lr), q1), "growth": (mp.sqrt(max(F(b) / a for a, b in zip(sums, sums[1:]))), (7 + mp.sqrt(45)) / 2),
             "digits": (lin / r, two**F("-30.8")), "squares": (21 + 3 * (1 + lin / r)**2, F("24.03")), "ym1": (prec(256 * rows * n, ym), F("0.0324")),
             "pm": (prec(2 * D * lr**2, chain(45)), F("0.0035")), "lg": (prec(F("24.03") * r**2, chain(51)), F("0.0004")), "iota": (i_s + i_h, two**F(iota)),
             "normals": ((rows + pairs) * n, two**normals + 1), "draws": (finite, two**27), "Lemma 10": ((17 * finite + 4 * two**F("27.7")) * two**-400, two**-300),
             "E2": (mp.gammainc(128, pb / (width(ym)**2 + rows * n * s2 / 2) / 2, mp.inf, regularized=True), two**-39), "pr1": (mp.sqrt(pb), two**(bits - 1) + 1),
             "E7": (128 * od + 155 * sum(chain(51)) + lin * bph + P, e["bL"] - e["hL"] + m_l), "own checks": (own, F("2e-4")), "committed": (128 * 155 * sum(ym), q1 / 2),
             "decode": ((128 * 155 * sum(chain(45)) + D * (128 * (155 * sum(chain(16, 3)) + p[0]))**2) / q1, two**-12)}
    return [k for k, (a, b) in tests.items() if not a < b], [float(mp.log(x, 2)) for x in (od, tt, tt + 128 * e["bL"], i_s + i_h, finite)]


count = lambda lq, used, div: 72 if lq == 64 else 44 if lq == "A" else lq + log2(used * div)
settled = lambda gap, i: abs(gap) < .02 or (i > 3 and gap < 0)  # gap: log2 of the attempts of a row over those that its level covers
pz = lambda s: 1 - 2 * ndtr(-524092 / s)
fitted = lambda s1, h, hw: float(ndtr(GL.cen((h, hw)))) * pz(s1)**1024 * pz(hypot(.97 * s1, 34000))**256
passes = lambda centred, s1, h, hw: GL.p_hint(h) * pz(s1)**1280 if not centred else fitted(s1, h, hw) if CONTROLS else float(CE.hints(h, hw) * CE.box(s1))
OWN, BEST = ((7.2, 1.475),), tuple((a1_of(x), x) for x in (1.475, 1.55, 1.62, 1.7))  # the widths of Glaze's key; hard pairs at the same level


@lru_cache(None)
def candidates(T, N, centred, bits, pairs):
    n2, nr, kw, c = (1.0 if T == N else CJ.rest(T, N, T)) * STRETCH**2, N * comb(N - 1, T - 1), 1 + .0315 * (.28 / LN2 + .3 - .6), []
    spread = lambda load: load * load / 5 + (1 - load)**2 / 6
    for b in bits:
        rd = (q / 2**b)**2 / 12
        for s1 in range(95000, 150001, 2500):
            for h in (range(23000, 33001, 500) if centred else range(20000, 27001, 250)):
                for hw in ((30000, 40000, 50000, 60000) if centred else (h,)):
                    V, Vw = h * h / T - rd, hw * hw / T - rd
                    if V <= 2 * GL.OM**2:
                        continue
                    om, pf = max(GL.OM**2 / V, 32 * 1183**2 * T / s1**2), passes(centred, s1, h, hw)
                    if pf > .3 and om < .8:
                        b2 = (1e9,)
                        for a1, a2 in pairs:
                            u1, u2 = 1280 * T * (a1 * kw / s1)**2, 256 * (a2 * kw)**2 * (5 / V + 1 / Vw)
                            load = u1 / (u1 + u2)
                            cp = GL.cap(nr) if pairs == OWN else 1 + (GL.cap(nr) - 1) * (spread(load) / spread(.38))**.57  # the cap was fitted at the load of OWN
                            b2 = min(b2, (49 * n2 * CE.raised(cp, load, V / Vw) * (u1 + u2), a2))
                        c.append((sqrt(max(b2[0] * GL.ETA / (1 - om), b2[0] + .016**2)), pf, .192 * b, (s1, h, hw, b, b2[1])))
    return c


def priced(T, N, form, pf, cm, L, ks, n):
    p, resp = exp(-L) * (1 - exp(-GL.W)), (3.2 if T == N else 3.7) if form == "model" else 3.68
    K = max(1, round(ks / p))
    Pb = 1 - (1 - p)**K
    att, (up, down, proof, _) = K / Pb / pf, coin(form, T, n, K)
    return att * (cm + .01 + up) + (proof + resp) / pf + .2 / Pb / pf, (2 / Pb + 2) / pf, att, att * (cm + down + .006 * T) + proof * (T - 1) / pf, K


def glaze(T, N, lq, centred, form, lim=8.05, bits=(10, 11), pairs=OWN):
    """kB sent, rounds, attempts sent, kB received, attempts in a block, B, the level, the chain, the gap of the count and the widths."""
    f, div = T - 1, N - T + 1
    price = lambda B, pf, cm, L, ks, n: priced(T, N, form, pf, cm, L, ks, n)
    k0, best = sqrt(2 * LN2 * count(lq, 64, 1)) - .8, None
    ok = lambda xs: min((y for y in xs if y[1] <= lim), default=(1e9, 0, 1, 0, 1))
    c = sorted(candidates(T, N, centred, bits, pairs), key=lambda x: ok(price(*x[:3], k0 * x[0] * sqrt(T) + T * x[0]**2 / 2 + .1, k, 14) for k in (.3, .5, .8, 1.2, 2, 3))[0])
    for B, pf, cm, shape in (c[0], c[4], c[12]):
        lqa = count(lq, 64, div)
        for i in range(1 if CONTROLS else 12):
            L = brentq(lambda L: GL.clip_mass(T, B, L, (32, 2), GL.TOL, f) + lqa * LN2 - log(.25), .3 * sqrt(T) * B, 30 * sqrt(T) * B, xtol=2e-3)
            n = GL.levels(B * sqrt(T), L, lqa, .03) + 1
            p = ok(price(B, pf, cm, L, k / 10, n) for k in range(1, 41))
            gap = count(lq, p[2], div) - lqa
            if settled(gap, i):
                break
            lqa += gap
        if best is None or p[0] < best[0]:
            best = p + (B, L, n, gap, shape)
    return best


near = lambda a, b, t: all(abs(x / y - 1) < t for x, y in zip(a, b))
show = lambda v: "%.3g" % v if v < 1000 else "%d" % float("%.3g" % v)
print("norm of B and largest row of B^2, by kind: " + ", ".join("%s %.3f, %d" % ((k,) + norm(k)) for k in KINDS))
check("the norm of each layout is under 4.2, and each row of B^2 is at most 19", max(norm(k)[0] for k in KINDS) < 4.2 and max(norm(k)[1] for k in KINDS) <= 19)
print("chain: one full layout; most attempts in a short pool; in a long pool, with its ciphertexts and pairs")
for n in (10, 12, 13, 14, 16, 19, 21, 22, 25):
    print("  %d: %d, %d; %d; %d, %d, %d" % (n, *layout(SLOTS, n), most(n, "short"), most(n, "long"), *layout(most(n, "long"), n)))
check("short pools return 43,690, 40,960 and 32,768 attempts at chains 12, 13 and 22", [most(n, "short") for n in (12, 13, 22)] == [43690, 40960, 32768])
check("eight full layouts fit a long pool at each chain up to 22, and no long pool has 2^18 attempts",
      all(8 * SLOTS <= most(n, "long") < 2**18 for n in range(4, 23)))
stride, used = (32 if CONTROLS else 128), [0] * 65536
for i in range(128):
    for row in range(128):
        used[stride * i + row] += 1
top = (64 * CAPS["long"][0] - 1, 4 * CAPS["long"][1] - 1, 128 * 128 - 1)
check("stream numbers reach %d for samples, %d for Gaussian vectors and %d for rows of V, and no row serves two parties" % top, max(top) < 65536 and max(used) == 1)
SHORT, LONG = ((21, 4), 17 * 2**127, 67, 2**132, 24), ((22, "3/5"), 2**133, 68, 2**134, 26)
fits = [fit(176, 192, 5, *SHORT, "-75.19"), fit(648, 728, "5.6", *(SHORT if CONTROLS else LONG), "-73.7"), fit(648, 728, "5.6", *SHORT, "-73.7")]
print("long pools: od 2^%.2f, tt 2^%.2f, lanes 2^%.2f, the two iota 2^%.3f, finite draws 2^%.2f (Table 4 on blocks: 133.44, 155.81, 162.27, -73.71, 26.98)" % tuple(fits[1][1]))
check("20 conditions hold for short and for long pools, and the long caps under the short constants fail: " + ", ".join(fits[2][0]), not fits[0][0] and not fits[1][0] and fits[2][0])
fixed = {x: costs.add(*fields(17, (int(CONTROLS), 0), 0, x)) for x in ("ring", "short", "long")}
check("fixed fields: %d B on the ring and %d on modules (printed 2,141,824 and 60,244,352)" % (fixed["ring"][0], fixed["short"][0]), (fixed["ring"][0], fixed["short"][0]) == (2141824, 60244352))
one = [(b - a) / 16380 for a, b in zip(session(8, 16380, 13, "ring"), session(8, 32760, 13, "ring"))]
bare = [x - 24 for x in one]  # the rows of benchmarks/rows/glaze-engine.jsonl leave out the 24 bytes of links
check("an attempt at 8 of 8 and chain 13 sends %.0f B and receives %.0f, or %.0f and %.0f with no links (measured with no links 1,437 and 1,180)" % (*one, *bare), near(bare[:1], [1437.1], .001) and near(bare[1:], [1179.7], .02))
block = costs.add(*fields(17, (643 + 9 * CONTROLS, 725), 5805993, "long"), costs.summed(4.02e6))[0] / 1e6
check("a block of unaided Moulin at 17 signers sends %.1f MB before its last steps (printed 304.8 less 1.0)" % block, abs(block - 303.8) < .15)
add2 = lambda *xs: log2(sum(2.0**(x - max(xs)) for x in xs)) + max(xs)
run = add2(-130.3 + CONTROLS, 1 - 3 * log2(P), -185.3 + 18) + (2**(64 - 73.7)) / LN2
check("a run adds 2^%.2f, the factor is %.5f, a long entry costs 2^%.1f and the write 2^%.1f" % (run, exp(2**(64 - 73.7)), -185.3 + 18, add2(-292, 180 - 510)),
      run < -129.4 and exp(2**(64 - 73.7)) < 1.0013 and add2(-292, -330) < -291)
print("bits lost at 2^64 runs: rank 64 %.1f; rank 24 %.1f at m = 9 and %.1f at m = 127; the write %.1f at T = 17" % (64 + log2(263), 64 + log2(18), 64 + log2(254), log2(128 * 16)))
x = [glaze(8, 8, 64, 0, "model", 5.35, (10,))[0], glaze(16, 16, 64, 0, "model", 6.25, (10,))[0], glaze(9, 9, 24, 0, "model")[0], glaze(17, 17, 24, 0, "model")[0]]
check("the model returns %.0f, %.0f, %.1f and %.0f kB (printed 128 and 687; rime_capped_costs.py 80.3 and 151)" % tuple(x), near(x[:2], (128, 687), .08) and near(x[2:], (80.3, 151), .01))
ROWS = ((8, 8, 2.41, 13, .97), (7, 10, 2.79, 14, .95), (16, 16, 4.39, 19, .83), (14, 20, 5.52, 22, .67))  # Table 3 of proofs/glaze.md
rows = {form: [priced(T, N, form, pf, 1.92, L * STRETCH, 1, n)[0] for T, N, L, n, pf in ROWS] for form in ("ring", "short", "long")}
check("on the rows of the theorem the ring returns %.0f, %.0f, %.0f and %.0f kB (printed 128, 165, 687 and 2,492, the last two at levels 0.01 and 0.02 lower)" % tuple(rows["ring"]), near(rows["ring"], (128, 165, 687, 2492), .05))
CENTRED = ((17, 17, 125000, 26500, 55000, 4.038, 18), (14, 20, 130000, 28000, 50000, 4.881, 20), (17, 25, 135000, 29000, 60000, 5.930, 23))  # rows 20, 11 and 12 of specs/glaze-centred.md
x = [priced(T, N, "ring", passes(1, *w), 2.112, L, 1, n)[0] for T, N, *w, L, n in CENTRED]
check("on three centred rows of the specification the ring returns %.0f, %.0f and %.0f kB (printed 469, 1,136 and 3,725)" % tuple(x), near(x, (469, 1136, 3725), .04))
x = [min(y[0] for k in range(1, 41) for y in [priced(T, N, "long", float(CE.hints(*w[1:]) * CE.box(w[0])), 2.112, L, k / 10, n)] if y[1] <= 8.05) for T, N, *w, L, n in CENTRED] + [glaze(T, N, 64, 1, "long")[0] for T, N, *_ in CENTRED]
check("in eight rounds on long pools these rows send %.0f, %.0f and %.0f kB, and the search returns %.0f, %.0f and %.0f" % tuple(x), near(x[3:], x[:3], .05))
x = glaze(17, 25, 24, 0, "long")
check("the level of 17 of 25 at 2^24 covers the %.0f attempts of its row nine times over, within %.3f bit" % (x[2], max(x[8], 0)), x[8] < .02)
if CONTROLS:
    print("\n%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if sum(checks) == 0 else 1)
print("the same rows, 8 of 8, 7 of 10, 16 of 16 and 14 of 20, on short pools: " + ", ".join(map(show, rows["short"])) + "; on long pools: " + ", ".join(map(show, rows["long"])))
print("a coin at 17 signers, chains 11, 16, 21 and 25, kB: " + "; ".join("%s %s" % (form, ", ".join("%.2f" % coin(form, 17, n, 50)[0] for n in (11, 16, 21, 25))) for form in CAPS))
LIVES, gaps, seen = (20, 22, 24, 26, 28, 30, "A", 64), [], []
BENCH = map(json.loads, (HERE / "../../../benchmarks/rows/glaze.jsonl").read_text().splitlines())
COMMIT = next(x["value"] for x in BENCH if x["what"] == "commit-ms" and x["setting"]["security"] == 192)  # ms to commit one block
print("\nkB sent per signature at 2^20 | 2^22 | 2^24 | 2^26 | 2^28 | 2^30 | 2^44 attempts | 2^64; plain; centred")
for T, N in ((9, 9), (13, 13), (17, 17), (14, 20), (17, 25)):
    print("%d of %d" % (T, N))
    R = {}
    for form in ("long", "short", "ring", "long ring"):
        some = LIVES if form == "long" else (24, "A")
        r = R[form] = {lq: [glaze(T, N, lq, ce, form) for ce in (0, 1)] for lq in some}
        print("  %s: " % form + " | ".join("%s; %s" % (show(r[lq][0][0]), show(r[lq][1][0])) if lq in r else "-" for lq in LIVES), flush=True)
        assert all(y[8] < .02 for v in r.values() for y in v)
        if form == "long":
            seen += [(y[5], y[7]) for v in r.values() for y in v]
            print("    received: " + " | ".join(show(r[lq][0][3]) for lq in LIVES))
            print("    attempts sent, block, B, level, chain: " + " | ".join("%s, %d, %.3f, %.1f, %d" % (show(r[lq][0][2]), *r[lq][0][4:8]) for lq in LIVES))
            print("    the same, centred: " + " | ".join("%s, %d, %.3f, %.1f, %d" % (show(r[lq][1][2]), *r[lq][1][4:8]) for lq in LIVES))
            free = {lq: [glaze(T, N, lq, ce, form, pairs=BEST) for ce in (0, 1)] for lq in LIVES}
            print("    on the hard pair that sends least: " + " | ".join("%s; %s (%.3g; %.3g)" % (show(x[0]), show(y[0]), x[9][4], y[9][4]) for x, y in free.values()))
            print("    centred, on the pair (5.14, 1.70) that the estimator priced: " + " | ".join(show(glaze(T, N, lq, 1, form, pairs=((5.14, 1.7),))[0]) if lq in (24, 30, "A") else "-" for lq in LIVES))
            print("    pools in the life of a key at 2^20, plain and centred: " + ", ".join("%d" % (2**20 * y[2] * (N - T + 1) / coin(form, T, y[7], y[4])[3]) for y in r[20]))
        for lq in (24, "A") * (form != "long ring"):
            y = r[lq][0]
            size = coin(form, T, y[7], y[4])[3]
            up, down = session(T, size, y[7], form)
            print("    %s: a pool of %d attempts sends %.0f MB, receives %.0f, serves %d signatures and commits %d blocks in %d s at %.1f ms; two blocks send %.1f MB"
                  % (lq, size, up / 1e6, down / 1e6, size / y[2], size // y[4], size // y[4] * COMMIT / 1e3, COMMIT, session(T, 2 * y[4], y[7], form)[0] / 1e6))
            if (T, N, lq, form) == (17, 25, 24, "long"):
                print("    signatures that a set must make to match 1,870 kB each: %d" % (up / 1e3 / (1870 - y[0] + up / 1e3 * y[2] / size)))
    gaps += [(R["long"][lq][0][0] / R["ring"][lq][0][0], R["long"][lq][0][0] / R["long ring"][lq][0][0]) for lq in (24, "A")]
print("\nat other widths, 2^64, cells of 10 bits, 6.25 rounds or fewer: kB sent on the ring; on long ring pools; on short pools; on long pools")
for x in ((8, 8), (7, 10), (16, 16), (20, 20), (14, 20)):
    v = [glaze(*x, 64, 0, form, 6.25, (10,))[0] for form in ("ring", "long ring", "short", "long")]
    gaps.append((v[3] / v[0], v[3] / v[1]))
    print("  %d of %d: " % x + "; ".join(map(show, v)))
print("long pools over the ring, plain rows: %.2f to %.2f; over long pools on the ring: %.2f to %.2f" % (min(a for a, b in gaps), max(a for a, b in gaps), min(b for a, b in gaps), max(b for a, b in gaps)))
print("B from %.3f to %.3f, chains from %d to %d" % (min(seen)[0], max(seen)[0], min(n for b, n in seen), max(n for b, n in seen)))
print("the fixed part over a long pool, kB per attempt at chains 12, 14, 16, 19, 22: " + ", ".join("%.2f" % (fixed["long"][0] / most(n, "long") / 1e3) for n in (12, 14, 16, 19, 22))
      + "; a zero source ends a long pool with chance 2^%.2f at most up to chain 22, 2^%.2f up to 25" % tuple(max(log2((n + 7) * most(n, "long") / P) for n in range(10, m)) for m in (23, 26)))
print("\n%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
