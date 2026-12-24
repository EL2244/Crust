#!/usr/bin/env python3
"""The figures of proofs/glaze-lasting-samples-bound.md: constants and identities of the two specifications on samples, what a pool holds,
and Theorem 1 term by term, with its online error, loss and margins at the prices of the file on margins.
Run: python3 glaze_lasting_samples_bound.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

Q_a (Z - 1) and the price of an attempt are read from the outputs of glaze_joined_rows.py and glaze_groups_rows.py. All other constants stand in the text.
Online errors and losses are rounded up and margins down. Each part has a control that must fail or a second count that must agree.
"""
import os
import random
import re
import sys
from importlib import import_module
from math import ceil, comb, floor, log, log2

from mpmath import cosh, exp, mp, mpf

import _glaze_groups as gg
import _glaze_joined as gj

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
mg = import_module("_margins")
mp.prec = 300
failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


ROWS = {r.no: r for r in gj.ROWS + gj.NARROWER + gg.ROWS if r.no not in (226, 227)}
P, Q, rnd = gj.P, 2 ** 132 - 10239, random.Random(1)

# ---- 1. constants and identities
sigma, ln2 = 14 * 32 * 7651, mp.log(2)
unit = mpf(2) ** 150 / (2 * sigma ** 2 * ln2)
check(sigma == 3427648 and 121 * 59 * sigma ** 2 // 100 == 838744748261826 and abs(unit - 87629727456289083434027389325180) < 1 and P * Q < 2 ** 176 and 4 * sigma < 2 ** 24,
      "1. the test of shortness: sigma = 14 * 32 * 7,651, the bound (1.1 sigma)^2 59, the factor of ex and entries of 25 bits are those of the specification")


def kept(a, b):
    """The chance of both coins, with exact exponents."""
    ex = lambda x: mpf(x) / (2 * sigma ** 2 * ln2)
    lg1, lg2 = ex(2 * b - a), 2 * ex(2 * b)
    return mpf(2) ** -max(lg1, 0) * min(1, mpf(2) ** min(max(-lg1, 0), 1) / (1 + mpf(2) ** -lg2))


signed = lambda a, b, m=2: min(1, 1 / (m * exp(-mpf(a) / (2 * sigma ** 2)) * cosh(mpf(b) / sigma ** 2)))
pairs = [(rnd.randrange(4 * sigma ** 2), rnd.randrange(3 * sigma ** 2)) for _ in range(2000)] + [(0, 0), (2 * sigma ** 2, 0)]
check(max(abs(kept(a, b) / signed(a, b) - 1) for a, b in pairs) < 2.0 ** -200 and max(abs(kept(a, b) / signed(a, b, 3) - 1) for a, b in pairs) > 0.1,
      "the two coins keep a trial with the chance of the signed test at M = 2; control, M = 3 differs")


def irreducible(low, d, p):
    """X^d - low(X) over F_p for a prime d: no root, and X^(p^d) = X."""
    def mul(a, b):
        c = [0] * (2 * d - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % p
        for i in range(2 * d - 2, d - 1, -1):
            for j, y in enumerate(low):
                c[i - d + j] = (c[i - d + j] + c[i] * y) % p
        return c[:d]

    def power(a, e):
        out = [1] + [0] * (d - 1)
        while e:
            out, a, e = (mul(out, a) if e & 1 else out), mul(a, a), e >> 1
        return out
    x = [0, 1] + [0] * (d - 2)
    y = power(x, p)
    z = y
    for _ in range(d - 1):
        z = power(z, p)
    # With d prime and distinct roots, the degrees of the factors divide d just if z = x, and y = x just if all are 1.
    return z == x and y != x


check(irreducible([4, 1], 3, Q) and irreducible([2], 5, P) and not irreducible([1], 3, Q) and not irreducible([32], 5, P),
      "X^3 - X - 4 is irreducible modulo Q and X^5 - 2 modulo P; controls, X^3 - 1 and X^5 - 32 are not")
ok = True
for _ in range(20000):
    f1, f2 = rnd.randrange(-2 ** 37, 2 ** 37), rnd.randrange(-2 ** 35, 2 ** 35)
    na, n1 = (f1 + 2 ** 15) >> 16, (16 * f1 + f2 + 2 ** 19) >> 20
    ea, nb, n0 = f1 - 2 ** 16 * na, n1 - na, 16 * f1 + f2 - 2 ** 20 * n1
    ok &= f2 == 2 ** 20 * nb + n0 - 16 * ea and -2 ** 15 <= ea < 2 ** 15 and -2 ** 19 <= n0 < 2 ** 19
    s, cb = rnd.randrange(2, 33), rnd.randrange(3, 7)
    c = rnd.randrange(s * 2 ** cb)
    ok &= (2 * c + s + 2 ** cb) >> (cb + 1) == floor(mpf(c + mpf(s) / 2) / 2 ** cb + mpf(1) / 2)
check(ok and 4 ** 10 - 1 + 3 * 450475 == 2400000, "both cuts hold on the integers of the witness, the limbs of n_a reach 2,400,000, and the carry is the rounding of the proof")

# ---- 2. rows (a nat is 6 * 2^36 / ln 2 < 2^40 units of the score)
taken = lambda r: 0 < r.derived[0] < 2 ** 7 and r.m1 < 2 ** 11 and r.derived[2] <= 45200 and 2 ** 28 <= r.slack < 2 ** 32 and abs(gj.constant(r.big_b, r.wide)) < 1
check(len(ROWS) == 25 and all(map(taken, ROWS.values())) and max(r.n1 for r in ROWS.values()) + 2 ** 15 <= 1200000 and max(r.derived[2] for r in ROWS.values()) / 7 < 2 ** 13,
      "2. all 25 rows are taken: m_0 up to %d, b up to %d, N_1 + 2^15 up to %d; an entry of kappa lies under b / 7 < 2^13"
      % (max(r.derived[0] for r in ROWS.values()), max(r.derived[2] for r in ROWS.values()), max(r.n1 for r in ROWS.values()) + 2 ** 15))
bits = lambda places, top: 20 * -(-places // 28) * top
upload, proof, setup = -(-148 * 648 // 8) + bits(99 + 648, 169) // 8 + 34, 322 + bits(577, 253) // 8 + 34, bits(8207, 169) // 8
seeds = (773 + 1 + 4 * (32 + 20 * 31), 3845 + 4 * (32 + 20 * 31), 2 + 4 * (4096 + 1 + 21 * 31), 2 + 4 * 306 + 306)
check(upload < 2 ** 16 and proof < 2 ** 16 < setup and seeds[:2] == (3382, 6453) and max(seeds[2:]) < 2 ** 15,
      "frames take at most %d bytes at Upload and %d for a proof; counters of a set-up can take %d; strings with no name: %d and %d in a session, %d in a call, %d in a block" % (upload, proof, setup, *seeds))
most_t = max(r.t for r in ROWS.values())
each = (log2(2.0 ** -24.3 + 8207 * 621 * 2.0 ** -99.7), log2(99 * 621 + 31 * 648 * 21) - 99.7, log2(557 * (20 * (most_t - 1) + 1) + 420 * (most_t - 1)) - 99.7)
iota = 9 * 2.0 ** (10 - 24.2) + 2.0 ** (64 - 80.8) + 2.0 ** (70 - 82.1)
check(each[0] <= -24.2 and each[1] <= -80.8 and each[2] <= -82.1 and iota < 0.001 and most_t == 17,
      "iota_X: 2^%.2f for a party and set-up, 2^%.2f for a run of a pool, 2^%.2f for a proof at T = 17; %.5f at the caps" % (*each, iota))

keys = 20 * 2048 * (64 * 577 + 99 + 648)
check(keys < 2 ** 31 < 2 * keys, "the abort on digits: 2^%.1f keys for a run and corrupt prover, at 64 proofs" % log2(keys))

# ---- 3. what a pool holds
ones = lambda l: sum(bin(x).count("1") for x in range(l))


def coin(r, tree, levers):
    """Sources, masks, pairs and rounds of a coin."""
    n, d = r.chain, 7 if r.comb == 128 else 6
    half = -(-n // 2)
    masks = (ones(half) + ones(n - half) if tree else n - 2) + 1 + 4 + (11 if d == 7 else 4) + 7
    pairs = half // 2 + (n - half) // 2 if tree else 2
    if levers:
        masks -= pairs + 3 + (6 if d == 7 else 3)
    return n + d, masks, pairs


def samples(r, tree, levers, b, g):
    s, m, p = coin(r, tree, levers)
    c = b * r.k
    plain = -(-((c + 5 * g) * (s + m + 1) + 4 * b) // 256)
    return max(plain, 4 * -(-(2 * c + -(-p * c // 2)) // 256)) if levers else plain


def holds(r, levers, cap):
    fits = []
    for tree in (0, 1):
        s, m, _ = coin(r, tree, levers)
        for g in range(1, 65) if m // 2 <= s else ():
            b = 0
            while 256 * samples(r, tree, levers, b + 1, g) <= cap:
                b += 1
            fits += [(b, g)] if b else []
    return (max(b for b, g in fits) * r.k, max(g for b, g in fits), max(min(b, g) for b, g in fits)) if fits else (0, 0, 0)


def placed(r, tree, b, g):
    """The slots of all sources in units, and the listed crosses, by section 3 of the specification on levers."""
    n, d, c = r.chain, 7 if r.comb == 128 else 6, b * r.k
    half, slots, crosses = -(-n // 2), [], set()
    units = [d - 3, 3] + [2 for i in range(1, n) for w in [i if i < half else i - half] if w == 1 or (tree and w % 2 == 1)]
    p = len(units) - 2
    for k in range(c):
        for u, size in enumerate(units):
            z = p * k + u - 2
            y, first = (u * c + k, 0) if u < 2 else (2 * c + z // 2, 2 * (z % 2))
            at = [4 * (y // 256) + first + a for a in range(size)]
            slots += [256 * j + y % 256 for j in at]
            crosses |= {(i, j) for i in at for j in at if i < j}
    return slots, crosses, p


ok = True
for r in ROWS.values():
    for tree in (0, 1):
        for b, g in ((1, 1), (2, 1), (5, 2), (3, 64)):
            n = samples(r, tree, 1, b, g)
            if n <= 256:
                slots, crosses, p = placed(r, tree, b, g)
                ok &= len(set(slots)) == len(slots) and max(slots) < 256 * n and n + len(crosses) <= 2.5 * n and p == coin(r, tree, 1)[2]
r142 = ROWS[142]
n142 = samples(r142, 1, 1, 5, 2)
check(ok and coin(r142, 1, 1)[1] == 24 and coin(r142, 1, 0)[1] == 39 and (n142, n142 + len(placed(r142, 1, 5, 2)[1])) == (11, 17),
      "3. the layout with crosses gives each source a slot of its own and 2.5 n products at most; row 142 has 24 masks for 39, and 11 samples and 17 products, as in the specification")
HELD = {(no, cap): holds(r, cap != 0, cap or 16384) for no, r in ROWS.items() for cap in (0, 4096, 16384, 65536)}
most = {cap: [max(HELD[no, cap][i] for no in ROWS) for i in range(3)] for cap in (0, 4096, 16384, 65536)}
c = 2.0 ** 54
check(most[0] == [342, 64, 51] and 9 * (c + 1024) <= 2.0 ** 64 and most[65536][0] * 9 * c <= 2.0 ** 72 and 64 * 9 * c <= 2.0 ** 64 < 64 * 9 * 2 * c,
      "attempts; groups; answered calls of a pool, at most: no lever %d; %d; %d, classes A %d; %d; %d, B %d; %d; %d, C %d; %d; %d; 2^54 starts of each of nine parties keep the caps; control, 2^55 do not"
      % (*most[0], *most[4096], *most[16384], *most[65536]))
print("      rows with no pool: " + ", ".join("%s %s" % (name, [no for no in ROWS if not HELD[no, cap][0]]) for name, cap in (("no lever", 0), ("A", 4096), ("B", 16384), ("C", 65536))))


# ---- 4. the bound
def stored(name):
    z, each = {}, {}
    for line in open(os.path.join(HERE, name)):
        f = [x.strip() for x in line.split("|")]
        no = re.match(r"ok +(\d+)", line)
        if no and len(f) == 7 and "+-" in f[5]:
            z[int(no.group(1))] = float(f[3].split(";")[0]) + 0.0001
        if no and len(f) >= 7 and f[2].count(";") == 3 and f[3].count(";") == 3:
            each[int(no.group(1))] = float(f[2].split(";")[3]) + 0.005
    return z, each


Z, EACH = [{**x, **y} for x, y in zip(stored("glaze_joined_rows.out"), stored("glaze_groups_rows.out"))]
TRIAL = 2 * 2.31 * (2.0 ** -88.4 + 2.0 ** -87.3)


def slope(nos):
    """Lambda'_s at 2^72 attempts less its constant, at the worst row of a list, with the trials of Lemma X11 and the counts of tries."""
    r, h = ROWS[nos[0]], max(ROWS[x].honest[-1] for x in nos)
    each = max(2.0 ** max(EACH[x] for x in nos), 2.0 ** -80.8) + 2.0 ** -98
    return 2.0 ** 72 * (h * each + comb(h, 2) * r.sizes[0] * 2.0 ** -105.1 + h * TRIAL / min(ROWS[x].k for x in nos))


LISTS = [(no,) for no in ROWS] + [(141, 144), (142, 145), (202, 204), (203, 205), (213, 214), (221, 225)]
check(max(map(slope, LISTS)) <= 0.022 and 2.0 ** -71.5 + 2 ** 11 * TRIAL <= 2.0 ** -70, "4. Lambda'_s: at most %.4f at 2^72 attempts on all lists, beside 2^%.1f" % (max(map(slope, LISTS)), log2(2.0 ** -71.5 + 2 ** 11 * TRIAL)))
KEY = {141: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89), 142: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89), 147: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89),
       211: ("mlwe-glaze", 2.0 ** -22.3 + 2.0 ** -53), 212: ("mlwe-grid65-groups", 2.0 ** -49.4 + 2.0 ** -53), 213: ("mlwe-grid65-groups", 2.0 ** -49.4 + 2.0 ** -53),
       221: ("mlwe-glaze87-levelled", 2.0 ** -14 + 2.0 ** -15 + 2.0 ** -60.8)}
FORMS = {"no lever": (0, 0, 0, 0), "A to C": (1, 0, 1, 65536), "all classes": (1, 1, 1, 65536), "dash only": (0, 1, 1, 65536)}


def entry(no, form, rs, ns, starts=None, names=None):
    """Theorem 1 as an entry of the file on margins. rs, ns, starts, names: log2 of set-ups, stores, starts of each party and numbered names on new seeds."""
    r, (inst, end), (cls, dash, lev, cap) = ROWS[no], KEY[no], FORMS[form]
    m, h, n, t = r.m, r.honest[-1], r.n, r.t
    if starts is None:
        counts, order = dict(Qe=64, Qa=72, Qs=64, Qg=70), 5975
    else:
        a, g, s = HELD[no, cap]
        counts, order = dict(Qe=log2(m * (2 ** starts + 2 ** rs)), Qa=log2(m * a) + starts, Qs=log2(m * s) + starts, Qg=log2(m * g) + starts), 2 ** 14
    num = dict(m=m, h=h, N=n, T=t, Tp=r.signers, Kb=r.k, Rs=rs, ns=ns, z=Z[no], ls=slope((no,)), end=end, al=order, lp=log2(P), q=132 - 1e-9, tau=3 if r.comb == 128 else 8,
               grp=int(no < 200), dash=dash, lev=lev, run=-128.4 if cls else -999 if dash else -131.2, K=names or 0, sec=int(names is not None))
    let = {"pw": "(1 - 1/al)*(1 - 2**-14)", "ps": "1 - 2**-14",
           "eta": "(2**(Qe - 78) + 2**(Qe - 75.78) + 2**(ns - 13.2) + 2**(Rs - 82) + m*2**(Rs - 24.2) + 2**(Qe - 80.8) + 2**(Qg - 82.1))/ln(2)",
           "smp": "(ls*2**(Qa - 72) + 2**-70)/ln(2)",
           "F": "ps*(z*2**(Qa - 72) + (2*Tp + 2)*2**(Qa - 108.99) + 2**Qs*(0.51*al*2**-81 + tau*h*2**-77) + end)/ln(2)",
           "per": "K + log2(2**eta*(2**-195.8 + 2**-214.5 + m*2**-219.4 + dash*2**-193.5 + lev*2**(-3*q) + (h + 1)*2**-256 + 2**-254 + 2**-509)"
                  " + 1.007*(2**Rs*5*m*N*2**-216 + 2**(1 - 5*lp) + 2**-253) + 2**-246 + 2**-255 + binom(m, 2)*2**-256 + sec*2**-254)",
           "own": "Qe + log2(2**28*(1 + 1/Kb) + 2**21 + 2**30)",
           "loops": "log2(2048*(1.26*1024*2**Qa + 2**47 + 2**Qa))", "dg": "Qe + log2(T - 1) + 31"}  # work in hash calls of 2^18 gates; a key counts as one call
    core = {"F": "F", "smp": "smp", "eta": "eta", "K": "K"}
    term = lambda i, role, loss, **k: dict(instance=i, role=role, loss=loss, **k)
    last, own = {"n": "ns + K", "eta": "eta"}, {"n": "Rs + log2(m) + K", "eta": "eta"}
    terms = [term(inst, "core", core, power="pw"), term("stmsis-%s" % r.fmt.name, "core", core, power="pw"),
             term("mlwe-glaze-lasting-late", "machinery", last), term("mlwe-glaze-lasting-own", "machinery", own),
             term("moulin-engine-rlwe", "machinery", {"n": "K + Rs + log2(5*m)", "eta": "eta"}), term("moulin-escrow-mlwe-38", "machinery", {"n": "K + Rs + log2(2*m*m)", "eta": "eta"}),
             term("moulin-escrow-mlwe-6", "machinery", {"n": "K + log2(32*(T - 1))"}), term("key-256", "machinery", {"n": "K + log2(2*binom(m, 2) + sec*m)"}),
             term("mldsa-87", "machinery", {"n": "K + log2(N) if sec else log2(m)"}), term("mlkem-1024", "machinery", {"n": "2*K + log2(N*(N - 1)) if sec else log2(m*(m - 1))"})]
    hashed = [dict(log2="Qh + per", short="one call"), dict(log2="Qh + log2((1 + 2**K)*2**-255 + 2**-254)", short="key generation and calls"),
              dict(log2="2*Qh + log2(2**K*(2**eta*(2**-383 + 2**-510 + 2**(-5*q) + lev*(2**(-3*q) + 2**-512)) + 1.007*2**-510) + 2**-510 + 2**-512 + 2**-513)", short="two calls"),
              dict(log2="Qe + Qh + log2(2**-508 + lev*100*2**(K + eta - 512))", short="64-byte seeds")]
    stat = [dict(log2=x) for x in (
        "K + Qe + run + eta", "K + eta + log2(2**Qe + 2**Qa) - 299",
        "K + Rs + log2(m*2**-130.7 + 1.007*(m*((T - 1)*2**-100 + 2**-104 + 2**-128.9) + 3*exp(-98) + m*N*2**-158))",
        "2*Qe - 256", "K + Qe - 249", "K + eta + log2(2**-218 + 2**Qa*(2**(-4*lp) + Tp*(2**-169.9 + 2**-405) + h*2**-209) + 2**-590)",
        "K + eta + smp + ps*(Qa + log2(h*2**-165 + 2**-190))", "K + eta + smp + F + pw*log2(2**-221 + 2**-165)",
        "own + per", "own + log2((1 + 2**K)*2**-255 + 2**-254)", "K - 200 if grp else -999", "2*K + log2(N*(N - 1)*2**-174) if sec else log2(m*(m - 1)*2**-174)", "3*K + 3*log2(N) - 256")]
    return dict(id="here", notion="weak", strong=False, model="ROM", setting=num, counts=counts, online=["Qe", "Qa", "Qs", "Qg"], let=let, terms=terms, hash=hashed, stat=stat,
                fixed_work=[term(inst, "core", core, work="log2(2**loops + 2**dg)"), term("mlwe-glaze-lasting-late", "machinery", last, work="dg"),
                            term("mlwe-glaze-lasting-own", "machinery", own, work="dg")])


FILES = [os.path.join(HERE, "..", "margins", "_data", x + ".json") for x in ("yardstick", "hidden", "rime-gyre", "short-keys", "aggregates-seeds", "explored", "further")]
instances, designs = mg.load(FILES)
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}


def figures(d):
    e, x = pricers["gates"].env(d, None, {}), mg.row(d, pricers, parts=False)
    loss = e["F"] + e["smp"] + e["eta"] + 192 * (1 - e["pw"])
    return e["per"], x["gates"]["online"], loss, x["gates"]["margin"], x["core"]["margin"], x["rough"]["margin"], x["gates"]["binds"], x["gates"]["plateau"], \
        x["core"]["binds"], x["rough"]["binds"], x["core"]["plateau"], x["rough"]["plateau"]


up, down = lambda x, k: ceil(x * 10 ** k - 1e-9) / 10 ** k, lambda x: floor(x * 10 + 1e-9) / 10
short = lambda b: b.replace("mlwe-glaze-lasting-", "").replace("hash: ", "")
show = lambda x: "%.1f; %.1f | %.2f | %+.1f, %+.1f, %+.1f (%+.2f, %+.2f, %+.2f) | %s, %s, %s | %.1f, %.1f, %.1f" % (
    up(x[0], 1), up(x[1], 1), up(x[2], 2), *map(down, x[3:6]), *x[3:6], short(x[6]), short(x[8]), short(x[9]), up(x[7], 1), up(x[10], 1), up(x[11], 1))
print("   Theorem 1 at the caps, R = 1: row, pools, log2 of set-ups; of stores | log2: per hash call; online | loss on the core | margin: gates, Core, Rough | binds | plateau")
seen = {}
for no in KEY:
    for form in FORMS:
        for rs, ns in ((0, 0), (10, 0), (10, 10)) if HELD[no, FORMS[form][3]][0] else ():
            seen[no, form, rs, ns] = x = figures(entry(no, form, rs, ns))
            print("      %d, %s, %d; %d | %s" % (no, form, rs, ns, show(x)))
x, y = seen[142, "no lever", 0, 0], seen[211, "no lever", 0, 0]
check(abs(x[3] - 5.7) < 0.06 and -68 < x[1] <= -67 and abs(y[3] - 0.3) < 0.06, "control: the margins +5.7 and +0.3 and the online error 2^-67 of the file on margins are met")
low = entry(142, "no lever", 0, 0)
low["let"] = dict(low["let"], per="-180")
check(figures(low)[3] < -5, "control: proofs at 2^-180 per call put row 142 at %+.1f bits" % figures(low)[3])
print("5. The same at 2^32 starts of each party, with full pools and the order 2^14")
for no in (142, 147, 211, 213):
    for form in FORMS:
        for rs, ns in ((0, 0), (10, 10)) if HELD[no, FORMS[form][3]][0] else ():
            print("      %d, %s, %d; %d | %s" % (no, form, rs, ns, show(figures(entry(no, form, rs, ns, 32)))))
print("6. Second committees: margins in gates for 2^K numbered names on new seeds, K = 0, 1, 3, 5, 6, 7 | largest K at the level: gates (room), Core, Rough | online at K = 5")
for no in (142, 147, 211):
    for form in ("no lever", "all classes"):
        for rs, ns in ((0, 0), (10, 0), (10, 10)):
            v = [figures(entry(no, form, rs, ns, names=k)) for k in range(8)]
            top = [max([k for k in range(8) if v[k][i] >= 0], default=-1) for i in (3, 4, 5)]
            print("      %d, %s, %d; %d | %s | %d (%+.2f), %d, %d | %.1f" % (no, form, rs, ns, ", ".join("%+.1f" % down(v[k][3]) for k in (0, 1, 3, 5, 6, 7)),
                                                                        top[0], v[max(top[0], 0)][3], top[1], top[2], up(v[5][1], 1)))
check(abs(figures(entry(142, "no lever", 0, 0, names=0))[3] - x[3]) < 0.05, "control: one name keeps the margin of part 4")
print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
sys.exit(1 if failed else 0)
