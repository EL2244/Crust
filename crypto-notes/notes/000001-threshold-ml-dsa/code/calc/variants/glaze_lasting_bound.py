#!/usr/bin/env python3
"""The figures of proofs/glaze-lasting-bound.md: the errors of the programs under the widening, the budget of the pick loops, what a pool holds,
and Theorem 1 term by term, with its loss, online error, level and margin at the prices of the file on margins.
Run: python3 glaze_lasting_bound.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

Q_a (Z - 1), the price of an attempt, Lambda_s and Lambda_z are read from the outputs of glaze_joined_rows.py and glaze_groups_rows.py, and the count of errors before
the widening from glaze_samplers.py, with three widths as in glaze_centred_rows.py and the direction at the figure of Table 9 of proofs/glaze.md. All other constants are those of Table 2.
The count of honest hash calls (2^30.4 for a run) is that of the file on margins. Online errors and losses are rounded up and margins down.
Each part has a control that must fail or a second count that must agree.
"""
import os
import re
import sys
from importlib import import_module
from math import ceil, comb, exp, floor, log, log2, sqrt
from pathlib import Path

import _glaze_groups as gg
import _glaze_joined as gj
import _lasting_setup as ls
import glaze_centred_rows as centred
from _glaze_narrower import Levelled, plain_map
from glaze_joined_rows import BIG, TEST, TRIALS

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
mg = import_module("_margins")

failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


ROWS = {r.no: r for r in gj.ROWS + gj.NARROWER + gg.ROWS if r.no not in (213, 226, 227)}
P, LN2, TOP = gj.P, log(2), gj.HIGH[-1]

# ---- 1. programs
env = centred.load("glaze_samplers.py", centred.MARK, (("db = 2.0 ** -87 /", "db = %r * 2.0 ** -96 /" % (3 * centred.COT)), ("s1 * 32 * (", "s1 * 48 * ("),
                   ("direction = sqrt(257) * eps / 5.99 + (257 * 0.5 / 12 + 1) / 6 * u + sqrt(257) * u", "direction = 2.0 ** -75")))


def widened(r, cell, bits=96):
    """eta_1, eta_2 and the public constant, for a cell of the radius of this width; bits: the precision of sqrt(1 + t) and of t / 2."""
    (v1, v2, _), t = r.variances, r.wide
    s1 = sqrt(v1)
    env["info"][r] = (s1, sqrt(v2), sqrt(r.omega2), r.big_b)
    dg, e1, e2, _, _ = env["errors"](r, radius=2.0 ** -64 + cell)
    unit = 2.0 ** -(bits + 1) * 1.001
    score = e1 + t * TOP * dg + 2.0 ** -81 * (1 + t / 2) + TOP ** 2 * unit
    spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 256 * 2.0 ** -(bits + 1) * TOP
    return score, e2 * (1 + t) + spot + s1 * TOP * (1 + t) * unit, 2.0 ** -81 + 257 * 17 * 2.0 ** -120 + 129 * t ** 17


print("1. programs under the widening: row | log2 eta_1; eta_2 on a regular draw (asked -65; -44) | on the widest cell (asked -61; -42) | public constant (asked -62) | control, 64 bits")
worst = [-999] * 5
for no, r in sorted({**ROWS, 213: next(x for x in gj.ROWS if x.no == 213)}.items()):
    a, b, c = widened(r, 2.0 ** -68), widened(r, 2.0 ** -59), widened(r, 2.0 ** -68, 64)
    x = [log2(y) for y in (a[0], a[1], b[0], b[1], a[2])]
    worst = [max(u, v) for u, v in zip(worst, x)]
    check(x[0] <= -65 and x[1] <= -44 and x[2] <= -61 and x[3] <= -42 and x[4] <= -62 and (log2(c[0]) > -65 and log2(c[1]) > -44) and r.omega2 > 2.0 ** -19,
          "%d | %.2f; %.2f | %.2f; %.2f | %.1f | %.1f; %.1f" % (no, *x, log2(c[0]), log2(c[1])))
moment = (2 ** 14 - 1) * sum(env["shifts"](2.0 ** -61, 2.0 ** -42))
scale = max(2.1 * 2.0 ** -126 * r.derived[1] / 2.0 ** 64 * sqrt(1 + r.wide) for r in ROWS.values())
check(moment < 2.0 ** -60 and scale < 2.0 ** -89 / 2.0 ** -10, "the largest: %.2f; %.2f | %.2f; %.2f | %.1f; on a wide cell the moment gains 2^%.1f (2^-60 asked); the scale errs by a share of 2^%.1f (room 2^-79)"
      % (*worst, log2(moment), log2(scale)))

size = max(r.big_b * TOP + r.wide * TOP ** 2 / 2 + abs(gj.constant(r.big_b, r.wide)) + 12 * 2.0 ** -14 for r in gj.ROWS + gj.NARROWER + gg.ROWS)
bits = min(126 - log2(r.derived[1] / 2.0 ** 64 * sqrt(1 + r.wide)) for r in gj.ROWS + gj.NARROWER + gg.ROWS)
check(size < 4 and 2.0 ** -57 + size * 2.0 ** -81 < 2.0 ** -56 < 2.0 ** -57 + size * 2.0 ** -57 and bits > 100,
      "score plus dither: under %.2f nat in size, so within 2^-57 + 2^-79 unit; the inverse of the scale keeps %.1f bits; control, a unit with 56 bits after the point misses 2^-56" % (size, bits))

keys = {"__file__": __file__}
exec(Path(__file__).with_name("glaze_keygen.py").read_text().split("\nif sys.argv")[0].split("\nok = True")[0], keys)


def levelled(t, n, widths, sigma0):
    """log2 of Lambda_grid by Lemma D1 at the integer variances of version 2, with the floor of 1e-12 on the series."""
    m, v, maps = n - t + 1, keys["variances"](t, n, widths), []
    for p, w in enumerate(x / 1000 for x in widths):
        x = [y[p] / 2 ** 16 / (w * w) for y in v]
        maps.append(Levelled(plain_map(w, sigma0[p], x[m - 1], [(x[g - 1], comb(m, g)) for g in range(1, m)] + [(m * y, 1) for y in x[m:]])))
    both = lambda f: 1792 * f(maps[0]) + 2048 * f(maps[1])
    return log2(min(both(lambda x: x.product), max(both(lambda x: x.series), 0) + 1e-12))


ends = [[levelled(t, n, w, s) for t, n in ((7, 10), (13, 19), (17, 25))] for w, s in (((1000, 663), (0.9995, 0.6622)), ((700, 450), (0.6993, 0.4489)))]
check(all(x <= y for a, b in zip(ends, ((-37.9, -87, -135), (-11.2, -40.9, -60.8))) for x, y in zip(a, b)) and levelled(17, 25, (1000, 663), (0.99999, 0.66299)) > -60,
      "the levelled map at the variances of version 2, 7 of 10; 13 of 19; 17 of 25: %.2f; %.2f; %.2f on (1.0, 0.663) and %.2f; %.2f; %.2f on (0.7, 0.45); control, a gap near zero fails"
      % (*ends[0], *ends[1]))

# ---- 2. pick loops
budget = lambda qa: 1.26 * 1024 * qa + 2.0 ** 47
calls = lambda qa: 2048 * (budget(qa) + qa)
u, a = 2.0 ** -37 / 5, 1024 / 0.9997
check((1.25 * u * a * 2.0 ** 72 + 154) / log(1 + u) < budget(2.0 ** 72) and (1 - 1 / gj.Q) ** 2048 > 0.9997 and 154 / LN2 > 222 and not 1.24 * 1024 > 1.25 * a,
      "2. pick loops at 2^72 attempts: 2^%.2f rounds and 2^%.2f calls in all, against 2^95 and 2^106; control, 1.24 in place of 1.26 is too small" % (log2(budget(2.0 ** 72)), log2(calls(2.0 ** 72))))

# ---- 3. what a pool holds
ones = lambda l: sum(bin(x).count("1") for x in range(l))


def slots(r, tree):
    """Slots of a block and of a group, or None if the layout is refused."""
    n, d = r.chain, 7 if r.comb == 128 else 6
    half = -(-n // 2)
    m = (ones(half) + ones(n - half) if tree else n - 2) + 1 + 4 + (11 if d == 7 else 4) + 7
    return (r.k * (n + d + m + 1) + 4, 5 * (n + d + m + 1)) if m // 2 <= n + d else None


def holds(r):
    fits = [(b, g) for x in (slots(r, 0), slots(r, 1)) if x for g in range(1, 65) for b in [(16384 - g * x[1]) // x[0]] if b >= 1]
    return max(b for b, g in fits) * r.k, max(g for b, g in fits), max(min(b, g) for b, g in fits)


print("3. a pool at 16,384 slots: row | attempts; groups; calls that can be answered, at most")
held = {no: holds(r) for no, r in ROWS.items()}
print("      " + ", ".join("%d | %d; %d; %d" % (no, *x) for no, x in sorted(held.items())))
most, c = [max(x[i] for x in held.values()) for i in range(3)], 2.0 ** 55
r13 = ROWS[142]
check(most == [342, 64, 51] and slots(r13, 1)[1] == 300 and 9 * (c + 1024) <= 2.0 ** 64 and 342 * 9 * c <= 2.0 ** 72 and 51 * 9 * c <= 2.0 ** 64 < 51 * 9 * 2 * c,
      "the largest: %d; %d; %d; at 2^55 starts of each of nine parties log2 of Q_run, Q_a, Q_s: %.1f, %.1f, %.1f; control, 2^56 starts pass the cap on Q_s; a group at a chain of 13 with the tree takes 300 slots, as printed"
      % (*most, log2(9 * c), log2(342 * 9 * c), log2(51 * 9 * c)))


sizes = {(r.t, r.n): ls.conditions(ls.Form(parties=r.n, signers=r.t, degree=256, rank=32, bits=132, **ls.LATE)) for r in ROWS.values()}
check(max(c["tie"] for c in sizes.values()) < -128.9 and max(c["iota"] for c in sizes.values()) < -13.2 and max(r.m for r in ROWS.values()) == 9,
      "a set-up, T of N | log2 of the tie; of the exponent of a store: " + ", ".join("%d of %d | %.2f; %.2f" % (*k, c["tie"], c["iota"]) for k, c in sorted(sizes.items())))


# ---- 4. the bound
def stored(name):
    z, lam, each = {}, {}, {}
    for line in open(os.path.join(HERE, name)):
        f = [x.strip() for x in line.split("|")]
        no = re.match(r"ok +(\d+)", line)
        if no and len(f) == 7 and "+-" in f[5]:
            z[int(no.group(1))] = float(f[3].split(";")[0]) + 0.0001
        if no and len(f) >= 7 and f[2].count(";") == 3 and f[3].count(";") == 3:
            lam[int(no.group(1))] = sum(map(float, f[4].split(";"))) + 0.0002
            each[int(no.group(1))] = float(f[2].split(";")[3]) + 0.005
    return z, lam, each


Z, LAM, EACH = [{**x, **y} for x, y in zip(stored("glaze_joined_rows.out"), stored("glaze_groups_rows.out"))]
ALL = {r.no: r for r in gj.ROWS + gj.NARROWER + gg.ROWS if r.no not in (226, 227)}
LISTS = [(no,) for no in ALL] + [(141, 144), (142, 145), (202, 204), (203, 205), (213, 214), (221, 225)]
TRIAL = TRIALS * (2.0 ** -85 / (BIG - TEST["kept"]) + 2.0 ** -87.3)


def slope(nos):
    """Lambda'_s at 2^72 attempts less its constant, with each figure at the worst row of the list and the counts of tries."""
    r, h = ALL[nos[0]], max(ALL[x].honest[-1] for x in nos)
    each = max(2.0 ** max(EACH[x] for x in nos), 2.0 ** -80.8) + 2.0 ** -98
    return 2.0 ** 72 * (h * each + comb(h, 2) * r.sizes[0] * 2.0 ** -105.1 + h * TRIAL / min(ALL[x].k for x in nos))


check(max(map(slope, LISTS)) <= 0.023 and 2.0 ** -71.5 + 2 ** 11 * TRIAL <= 2.0 ** -70 and max(Z.values()) <= 0.2741 and all(abs(slope((x,)) - LAM[x]) < 0.0004 for x in ALL),
      "Lambda'_s: at most %.4f at 2^72 attempts over all rows and six lists, beside a constant of 2^%.1f; the slopes agree with the stored columns; Q_a (Z - 1) at most %.4f"
      % (max(map(slope, LISTS)), log2(2.0 ** -71.5 + 2 ** 11 * TRIAL), max(Z.values()) - 0.0001))
# row: instance of the key, its last factor in nats, and Q_a (Z' - Z) as glaze_tossed_sizes.py and glaze_groups_prices.py print it
KEY = {141: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89, 0.0015), 142: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89, 0.0013),
       143: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89, 0.0012), 145: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89, 0.0004),
       147: ("mlwe-glaze87-late", 2.0 ** -14 + 2.0 ** -89, 0.0008), 211: ("mlwe-glaze", 2.0 ** -22.3, 0.0016),
       221: ("mlwe-glaze87-levelled", 2.0 ** -14 + 2.0 ** -15 + 2.0 ** -60.8, 0.0012)}


def entry(no, toss, rs, ns, starts=None, full=False):
    """Theorem 1 as an entry of the file on margins, for one run of key generation. rs, ns: log2 of set-ups and stores. starts: log2 of the count of starts, or the caps. full: at the caps, the most groups that the row's layout holds, in place of two."""
    r, (inst, end, zt) = ROWS[no], KEY[no]
    m, h, n, t = r.m, r.honest[-1], r.n, r.t
    th = (1 + 2.0 ** -11) ** 31
    phi = min(1 + m * 2 ** rs * (th ** (t - 1) - 1), (m * 2 ** rs) ** (1 / 11) * (1 + th ** 11) ** ((t - 1) / 11))
    if starts is None:
        counts, groups, order = dict(Qe=64, Qa=72, Qs=64), log2(held[no][1]) if full else 1, 5975
    else:
        run = log2(m * (2 ** starts + 2 ** rs))
        counts, groups, order = dict(Qe=run, Qa=log2(m * held[no][0]) + starts, Qs=log2(m * held[no][2]) + starts), log2(held[no][1]), 2 ** 14
    lp, q = log2(P), 132 - 1e-9
    num = dict(m=m, h=h, N=n, T=t, Tp=r.signers, Kb=r.k, Rs=rs, ns=ns, toss=toss, phi=phi, z=Z[no] + toss * zt, ls=slope((no,)), end=end, al=order, ng=groups, lp=lp, q=q,
               tau=3 if r.comb == 128 else 8, io=-13.2, tie=-128.9, er=-246, eA=-218, grp=int(no < 200))
    let = {"pw": "(1 - 1/al)*(1 - 2**-14)", "ps": "1 - 2**-14",
           "eta": "(2**(Qe - 78) + 2**(Qe - 75.78) + 2**(ns + io) + 2**(Rs - 82))/ln(2)",
           "smp": "(ls*2**(Qa - 72) + 2**-70)/ln(2)",
           "F": "ps*(z*2**(Qa - 72) + (2*Tp + 2)*2**(Qa - 108.99) + 2**Qs*(0.51*al*2**-81 + tau*h*2**-77) + end)/ln(2)",
           "chk": "phi*2**(-2*q) if toss else m*phi*2**-219.4",
           "per": "log2(2**eta*(2**-192.6 + 2**-214.5 + chk + (h + 1)*2**-256 + 2**-254 + 2**-509) + 1.001*(2**Rs*5*m*N*2**-216 + 2**(1 - 5*lp) + 2**-253)"
                  " + 2**er + 2**-255 + (binom(m, 2) + toss*(h + 1))*2**-256)",
           "own": "Qe + log2(2**28*(1 + 1/Kb) + 2**21 + 2**30)"}
    core = {"F": "F", "smp": "smp", "eta": "eta"}
    term = lambda i, role, loss, **k: dict(instance=i, role=role, loss=loss, **k)
    terms = [term(inst, "core", core, power="pw"), term("stmsis-%s" % r.fmt.name, "core", core, power="pw"),
             term("mlwe-glaze-lasting-late", "machinery", {"n": "ns", "eta": "eta"}),
             term("moulin-engine-rlwe", "machinery", {"n": "Rs + log2(5*m)", "eta": "eta"}), term("moulin-escrow-mlwe-38", "machinery", {"n": "Rs + log2(2*m*m)", "eta": "eta"}),
             term("moulin-escrow-mlwe-6", "machinery", {"n": "log2(32*(T - 1))"}), term("key-256", "machinery", {"n": "1 + log2(binom(m, 2))"}),
             term("mldsa-87", "machinery", {"n": "log2(m)"}), term("mlkem-1024", "machinery", {"n": "log2(m*(m - 1))"})]
    hashed = [dict(log2="Qh + per", short="one call"), dict(log2="Qh + log2(2**-255 + 2**-254)", short="key generation and calls"),
              dict(log2="2*Qh + log2(2**eta*(2**-383 + 2**-510 + 2**(-(3 if toss else 5)*q)) + 1.001*2**-510 + 2**-510 + 2**-512 + 2**-513)", short="two calls"),
              dict(log2="Qe + Qh + log2(2**-508 + 2*toss*2**(eta - 511))", short="64-byte seeds")]
    stat = [dict(log2=x) for x in (
        "Qe + log2(phi) - 131.2 + eta", "Qe + ng + log2(phi) - 3*lp + eta if toss else -999",
        "log2(1.001*m*(T - 1)) + Rs - 99", "Rs + log2(m*2**-130.7 + 1.001*(m*2**tie + 3*exp(-98) + m*N*2**-158))",
        "2*Qe - 256", "Qe + log2(2**-249 + 2**-200 + 2**(eta - 199.9))",
        "eta + log2(2**eA + 2**Qa*(2**(-4*lp) + Tp*2**-169.9 + h*2**-209) + 2**-590)",
        "eta + smp + ps*(Qa + log2(h*2**-165 + 2**-190 + toss*((T - 1)*2**-202.9 + 2**-174.5 + 2**-400)))",
        "eta + smp + F + pw*log2(2**-221 + 2**-165)", "own + per", "own + log2(2**-255 + 2**-254)", "-200 if grp else -999", "log2(m*(m - 1)*2**-174 + N**3*2**-256)")]
    return dict(id="here", notion="weak", strong=False, model="ROM", setting=num, counts=counts, online=["Qe", "Qa", "Qs"], let=let, terms=terms, hash=hashed, stat=stat,
                fixed_work=[term(inst, "core", core, work="log2(2048*(1.26*1024*2**Qa + 2**47 + 2**Qa))")])


FILES = [os.path.join(HERE, "..", "margins", "_data", x + ".json") for x in ("yardstick", "hidden", "rime-gyre", "short-keys", "aggregates-seeds", "explored", "further")]
instances, designs = mg.load(FILES)
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}


def figures(d):
    e, x = pricers["gates"].env(d, None, {}), mg.row(d, pricers, parts=False)
    loss = e["F"] + e["smp"] + e["eta"] + 192 * (1 - e["pw"])
    return e["per"], x["gates"]["online"], loss, x["gates"]["margin"], x["core"]["margin"], x["rough"]["margin"], x["gates"]["binds"], x["gates"]["plateau"]


def plateau(d, work):
    return mg.row(dict(d, fixed_work=[dict(d["fixed_work"][0], work=work)]), pricers, parts=False)["gates"]["plateau"]


up, down = lambda x, k: ceil(x * 10 ** k - 1e-9) / 10 ** k, lambda x: floor(x * 10 + 1e-9) / 10
show = lambda x: "%.2f; %.1f | %.2f | %+.1f, %+.1f, %+.1f (%+.2f, %+.2f, %+.2f) | %s" % (up(x[0], 2), up(x[1], 1), up(x[2], 2), *map(down, x[3:6]), *x[3:6], x[6])
print("4. Theorem 1 at the caps, one run of key generation: row, proof, log2 of set-ups and stores | log2: per hash call; online, two groups a run | loss on the core, bits"
      " | margin: gates, Core, Rough | binds in gates | online with the most groups of the row | plateau: calls; calls under a cap for each loop")
seen = {}
for no in KEY:
    for toss in (0, 1):
        for rs in (0, 10):
            d = entry(no, toss, rs, rs)
            seen[no, toss, rs] = x = figures(d)
            print("      %d, %s, %d | %s | %.1f at %d | %.1f; %.1f" % (no, ("plain", "tossed")[toss], rs, show(x), up(figures(entry(no, toss, rs, rs, full=True))[1], 1), held[no][1],
                                                                        up(x[7], 1), up(plateau(d, "Qa + 34"), 1)))
printed = {(142, 0, 0): (5.4, -65), (211, 0, 0): (0.3, -66)}
check(all(abs(seen[k][3] - a) < 0.06 and b - 1 < seen[k][1] <= b for k, (a, b) in printed.items()),
      "control: the margins +5.4 and +0.3 and the online errors 2^-65 and 2^-66 that the file on margins prints for rows 142 and 211 are met")
print("5. The same under a count of starts, with the layout of the row filled (part 3) and the order 2^14: row, proof, log2 of starts, log2 of set-ups and stores | per hash call; online | loss | margins | binds")
for no in (142, 147, 211):
    for toss in (0, 1):
        for starts, rs in ((32, 0), (32, 10), (55, 0)):
            print("      %d, %s, %d, %d | %s" % (no, ("plain", "tossed")[toss], starts, rs, show(figures(entry(no, toss, rs, rs, starts)))))
low = entry(142, 0, 0, 0)
low["let"] = dict(low["let"], per="-180")
check(figures(low)[3] < -5, "control: proofs at 2^-180 per call put row 142 at %+.1f bits" % figures(low)[3])
more = lambda no: {212: 0.0088, 213: 0.0289}.get(no, 0.0028)


def lost(nos):
    """The loss on the core with one store, under the tossed proof, at the worst row of the list."""
    r, h = ALL[nos[0]], max(ALL[x].honest[-1] for x in nos)
    nats = max(Z[x] for x in nos) + max(map(more, nos)) + slope(nos) + 2.0 ** -11.2 + 2.0 ** -14 + 2.0 ** 64 * (0.51 * 5975 * 2.0 ** -81 + (3 if r.comb == 128 else 8) * h * 2.0 ** -77)
    return nats / LN2 + 192 * (1 / 5975 + 2.0 ** -14) + log2(1.0005)


top = max(lost(x) for x in LISTS if 213 not in x)
check(len(ROWS) == 24 and top < 0.51 < lost((213, 214)) < 0.54, "24 rows and five lists without row 213, either proof, one store: the loss on the core stays under %.3f bit; the list of 213 and 214 loses %.3f" % (top, lost((213, 214))))
print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
sys.exit(1 if failed else 0)
