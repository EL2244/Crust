#!/usr/bin/env python3
"""Numbers in proofs/glaze-joined-quantum.md: the argument at level 228, and the terms in quantum queries.
Run: python3 glaze_wide_terms.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)
"""
from glaze_joined_rows import *

mp.mp.prec = 160
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
above = lambda x: ceil(10 * x - 1e-6) / 10
below = lambda x: math.floor(10 * x + 1e-6) / 10


def layout(entries, sent, extra, layers, q, eta, work, other, rho, points, digest):
    """Mean bytes, bytes without nodes, the most nodes, log2 of the errors and of their sum with salts and seeds, and the shape."""
    size, errors, _, shape = argument(entries, sent, extra, 17, layers, q, eta, 14, work, other, rho, points)
    fixed = ceil(size - 48 * (nodes(q, 2 ** 14) + 1) + digest - 1e-9)
    most = sum(2 * min(q, 2 ** (j - 1)) - min(q, 2 ** j) for j in range(1, 15))
    total = log2(sum(2.0 ** (min(x, 0) + 230) for x in errors + [-255, -17 * log2(P)])) - 230
    return fixed + digest * nodes(q, 2 ** 14), fixed, most, errors, total, shape


def block_at(m=82, q=26, eta=19, rho=6, points=6, work=(8, 14), digest=64, short=None):
    return layout(747 + m, 400 + m, 215 / 8 + m * 26 / 8 + 32, 2, q, eta, work, short, rho, points, digest)


key_at = lambda q=26, eta=19, rho=6, points=6, work=(8, 14), digest=64: layout(1290, 0, 0, 3, q, eta, work, None, rho, points, digest)

print("0. Control: the count returns the two layouts at level 192")
old = block_at(70, 21, 17, 5, 5, (8, 14), 48, TEST["error"]), key_at(21, 17, 5, 5, (8, 14), 48)
check([round(e, 1) for e in old[0][3][:4]] == [-203.0, -219.5, -198.5, -192.9] and round(old[1][3][3], 1) == -194.3 and (old[0][1], old[1][1], old[0][2]) == (16628, 16853, 200),
      "errors %s; %d and %d bytes without nodes; at most %d nodes" % (" ".join("%.1f" % e for e in old[0][3]), old[0][1], old[1][1], old[0][2]))

print("1. The test of shortness at level 228, (m; s; g; M) = (82; 32; 60; 7.5)")
x, env = test(82, 32, 60, 7.5, 6), centred.S[3]
one = 2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, x["sigma"] * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]
trial = 82 * one + 2.0 ** -88
dz = 2.0 ** x["clip"] / (7.5 - x["kept"]) + trial
check(x["error"] <= -230.1 and x["clip"] <= -87.7 and trial <= 2.0 ** -87.2 and 4 * x["sigma"] < 2 ** 25 and 82 * 2 ** 50 < 2 ** 58,
      "error 2^%.2f, clip 2^%.2f, %.2f trials, min-entropy of y %.0f bits, the cap of 2^12 fails at 2^%.0f; programs 2^%.2f a trial, d_z 2^%.2f, 2 M d_z / p_b 2^%.2f (2^%.2f at level 192); bound %d"
      % (x["error"], x["clip"], 7.5 / x["kept"], 82 * log2(x["sigma"] * sqrt(2 * math.pi)), 4096 * log2(1 - x["kept"] / 7.5), log2(trial), log2(dz), log2(15 * dz / x["kept"]),
         log2(13 * (2.0 ** TEST["clip"] / (6.5 - TEST["kept"]) + 2.0 ** -87.3) / TEST["kept"]), 121 * 82 * int(x["sigma"]) ** 2 // 100))
a, b = test(81, 32, 60, 7.5, 6), test(82, 32, 60, 6.5, 6)
check(a["error"] > -228 and b["clip"] > -80, "controls: 81 rows give 2^%.1f, and M = 6.5 a clip of 2^%.1f" % (a["error"], b["clip"]))

print("2. The argument at level 228: log2 of the errors (degree test, combinations, points, positions, shortness), their sum, bytes")
new = block_at(short=x["error"]), key_at()
for name, (mean, fixed, most, errors, total, shape) in zip(("a block", "the key block"), new):
    check(total <= -229.5 and shape["d0"] < 64, "%s: %d rows, %d columns, %d a layer, d_0 %d; %s; sum %.2f; %d bytes without nodes, %.0f in the mean, %d at most with %d nodes"
          % (name, shape["rows"], shape["nu"], shape["nc"], shape["d0"], " ".join("%.1f" % e for e in errors), total, fixed, mean, fixed + 64 * most, most))
OWN = -14 - lb(2 ** 14, 26)
print("      own positions 2^%.1f; a leaf under the blind column 2^%.1f; 829 of 833 places in use, %d constraints" % (OWN, -17 * log2(P), 434 + 12))
weak = [block_at(q=25, short=x["error"])[4], block_at(eta=18, short=x["error"])[4], block_at(rho=5, short=x["error"])[4], block_at(points=5, short=x["error"])[4], block_at(work=(8, 9), short=x["error"])[4]]
check(min(weak) > -228, "controls: 25 positions %.1f, 18 tests %.1f, five combinations %.1f, five points %.1f, 9 bits on the positions %.1f" % tuple(weak))

# ---- the terms
D0, LEAF = two(-512), mp.mpf(P) ** -17


def search(q, d, n, eps):
    return (rt(n * eps) + 2 * rt(d * q * eps)) ** 2


def chain(q, d, n, eps, delta):
    a = 2 * (rt(eps) + rt(4 * (q + n) * delta)) * rt(d * q) + n * rt(2 * (q + n) * delta)
    return (a + rt(n * eps + 2 * a * rt(n * eps))) ** 2


def beside(q, d, n, eps, size, delta):
    a = mp.pi * (rt(eps) + rt((2 * size + 2) * (q + n) * delta)) * rt(d * q) + 2 * rt(2) * n * rt(3 * (q + n) * delta)
    return (a + rt(3 * n * eps + 2 * a * rt(2 * n * eps))) ** 2


def terms(q, d, t=17, parties=25, n=two(104), runs=two(64), ell=two(90), wide=True, pairs=None, guess=1, core=1, made=False, deals=mp.mpf("1.03")):
    """The terms of Theorem 1 with all advantages and all terms that read no query set to zero. The last bracket keeps its factor, under 0.49 bit,
    times 'core', and the order 5,975."""
    s, u, m, k, out = q + n, d * q * two(-256), parties - t + 1, t - 1, {}
    lay, delta = (new, D0) if wide else (old, two(-384))
    err = [two(max(e)) for e in zip(lay[0][3][:4], lay[1][3])] + [two(lay[0][3][4])]
    pairs = max(1, comb(m, 2)) if pairs is None else pairs
    out["col"] = 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * s * delta
    out["x32"] = 2 * rt(u) * ((1 if made else 24) + rt(pairs) + (3 if wide else 5))
    out["x64"] = 8 * rt(d * q * n * D0) + rt(s * n * D0) + rt(s * n * LEAF) + 2 * rt(d * q * LEAF) + 3 * rt(d * s * n * two(-1600))
    out["sr"] = 2 * mp.pi * rt(6 * k * s * D0) * (2 * k * rt(d * q) + k * n)
    out["new"] = (0 if made else rt(s * two(-256))) + rt(20 * s * runs * D0) + (0 if wide else rt(s * runs * two(-256)))
    out["second"] = search(q, d, n, n * D0) + (0 if wide else search(q, d, n, delta))
    out["ext"] = 8 * s * rt(ell * delta)
    out["bind"] = (mp.pi * rt(2 * d * q) + 2 * rt(2) * n) ** 2 * (s + ell) * delta
    out["deg"] = beside(q, d, n, err[0], 1 + 15 * (lay[0][5]["d0"] + 2), delta)
    out["luck"] = search(q, d, n, err[4]) + search(q, d, n, err[1]) + chain(q, d, n, err[2], D0) + chain(q, d, n, err[3], D0)
    small = n * two(-256) * (200 + pairs) + n * n * two(-506) + out["second"] + out["new"] ** 2 + 2 * s * n * D0 + (rt(s * two(-511)) + s * two(-510) if made else 0)
    inner = (rt(out["bind"] + out["deg"] + out["luck"] + core * two(0.49) * out["ext"] ** (2 - 2 / mp.mpf(5975))) + out["ext"]) ** 2
    out["all"] = guess * (out["col"] + (rt(small + deals * inner) + out["x32"] + out["x64"] + out["sr"] + out["new"]) ** 2)
    return out


def void(d, **k):
    lo, hi = d, 256.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(two(mid), two(d), **k)["all"] < 1 else (lo, mid)
    return lo


print("3. Controls on the rules: figures of Table 4 in proofs/quantum-lift.md and of Table 2 in proofs/pingo-quantum.md")
c = (lg(search(two(128), two(64), 0, two(-256))), lg(4 * (2 * rt(2 * two(192)) + rt(two(104))) ** 2 * two(128) * D0), lg(chain(two(128), two(64), two(104), two(-254), D0)))
check([round(v) for v in c] == [-62, -187, -60] and round(lg(search(two(128), two(64), 0, two(-192)))) != -62, "a search on 32 bytes %.1f, collisions %.1f, a chain at 2^-254 %.1f; on 24 bytes the search is void" % c)
most = max((r.t - 1) * (QA / r.k * (2 ** 15 + 4 * r.k + 2) + 2.0 ** 79) + 5 * min(r.signers, r.m) * QA for r in ROWS + NARROWER)
calls = max(min(r.signers, r.m) * QA / r.k * 2 ** 16 for r in ROWS + NARROWER) + 2.0 ** 80 * 2 ** 16
check(most <= 2 ** 90 and calls <= 2 ** 100, "extractions at most 2^%.1f; honest calls on blocks and in 2^80 runs of Prove at most 2^%.1f; a heavy draw at 17 of 25 measures 2^%.1f marks, 32 of them 2^%.1f"
      % (log2(most), log2(calls), log2(16 * (2 ** 16 + 4 * 18 + 2)), log2(32 * 16 * (2 ** 16 + 4 * 18 + 2))))

print("4. log2 of each term at Q = 2^128, n = 2^104, 17 of 25 (squares of the terms beside a root)")
ROOTS = ("x32", "x64", "sr", "new", "ext")
for wide in (True, False):
    for d in (32, 64, 96):
        out = terms(two(128), two(d), wide=wide)
        print("   level %d, D = 2^%d: " % (228 if wide else 192, d) + ", ".join("%s %.1f" % (k, lg(v ** 2 if k in ROOTS else v)) for k, v in out.items()))
print("5. D | all at level 228; void from | with a guess of the set at the start; void from | at level 192 and Q = 2^96, 2^128; void from | searches among 2^225 and 2^257 challenges")
GUESS = comb(25, 16)
for d in (32, 64, 96):
    low = [terms(two(max(q, d)), two(d), wide=False)["all"] for q in (96, 128)]
    print("   2^%d | %.1f; 2^%.1f | %.1f; 2^%.1f | %s; %s; 2^%.1f | %d; %d" % (d, above(lg(terms(two(128), two(d))["all"])), below(void(d)), above(lg(terms(two(128), two(d), guess=GUESS)["all"])),
          below(void(d, guess=GUESS)), *("%.1f" % above(lg(v)) if v < 1 else "void" for v in low), max(below(void(d, wide=False)), d), d + 128 - 225, d + 128 - 257))
print("   all pairs of 25 parties hidden, as under falls with no guess, D = 2^32, 2^64, 2^96:", [above(lg(terms(two(128), two(d), pairs=300)["all"])) for d in (32, 64, 96)])
print("   by size at D = 2^64:", {"%d of %d" % x: above(lg(terms(two(128), two(64), *x)["all"])) for x in ((5, 5), (7, 10), (13, 19), (17, 17), (17, 25))})
print("   in units of DQ 2^-228 at D = 2^64: all %.2f, the four challenges %.2f, the degree test %.2f" % tuple(float(terms(two(128), two(64))[k] / two(-36)) for k in ("all", "luck", "deg")))
print("   at n = 2^96 and 2^112, D = 2^64:", [above(lg(terms(two(128), two(64), n=two(e))["all"])) for e in (96, 112)])


def copies(q, d, inner, parties=25, n=two(104), deals=mp.mpf("1.03")):
    """The terms around a bound for game G."""
    u = d * q * two(-256)
    added = (2 * deals + parties ** 2 + 4) * n * two(-256) + n * n * two(-509) + 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * (q + n) * D0
    return (rt(inner + added) + mp.mpf("4.01") * (rt(deals * u) + rt(comb(parties, 2) * u) + rt(u))) ** 2


def void_copies(d, **k):
    lo, hi = d, 256.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if copies(two(mid), two(d), terms(two(mid), two(d), **k)["all"]) < 1 else (lo, mid)
    return lo


print("   in game B at D = 2^32, 2^64, 2^96: all terms in queries; void from")
for name, k in (("copies, static", {}), ("falls, a guess on the whole bound", dict(guess=GUESS)), ("falls, a guess on the core", dict(pairs=300, core=GUESS)), ("falls, no guess", dict(pairs=300, core=2)),
                ("static, a factor of 2^12", dict(core=2 ** 12)), ("static, a factor of 2^60", dict(core=2 ** 60))):
    print("   %s: " % name + " | ".join("%.1f; 2^%.1f" % (above(lg(copies(two(128), two(d), terms(two(128), two(d), **k)["all"]))), below(void_copies(d, **k))) for d in (32, 64, 96)))


def weak(d):
    ln = log(float(d))
    return 1 + min(j * math.sinh(ln / (2 * j)) / sqrt(math.cosh(ln / (2 * j))) for j in range(1, 60))


def whole(q, d, names=1, priced=False, parties=25, t=17, n=two(104), failed=mp.mpf("1.153")):
    """Corollary 3 (c), for one run string of each party and so many names, around the bound for signing."""
    s, u, f = q + n, d * q * two(-256), t - 1
    if 16 * u >= 1:
        return mp.mpf(2)
    out = terms(q, d, pairs=comb(parties, 2), core=2, deals=1, made=True)
    inner = (rt(out["all"] + (parties ** 2 + 6) * n * two(-256) + n * n * two(-509) + out["col"]) + mp.mpf("4.01") * rt(comb(parties, 2) * u) + mp.mpf("8.02") * rt(u)) ** 2
    rho = rt(s * two(-256)) + rt(s * D0)
    y = (rt(inner + search(q, d, n, two(-256)) + parties ** 3 * two(-256) + rho ** 2) + rho) ** 2
    kem, mu = (parties * (parties - 1) * 4 * u if priced else 0), 1 / (two(256) - n)
    a = 2 * q * mu * (1 + kem) / (1 - 8 * d * q * mu)
    e = (2 * rt(d * a) + rt(2 * n * mu * (1 + kem + 4 * d * a))) ** 2
    x = 4 * rt(2 * u) + 2 * rt(d * q * n * D0) + 2 * mp.pi * rt(6 * f * s * D0) * (2 * rt(f * d * q) + f * n) + weak(d) * rt(kem) + 4 * rt(d * a)
    small = 5 * n * two(-256) + (rt(n) + 2 * rt(d * q)) ** 2 * D0 + n * n * two(-509) + two(-233)
    seeds = 3 * (2 * rt(d * q * parties * D0) + rt((n + parties) * parties * D0)) ** 2
    return (rt(out["col"] + kem + e + (rt(small + names * failed * y) + x) ** 2) + rt(8 * seeds)) ** 2


def void_whole(d, **k):
    lo, hi = d, 256.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if whole(two(mid), two(d), **k) < 1 else (lo, mid)
    return lo


for name, k in (("one name", {}), ("25 names", dict(names=25)), ("one name, ML-KEM priced by a search at 4u", dict(priced=True)), ("25 names, the same", dict(names=25, priced=True))):
    print("   all at once, " + name + ": " + " | ".join("%.1f; 2^%.1f" % (above(lg(whole(two(128), two(d), **k))), below(void_whole(d, **k))) for d in (32, 64, 96)))
print("6. Strings of 32 bytes where level 228 takes 64, at Q = 2^128, D = 2^64: the secret of the toss by reprogramming 2^%.0f at any depth, void from Q = 2^192; seeds of pads under 2^27 and 2^62 states of a block 2^%.0f and 2^%.0f"
      % (lg(two(128 + 64 - 256)), lg(4 * two(27 - 64)), lg(4 * two(62 - 64))))
sys.exit(1 if failed else 0)
