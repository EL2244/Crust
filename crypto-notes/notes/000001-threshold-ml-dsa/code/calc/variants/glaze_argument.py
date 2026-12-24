#!/usr/bin/env python3
"""The numbers of Lemma P and of the relation in integers in proofs/glaze.md, from the crate's own constants.
Run: python3 glaze_argument.py   (from code/calc/variants; needs mpmath)

It reads code/glaze/proof/src/{params,relation,lppc}.rs, code/glaze/core/src/{params,tables,rotation}.rs and the rows of
_glaze_rows.py, and prints:
1. the parameter sets as params.rs derives them, and each error of Lemma P per hash call, with exact binomials;
2. the layout of the witness, and that every committed polynomial is a polynomial of its degree for any prover;
3. for every row, bounds on each side of each constraint for every witness in range, against P (no wrap);
4. the slack, and a bound on the chance that an honest proof fails, with the argument of proofs/glaze.md;
5. the bounds of 3 and 4 on the rows of Table 3b, at the weight of each format's challenges.
Controls: rows of 15 entries give negative powers, nine digits for n1 wrap, one query fewer misses the level, and ten
digits for the slack miss 2^-160 on the largest rows.
"""
import math
import os
import re
from mpmath import mp, mpf, exp, gammainc, log, loggamma, sqrt

from _glaze_rows import TABLE_3B, TABLE_3E, table_3

mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
GLAZE = os.path.join(HERE, "..", "..", "glaze")
read = lambda *p: open(os.path.join(GLAZE, *p)).read()
PARAMS, REL, LPPC = read("proof", "src", "params.rs"), read("proof", "src", "relation.rs"), read("proof", "src", "lppc.rs")
CORE, TABLES = read("core", "src", "params.rs"), read("core", "src", "tables.rs")
const = lambda text, name: int(re.search(r"const %s: \w+ = ([\d_]+);" % name, text).group(1).replace("_", ""))
P = 240 * 8380417 * 2 ** 13 + 1
assert "16_476_570_255_361" in read("proof", "src", "field.rs") and P == 16476570255361
LOG_P = float(re.search(r"LOG_P: f64 = ([\d_.]+);", PARAMS).group(1).replace("_", ""))
DEGREE, NA, NK, NORM = const(LPPC, "DEGREE"), const(REL, "NA"), const(REL, "NK"), const(REL, "NORM")
A_DIG, K0_DIG = const(REL, "A_DIGITS"), const(REL, "K0_DIGITS")
UNIT = math.log(2) / (3 * 2 ** 37)
H = lambda m: (9 ** m - 1) // 2
ceil = lambda a, b: -(-a // b)


def lg(num, den=1):
    """log2 of num / den for large integers."""
    return (math.log2(num >> max(num.bit_length() - 64, 0)) + max(num.bit_length() - 64, 0)
            - math.log2(den >> max(den.bit_length() - 64, 0)) - max(den.bit_length() - 64, 0))


def layout(s, kd, sd):
    key_digits, digits = K0_DIG + (NK - 1) * kd, 8 + 4 + 4 + 6 + 6 + 6 + 8 + 6 + sd
    sizes = [A_DIG * ceil(NA, s) * s, 7, NK, key_digits, digits, 32, 32, 32, 258, 258]
    return sizes, [ceil(x, s) for x in sizes], key_digits, digits


def shape(s, mu, beta, lp, rho, kd, sd):
    rows = sum(layout(s, kd, sd)[1])
    dw = s + lp - 1
    d1, dgl = DEGREE * dw - s, 3 * s + 2 * lp - 3
    degs = [dw] * rows + [d1] * rho + [dgl] * rho
    cols = [ceil(max(d + 1 - lp, 1), mu) for d in degs]
    shifts = [mu * c + lp - (d + 1) for d, c in zip(degs, cols)]
    negative = any(c == 1 and x > 0 for c, x in zip(cols, shifts)) or any(x > mu for x in shifts)
    return dict(rows=rows, dw=dw, d1=d1, dgl=dgl, nu=sum(cols), nc=ceil(sum(cols), beta), negative=negative)


def fbinom(n, k):
    return sum(math.log2((n - i) / (i + 1)) for i in range(min(k, n - k)))


def derive(lam, s, mu, beta, log_n, grind, kd, sd):
    """Params::derive, in floating point as the crate computes it."""
    rho, lp, q, eta, n = math.ceil(lam / LOG_P), 1, 1, 1, 2 ** log_n
    sh = lambda: shape(s, mu, beta, lp, rho, kd, sd)
    while fbinom(P - 2 ** 20, lp) - fbinom(max(DEGREE * sh()["dw"], sh()["dgl"]), lp) < lam:
        lp += 1
    while fbinom(n, q) - fbinom(sh()["nc"] + q, q) + grind < lam:
        q += 1
    while eta * LOG_P - fbinom(n, sh()["nc"] + q + 1) < lam:
        eta += 1
    return dict(lam=lam, s=s, mu=mu, beta=beta, n=n, grind=grind, kd=kd, sd=sd, rho=rho, lp=lp, q=q, eta=eta, **sh())


def fields(lam):
    """The fields of the crate's set for lam bits. The set for 228 bits names those that differ from the set for 192."""
    named = lambda n: re.findall(r"(\w+): (\d+),", re.search(r"fn level%d\(\) -> Params \{(.*?)\n    \}" % n, PARAMS, re.S).group(1))
    return {k: int(v) for k, v in named(192) + named(lam)}


def salt_bytes(lam):
    return fields(lam)["salt_bytes"]


def errors(p):
    """log2 of each error per hash call; d0 is the degree of a row of the vector commitment."""
    d0, n, q = p["nc"] + p["q"] - 1, p["n"], p["q"]
    drel = max(DEGREE * p["dw"], p["dgl"])
    return {
        "degree test": lg(math.comb(n, d0 + 2), P ** p["eta"]),
        "combination": lg(1, P ** p["rho"]),
        "points": lg(math.comb(drel, p["lp"]), math.comb(P - 2 ** 20, p["lp"])),
        "positions": lg(math.comb(d0, q), math.comb(n, q)) - p["grind"],
        "own statement": lg(1, math.comb(n, q)) - p["grind"],
        "salt": -8.0 * salt_bytes(p["lam"]),
        "block seed": -256.0,
    }


def total(e):
    return math.log2(sum(2.0 ** (x + 200) for x in e.values())) - 200


sets = {}
print("1. Parameter sets and errors per hash call (log2)")
for name in ("level192", "level228"):
    own = fields(int(name[5:]))
    p = sets[name] = derive(*(own[k] for k in "lambda s mu beta log_n grind kappa_digits".split()), 11)  # the slack takes eleven places
    assert (p["rho"], p["lp"], p["q"], p["eta"]) == (own["rho"], own["lp"], own["queries"], own["eta"])
    e = errors(p)
    sound = {k: e[k] for k in ("degree test", "combination", "points", "positions")}
    print("%s: s %d, mu %d, beta %d, N %d, grind %d, lp %d, rho %d, queries %d, eta %d, columns %d, d0 %d, salt %d bytes"
          % (name, p["s"], p["mu"], p["beta"], p["n"], p["grind"], p["lp"], p["rho"], p["q"], p["eta"], p["nc"], p["nc"] + p["q"] - 1,
             salt_bytes(p["lam"])))
    print("  " + ", ".join("%s %.2f" % kv for kv in e.items()))
    print("  sum of the four errors of soundness %.2f; sum of all seven %.2f" % (total(sound), total(e)))
p = dict(sets["level192"])
p["q"] -= 1
print("control, level192 with one query fewer: positions %.2f" % errors(p)["positions"])
print("collisions and late preimages of 384-bit digests, 2 Q_h^2 2^-384 at Q_h <= 2^180: Q_h 2^%d" % (1 + 180 - 384))

p = sets["level192"]
sizes, count, key_digits, digits = layout(p["s"], p["kd"], p["sd"])
leaf, key, post = A_DIG * NA + 7, NK + key_digits, digits + 96 + 2 * 258
print("\n2. Layout at level192")
print("rows %d of %d entries; entries read: leaf %d, key rows %d, after the toss %d, in all %d; free places among the digits %d"
      % (sum(count), p["s"], leaf, key, post, leaf + key + post, count[4] * p["s"] - digits))
print("parallel constraints %d (digits %d, bits %d, products %d), global constraints %d"
      % (count[0] + count[3] + count[4] + count[5] + count[6] + count[7], count[0] + count[3] + count[4], count[5] + count[6], count[7],
         NK + 1 + 4 + 1 + 2 + 256 + 1 + 2 + NA + 2 + 1 + 4))
print("degrees: rows %d, masks of Q1 %d, masks of Q2 %d; largest degree of a check %d; negative powers: %s"
      % (p["dw"], p["d1"], p["dgl"], max(DEGREE * p["dw"], p["dgl"]), p["negative"]))
print("control, rows of 15 entries with mu = 16: negative powers: %s" % shape(15, 16, 4, p["lp"], p["rho"], 3, 11)["negative"])

nums = lambda name: [int(x) for x in TABLES.split("pub const %s: " % name)[1].split("= [")[1].split("];")[0].replace(",", " ").split()]
LOW, HIGH, ENDS = nums("LOW"), nums("HIGH"), [mpf(x) / 2 ** 64 for x in nums("ENDS")]
ROWS = [(r.t, r.n, r.b // 10, r.level // 10, r.chain) for r in table_3()]


def derived(bt):
    one, l2 = 2 ** 64, 12786308645202655660
    m0 = (702 * bt + 9999) // 10000
    s = (9 ** 6 * 6 * one * one) // (m0 * l2)
    b = ((s * (bt * one // 1000) + one // 2) // one) >> 64
    return m0, s / one, b


print("\n3. No wrap: the largest sum of the two sides of a constraint, over every witness in range, as a share of P")
kc_top, kc_rest = H(K0_DIG) + 48 * H(p["kd"]), 49 * H(p["kd"])
k2 = 49 * kc_top ** 2 + 207 * kc_rest ** 2 + (2 * H(6)) ** 2
print("widest shell %d of the %d that four digits hold" % (max(h - l for l, h in zip(LOW, HIGH)), 2 * H(4)))
print("norm of a: %.5f; pad, before ||k|| <= b is known: %.4f" % ((NA * H(A_DIG) ** 2 + NORM ** 2 + 2 * H(8)) / P, (k2 + 2 ** 32 + 6 * H(6)) / P))


def bias(down):
    """The operator norm of the mean of O~ less 2^14 O, for reflections in v_t / 2^down: the angle between v_t and its
    rounding, with ||v_t|| >= sqrt(m / 2) 2^28, then the truncation of the coefficient and the rounding of each step,
    with the sum of ||v_t|| at most 2 sqrt(257 * 40,000) 2^28."""
    steps = 2 * math.sqrt(257 * 40000) * 2.0 ** (28 - down - 20) + 257 * math.sqrt(257) / 2
    return 2 ** 14 * (257 * 2.0 ** (down - 27.5) + math.sqrt(257) * steps * 2.0 ** -40)


DOWN = const(read("core", "src", "rotation.rs"), "DOWN")
BIAS = bias(DOWN)
OP = 2 ** 14 + BIAS + 257  # each entry lies within 1 of its mean
print("the mean of O~ lies within %.3f of 2^14 O in operator norm, with %d bits dropped (control, 6 bits: %.3f)" % (BIAS, DOWN, bias(6)))
cut = max((derived(r[2])[2] * OP * NORM + 9 ** 6 * H(8) + H(6)) / P for r in ROWS)
score = max(derived(r[2])[0] * HIGH[-1] * (derived(r[2])[2] * OP * NORM + H(6)) / 9 ** 6 / P for r in ROWS)
print("operator norm of O~ %.4f 2^14; cut %.4f (at b < 2^16: %.4f); m0 r n1 %.4f"
      % (OP / 2 ** 14, cut, (2 ** 16 * OP * NORM + 9 ** 6 * H(8) + H(6)) / P, score))
print("control, nine digits for n1: %.2f, so a wrap is possible" % ((2 ** 16 * OP * NORM + 9 ** 6 * H(9)) / P))

print("\n4. The slack and honest failure, for O~ rounded at random")
narrow = H(10)
low, top = re.search(r"SLACK_UNITS: i64 = ([\d_]+) \+ 4 \* ([\d_]+);", CORE).groups()
assert int(low.replace("_", "")) == narrow
WEIGHT = int(top.replace("_", ""))  # the weight of the eleventh digit of the slack
wide = narrow + 4 * WEIGHT
proved = re.search(r"const SLACK: i64 = ([\d_]+);", REL)
print("relation.rs proves the slack of the core: %s" % (proved is not None and int(proved.group(1).replace("_", "")) == wide))
print("ten balanced digits hold %d units, %.8f nat; one more digit of weight %d (below 9^10, so no gap) gives %d units, %.8f nat"
      % (narrow, narrow * UNIT, WEIGHT, wide, wide * UNIT))
print("||a||^2 <= %d, so beta <= %d / 4096; |a_t| <= %d; the remainder n0 moves a score by at most %.1e nat"
      % (NORM ** 2, NORM, H(A_DIG), 12 * HIGH[-1] * UNIT / 2))

# The Fourier terms m != 0 of E exp(<y, e>) over a uniform direction, against the term m = 0, for ||y|| <= Y.
Y = 160
front = loggamma(mpf(257) / 2) - mpf(255) / 2 * log(mp.pi * 4096)
fourier = sum(exp(front - mpf(255) / 2 * j * log(2) + 257 * log(1 + Y / (mp.pi * sqrt(257)) * (1 + (j + 1) * log(2)))) for j in range(400))
print("the terms m != 0 add at most a share 2^%.0f for ||y|| <= %d" % (float(log(fourier, 2)), Y))

# The law of the radius in bins of 1/64, from its distribution function; each bin is read at its upper end.
edges = [ENDS[0]] + [mpf(x) / 64 for x in range(int(ENDS[0] * 64) + 1, int(ENDS[-1] * 64) + 1)] + [ENDS[-1]]
upper = [gammainc(mpf(257) / 2, r * r / 2, mp.inf, regularized=True) for r in edges]
bins = [(float(edges[i + 1]), upper[i] - upper[i + 1]) for i in range(len(edges) - 1)]
A_MAX = 4096 + math.sqrt(257) / 2


def fail(bq, s, m0, slack):
    """log2 of Chernoff's bound on the chance that the gap passes the slack, over the bins of the radius."""
    t = slack - m0 * HIGH[-1] * UNIT / 2 - 2.0 ** -29 - UNIT
    acc = mpf(0)
    for r, mass in bins:
        r2 = r + 2.0 ** -11
        se = r2 * bq * 2.0 ** -12 * (1 + BIAS * 2.0 ** -14) / math.sqrt(12)              # the rounding of a^
        sa = (bq * 2.0 ** -11 + r / s + BIAS * r2 * bq * 2.0 ** -14) / math.sqrt(257)    # terms linear in a^
        rest = (r2 * bq * A_MAX * 2.0 ** -26) ** 2 / 4 + 2.0 ** -28                      # the rounding of O, the dither
        best = 0.0
        for step in range(1, 81):
            y = Y * step / 80                       # y = q lambda se sqrt(12), with Hoelder's 1/q = se / (se + sa)
            lam, x = y / ((se + sa) * math.sqrt(12)), y / (2 * math.sqrt(257))
            log_mgf = (se / (se + sa) * 257 * math.log(math.sinh(x) / x) + lam * lam * sa * (se + sa) / 2 + lam * lam * rest / 2)
            best = min(best, log_mgf - lam * t)
        acc += mass * exp(best)
    return float(log(2 * acc * (1 + mpf(2) ** -68) * (1 + fourier), 2))


print("log2 of the bound per attempt and party, and over Q_a = 2^72 attempts and h_max = min(T, N - T + 1) parties")
print("row       B        eleven digits, total   control, ten digits, total")
for (t, n, bt, lh, chain) in ROWS:
    m0, s, b = derived(bt)
    f, f10 = fail(b / s, s, m0, wide * UNIT), fail(b / s, s, m0, narrow * UNIT)
    extra = 72 + math.log2(min(t, n - t + 1))
    print("%2d of %-2d  %.5f  %7.1f %7.1f   %7.1f %7.1f" % (t, n, b / s, f, f + extra, f10, f10 + extra))

# An entry beyond four digits: the density c (1 - u^2)^127 has a tail of at most c (1 - x^2)^128 / (256 x) above x.
x = (mpf(H(A_DIG)) + mpf(1) / 2) / 2 ** 12
entry = 2 * 257 * exp(loggamma(mpf(257) / 2) - loggamma(mpf(128)) - log(mp.pi) / 2 + 128 * log(1 - x * x)) / (256 * x)
# The norm above 4101: a shell of thickness h over the sphere, covered by enlarged cells of the lattice points.
h, half = mpf(1) / 64, sqrt(257) / 2
alpha_sum, alpha_max = (sqrt(257) * A_MAX + mpf(257) / 2) / 4096, (A_MAX + mpf(1) / 2) / 4096
norm = (exp(2 * h * alpha_sum) * ((A_MAX + half) / 4096) ** 256 * (A_MAX - NORM + 2 * half) / h
        * exp(-6 * (NORM - 4096 - h) ** 2 / (1 + 2 * h * alpha_max) ** 2))
print("per direction: an entry of a beyond four digits 2^%.1f; ||a|| above %d 2^%.1f" % (float(log(entry, 2)), NORM, float(log(norm, 2))))

print("\n5. Table 3b: shares of P as in 3, and log2 of honest failure per attempt and party, and over Q_a attempts and h_max parties")
print("row | m0 | S | b | pad | cut | m0 r n1 | move by n0, nat | eleven digits, total | control, ten digits, total"
      " | with the entry and the norm | all statistical terms over Q_a")


def larger(rows, on_65):
    ok, worst = True, -1e9
    for r in rows:
        m0, s, b = r.derived
        s, tau = s / 2 ** 64, r.fmt.tau
        top, rest = H(K0_DIG) + (tau - 1) * H(p["kd"]), tau * H(p["kd"])
        pad = (tau * top ** 2 + (256 - tau) * rest ** 2 + (2 * H(6)) ** 2 + 2 ** 32 + 6 * H(6)) / P
        cut, score = (b * OP * NORM + 9 ** 6 * H(8) + H(6)) / P, m0 * HIGH[-1] * (b * OP * NORM + H(6)) / 9 ** 6 / P
        f, f10, extra = fail(b / s, s, m0, wide * UNIT), fail(b / s, s, m0, narrow * UNIT), 72 + math.log2(r.honest[-1])
        whole, printed = float(log(mpf(2) ** f + entry + norm, 2)), on_65 if tau == 49 else -185
        terms = math.log2(2.0 ** 72 * (float(P) ** -4 + r.signers * 2.0 ** -169.9 + r.honest[-1] * (2.0 ** printed + 2.0 ** -209) + 2.0 ** -212
                                       + 2.0 ** -221) + 2.0 ** -165)
        worst = max(worst, f10)
        ok = ok and b < 2 ** 16 and pad <= (0.03 if tau == 49 else 0.04) and cut <= 0.97 and score <= 0.14 and m0 <= 12
        ok = ok and whole <= printed and terms <= -93
        print("%s | %d | %.0f | %d | %.4f | %.4f | %.4f | %.1e | %.1f, %.1f | %.1f, %.1f | %.1f | %.1f"
              % (r.name, m0, s, b, pad, cut, score, m0 * HIGH[-1] * UNIT / 2, f, f + extra, f10, f10 + extra, whole, terms))
    return ok, worst


ok, worst = larger(TABLE_3B, -175)
m0 = (702 * 1700 + 99999) // 100000
s = 9 ** 6 * 6 / (m0 * math.log(2))
beyond = fail(0.17, s, m0, wide * UNIT)
print("control, B = 0.170, which 17 signers of 17 of 25 need on ML-DSA-65: %.1f, above -165: %s" % (beyond, beyond > -165))
print("Table 3b: all bounds and controls hold" if ok and beyond > -165 and worst > -165 else "Table 3b: A BOUND OR A CONTROL FAILS")

print("\n6. Table 3e, in the columns of 5")
print("Table 3e: all bounds hold" if larger(TABLE_3E, -185)[0] else "Table 3e: A BOUND FAILS")
