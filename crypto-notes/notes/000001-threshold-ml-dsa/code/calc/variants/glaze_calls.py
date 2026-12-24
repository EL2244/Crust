#!/usr/bin/env python3
"""The numbers of proofs/glaze-calls.md, from the crates' own constants.
Run: python3 glaze_calls.py   (from code/calc/variants; standard library only)

It reads code/common/mldsa/src/sample.rs and code/glaze/proof/src/{params,lppc,pcs,field}.rs, and prints:
1. the exact chance that SampleInBall or an entry of ExpandA passes the length that the code reads, or a least limit of
   FIPS 204, and what the slack of eps_run holds;
2. the chance that a round of the pick loop stops, for any share of admissible challenges, and the two caps on rounds;
3. the layout of the argument at both sets, the facts on it that Lemma P reads, and its errors per hash call;
4. how many deviations the dealer's bounds on a scaled share and on u_0 lie from an honest deal.
Controls: shorter streams miss 2^-256, a budget of 2^10 rounds an attempt has no bound, and one position, test, point or
combination fewer misses 228 bits.
"""
import math
import os
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda *p: open(os.path.join(HERE, "..", "..", *p)).read()
SAMPLE = read("common", "mldsa", "src", "sample.rs")
PARAMS, LPPC = read("glaze", "proof", "src", "params.rs"), read("glaze", "proof", "src", "lppc.rs")
PCS, FIELD = read("glaze", "proof", "src", "pcs.rs"), read("glaze", "proof", "src", "field.rs")
const = lambda text, name: int(re.search(r"const %s: \w+ = ([\d_]+);" % name, text).group(1).replace("_", ""))
Q, P = 8380417, 240 * 8380417 * 2 ** 13 + 1
ROWS = 146  # rows of the witness, as glaze_argument.py counts them from relation.rs


def lg(x):
    """log2 of a positive fraction."""
    x = Fraction(x)
    cut = lambda n: max(n.bit_length() - 64, 0)
    return math.log2(x.numerator >> cut(x.numerator)) + cut(x.numerator) - math.log2(x.denominator >> cut(x.denominator)) - cut(x.denominator)


def up(x, digits=1):
    """A negative logarithm, rounded toward zero, so that the printed figure is a bound."""
    return math.ceil(x * 10 ** digits) / 10 ** digits


def ball_short(tau, length):
    """The chance that the bytes after the eight bytes of signs keep fewer than tau places."""
    ways = [1] + [0] * tau
    for _ in range(length - 8):
        step = [0] * (tau + 1)
        step[tau] = 256 * ways[tau]
        for n in range(tau):
            kept = 257 - tau + n
            step[n + 1] += kept * ways[n]
            step[n] += (256 - kept) * ways[n]
        ways = step
    return Fraction(sum(ways[:tau]), 256 ** (length - 8))


def entry_short(tries):
    """The chance that fewer than 256 of the candidates of 23 bits lie below q."""
    bad = 2 ** 23 - Q
    return Fraction(sum(math.comb(tries, j) * Q ** j * bad ** (tries - j) for j in range(256)), 2 ** (23 * tries))


print("1. Public streams of fixed length (log2 of the chance to fall short)")
ball, tries = const(SAMPLE, "BALL_BYTES"), 56 * const(SAMPLE, "UNIFORM_BLOCKS")
short = {tau: lg(ball_short(tau, ball)) for tau in (49, 60)}
entry = lg(entry_short(tries))
print("SampleInBall on %d bytes: %.1f at weight 49, %.1f at weight 60" % (ball, up(short[49]), up(short[60])))
print("an entry of ExpandA on %d candidates: %.1f" % (tries, up(entry)))
least = [lg(ball_short(49, 221)), lg(ball_short(60, 221)), lg(entry_short(298))]
print("the least lengths of FIPS 204: 221 bytes give %.1f and %.1f, 298 candidates give %.1f" % tuple(map(up, least)))
print("control: 219 bytes at weight 60 give %.1f, 297 candidates give %.1f" % (lg(ball_short(60, 219)), lg(entry_short(297))))
miss = lambda tau, n: lg(sum(Fraction(r, 256) ** n for r in range(tau)))
print("121 tries at one place miss with at most %.3f and %.3f; control: 120 tries at the first place alone, %.3f"
      % (up(miss(49, 121), 3), up(miss(60, 121), 3), lg(Fraction(59, 256) ** 120)))
assert miss(60, 121) < -256 < lg(Fraction(59, 256) ** 120)
assert short[49] < -425 and short[60] < -331 and entry < -546 and max(least) < -256
assert min(lg(ball_short(60, 219)), lg(entry_short(297))) > -256
for n, paid, used in ((20, 256, 129), (25, 1024, 513)):
    left = paid - used - 2
    print("slack of eps_run up to N = %d: %d Q_h 2^-256, at Q_h = 34 it is %d 2^-256 against N^3 / 2 = %d" % (n, left, 34 * left, -(-n ** 3 // 2)))
    assert 34 * left > n ** 3 / 2 + 1

print()
print("2. The pick loop")
for name, k in (("ML-DSA-65", 6), ("ML-DSA-87", 8)):
    assert (Q - 1) % 2048 == 0
    theta = (1 - 1 / Q) ** (256 * k) * (1 - 2.0 ** -40)
    p0, t = theta / 1024, 1.59
    slope = 2 * theta * (1 - math.exp(-t)) - t
    print("%s: a round stops with chance at least %.5f / 1024; 2^18 rounds fail with 2^%.1f; at t = %.2f the slope in Q_a is %.4f, so"
          " 2^11 Q_a + 2^18 rounds in all fail with 2^%.1f"
          % (name, math.floor(theta * 1e5) / 1e5, up(2 ** 18 * math.log2(1 - p0)), t, slope, up(-256 * theta * (1 - math.exp(-t)) / math.log(2))))
    assert theta >= 0.99975 and slope >= 0
    assert 2 ** 18 * math.log2(1 - p0) < -369 and -256 * theta * (1 - math.exp(-t)) / math.log(2) < -293
theta = 0.99975
print("control, 2^10 Q_a rounds: the best slope over t is %.4f, below zero" % max(theta * (1 - math.exp(-t / 100)) - t / 100 for t in range(1, 400)))
print("calls: 126 a round and 64 an attempt; 126 * 2^11 + 64 = %d < 2^18: %s; 126 * 2^18 + 64 < 2^25: %s"
      % (126 * 2 ** 11 + 64, 126 * 2 ** 11 + 64 < 2 ** 18, 126 * 2 ** 18 + 64 < 2 ** 25))


def fields(lam):
    named = lambda n: re.findall(r"(\w+): (\d+),", re.search(r"fn level%d\(\) -> Params \{(.*?)\n    \}" % n, PARAMS, re.S).group(1))
    return {k: int(v) for k, v in named(192) + named(lam)}


def shape(p):
    s, mu, lp, rho = p["s"], p["mu"], p["lp"], p["rho"]
    dw = s + lp - 1
    d1, d2 = const(LPPC, "DEGREE") * dw - s, 3 * s + 2 * lp - 3
    cols = {d: -(-max(d + 1 - lp, 1) // mu) for d in (dw, d1, d2)}
    shift = {d: mu * cols[d] + lp - (d + 1) for d in cols}
    nu = ROWS * cols[dw] + rho * (cols[d1] + cols[d2])
    nc = -(-nu // p["beta"])
    return dict(dw=dw, d1=d1, d2=d2, cols=cols, shift=shift, nu=nu, nc=nc, nr=p["beta"] * (mu + lp), d0=nc + p["queries"] - 1,
                check=max(const(LPPC, "DEGREE") * dw, d2))


def errors(p):
    h, n, q, work = shape(p), 2 ** p["log_n"], p["queries"], 2 ** p["grind"]
    return {
        "degree test": Fraction(math.comb(n, h["d0"] + 2), P ** p["eta"]),
        "combinations": Fraction(1, P ** p["rho"]),
        "points": Fraction(math.comb(h["check"], p["lp"]), math.comb(P - 2 ** 20, p["lp"])),
        "positions": Fraction(math.comb(h["d0"], q), work * math.comb(n, q)),
        "salt": Fraction(1, 2 ** (8 * p["salt_bytes"])),
        "seed": Fraction(1, 2 ** 256),
        "own positions": Fraction(1, work * math.comb(n, q)),
    }


print()
print("3. The argument")
assert "16_476_570_255_361" in FIELD and "Fp::new(GENERATOR).pow(1_000_003)" in PCS
shift_of_coset = pow(const(FIELD, "GENERATOR"), 1000003, P)
for lam in (192, 228):
    p = fields(lam)
    h, e = shape(p), errors(p)
    n = 2 ** p["log_n"]
    print("set %d: digests %d bytes, salts %d, points %d, combinations %d, positions %d, tests %d, work %d bits"
          % (lam, p["hash_bytes"], p["salt_bytes"], p["lp"], p["rho"], p["queries"], p["eta"], p["grind"]))
    print("  degrees %d, %d, %d in %d, %d, %d columns, offsets %d, %d, %d; checks up to degree %d; %d columns in %d rows of %d; d0 = %d"
          % (h["dw"], h["d1"], h["d2"], h["cols"][h["dw"]], h["cols"][h["d1"]], h["cols"][h["d2"]], h["shift"][h["dw"]], h["shift"][h["d1"]],
             h["shift"][h["d2"]], h["check"], h["nu"], h["nr"], h["nc"], h["d0"]))
    fills = h["cols"][h["dw"]] == 1 and h["shift"][h["dw"]] == 0
    masks = all(h["cols"][d] >= 2 and 0 <= h["shift"][d] <= p["mu"] for d in (h["d1"], h["d2"]))
    apart = all(pow(x, n, P) != pow(shift_of_coset, n, P) for x in range(1, h["d0"] + 2))
    print("  a row of the witness fills its column: %s; each mask takes two columns or more, at an offset up to %d: %s; points at most %d: %s;"
          " the coset holds none of 1 to %d: %s" % (fills, p["mu"], masks, p["mu"], p["lp"] <= p["mu"], h["d0"] + 1, apart))
    assert fills and masks and apart and p["lp"] <= p["mu"]
    print("  log2 of the errors: " + ", ".join("%s %.1f" % (k, up(lg(v))) for k, v in e.items()) + "; their sum %.1f" % up(lg(sum(e.values()))))
    assert lg(sum(e.values())) < {192: -191.9, 228: -229.2}[lam]
    bits = 8 * p["hash_bytes"]
    for qh in (128, 180):
        print("  eps_P at Q_h = 2^%d: 2^%.1f" % (qh, up(lg(2 ** qh * sum(e.values()) + Fraction(2 * 4 ** qh, 2 ** bits)))))
p = fields(228)
less = {k: lg(errors(dict(p, **{f: p[f] - 1}))[k]) for k, f in (("positions", "queries"), ("degree test", "eta"), ("points", "lp"), ("combinations", "rho"))}
print("control, set 228 with one fewer: " + ", ".join("%s %.1f" % kv for kv in less.items()))
assert min(less.values()) > -228

print()
print("4. The dealer's bounds, in deviations of an entry (first part, width 7.2; alpha of Table 3a of the proof)")
worst = [math.inf, math.inf]
for t, n, alpha in ((5, 7, 3.703), (6, 9, 4.836), (7, 10, 5.026), (8, 12, 6.701), (9, 13, 6.746), (11, 15, 6.828), (13, 19, 10.17),
                    (14, 20, 10.21), (17, 25, 13.63), (20, 20, 1)):
    scale = math.lcm(*range(1, n - t + 2))
    share = 2 ** 40 / (scale * 7.2 * math.sqrt(math.comb(n - 1, t - 1) * alpha))
    centre = 2 ** 36 / (7.2 * math.sqrt(math.comb(n, t - 1) * alpha + 100))
    worst = [min(worst[0], share), min(worst[1], centre)]
print("2^40 on a scaled share: 2^%.1f or more; 2^36 on u_0: 2^%.1f or more" % tuple(math.floor(10 * math.log2(x)) / 10 for x in worst))
assert min(worst) > 2 ** 14
