"""Bytes of the dealt check on the base's programs, for section 5 of proofs/pingo-wider-check.md, beside the counts of the wider scales.

Run: python3 dealt_programs_costs.py   (about two minutes)
"""
import _wider_check as W
from _dealt_costs import BASE, WIDER, blind, link, proof
from _dealt_present import *
from _pingo import HINTS, PS, STEP, WINDOW, GAUSS, cap, high, low, totals, z_rate, _fit
from _wider_check import at_rounds, exp, expm1, hull, other, sqrt

failed = []


def check(text, ok):
    print("ok  " if ok else "FAIL", text)
    failed.extend([] if ok else [text])


print("1. Controls: the printed proofs on the wider scales, with the blind counted at each prover and its second part at 13 of 25, at a rate of 32 (12 - a) / a bytes")
wider = lambda a, c: (proof(25, 12, a, 10, c, 1)[2] - blind(25, 12, a) + 32 * (12 - a) / a * 13 / 25) / 1000
for a, printed in ((1, 57.5), (2, 29.1), (4, 15.3), (6, 10.6)):
    check(f"a = {a}: {proof(25, 12, a, 10, WIDER, 1)[0]} listed values, {wider(a, WIDER):.1f} kB, printed {printed}", abs(wider(a, WIDER) - printed) < 0.06)
check(f"one entry more at a = 1 is seen: {wider(1, dict(WIDER, late=148)):.1f} kB", abs(wider(1, dict(WIDER, late=148)) - 57.5) > 0.06)
check("a keeper lists 561, 275, 165 and 165 elements of GF(32), as specs/glaze-helped-dealt.md prints", [blind(25, 12, a) for a in (1, 2, 4, 6)] == [ceil(x * 5 / 8) for x in (561, 275, 165, 165)])

print("2. T = 25, blocks of 10 attempts: a | listed values, keeper and other | kB of a proof: read by all; keeper, other, mean | wider scales, mean | kB of the pool's deal and link for 100 blocks; for 5")
for a in (1, 2, 4, 6):
    k, o, ok, oo = proof(25, 12, a, 10, BASE, 1), proof(25, 12, a, 10, BASE, 0), proof(25, 12, a, 10, WIDER, 1), proof(25, 12, a, 10, WIDER, 0)
    print(f"   {a} | {k[0]}, {o[0]} | {k[1] / 1e3:.2f}; {k[2] / 1e3:.2f}, {o[2] / 1e3:.2f}, {(13 * k[2] + 12 * o[2]) / 25e3:.2f} | {(13 * ok[2] + 12 * oo[2]) / 25e3:.2f} | {link(25, 12, a, 100, BASE) / 1e3:.0f}; {link(25, 12, a, 5, BASE) / 1e3:.0f}")
print(f"   Answer: {62 * 13} bytes beside the response")


def fit(T, f, variance, rests, bits, first, second, over):
    """B, level, chain and the lack on the integers, by the base's rules, at this margin."""
    v1, v2 = first**2 / T, second**2 / T - 4.0**(23 - bits) / 12
    one, two = 1280 * GAUSS[0]**2 / v1, 1536 * GAUSS[1]**2 / v2
    b = ceil(1e4 * sqrt(49 * variance * cap(one / (one + two), 0.02 / rests) * (one + two) * 1.002 / (1 - max(1200**2 / v2, 32 * 1183**2 / v1)))) / 1e4
    sums = totals(T, f, b, over(b))
    top = next(x / 100 for x in range(100, 800) if max(high(u, x / 100) for u, _ in sums) * 2.0**72 <= 0.265)
    n = next(n for n in range(8, 40) if max(low(d, top, n) for _, d in sums) * 2.0**72 <= 0.01)
    passes = HINTS(second) * z_rate(PS, first) - _fit.MARGIN
    return dict(b=b, top=top, n=n, passes=passes, ratio=sqrt(v1 / v2), z=(1 + 1e-5) * 2.0**72 * max(high(u, top) + low(d, top, n) for u, d in sums), attempts=exp(top) / -expm1(-WINDOW) / passes)


print("3. 13 of 25 on teams of one, in the session model of wider_check_costs.py with its coin: bits | deviations | ratio | B | level | chain | attempts | 2^72 (Z - 1) | kB sent at 4.5; 5; 6; 8 rounds, a = 4 | received at 5 | sent at 5 for a = 1, 2, 6")
W.LATER, W.FOLD = BASE["late"], BASE["fold"]
for bits, first, second, over, name in ((11, 120000, 21750, margin, ""), (11, 120000, 21250, margin, ""), (11, 120000, 21750, W.dealt_margin, ", margin of the wider scales"), (10, 117500, 22500, margin, ""), (10, 120000, 23000, margin, "")):
    r = fit(25, 12, 1.01 / 13, 25, bits, first, second, over)
    pts = {a: hull(W.Design(25, 12, 25, a=a, kappas=1, gates=False).schedules(r["top"], r["passes"], r["n"], bits)) for a in (4, 1, 2, 6)}
    print(f"   {bits}{name} | {first:,}; {second:,} | {r['ratio']:.2f} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | {r['attempts']:.1f} | {r['z']:.3f} | "
          + "; ".join(f"{at_rounds(pts[4], x):.1f}" for x in (4.5, 5, 6, 8)) + f" | {other(pts[4], 5, 3):.0f} | " + ", ".join(f"{at_rounds(pts[a], 5):.1f}" for a in (1, 2, 6)), flush=True)
    check("the row keeps B, the ratio of widths and the lack", r["b"] <= MOST and r["ratio"] < 6.21 and r["z"] + 25 * 2.0**-14 <= 0.28)
raise SystemExit(bool(failed))
