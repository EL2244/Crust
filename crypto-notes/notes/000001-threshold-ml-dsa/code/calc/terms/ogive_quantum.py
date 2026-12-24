# Figures of proofs/ogive-quantum.md (sections 2 and 9) and proofs/lower-bounds/opaque-tokens.md (Corollaries 3 and 4).
# Command, from code/: python3 calc/terms/ogive_quantum.py   (a few seconds)
# The terms are those of Theorems 1 and 2 as in security/ogive-quantum.py, with Qp and three advantages free. Part 1 compares them with its output.
# Prices are read from margins/tables.out. Each line that starts with ok is a test of a figure on a page.
import re
import sys
from decimal import Decimal as Dec, getcontext
from math import comb
from pathlib import Path

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
CALC = Path(__file__).resolve().parent.parent
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(x.ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
DEG = (30, 44, 44, 42, 44)  # Theorem 1
ORDER = {3: 128, 5: 128, 13: 96}  # security/ogive-quantum.py
bad = 0


def check(ok, text):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + text)


def total(form, N, lQ, lD, lrun=None, lp=66, ln=90, keys=False):
    """The bound of section 2 with MLWE and ST at 0. lrun = None is one run at each honest party.
    keys: 4 D Q 2^-256 for the PRF and twice this for EUF and CCA, in the place of 0."""
    three, h = form == "three", N - 1
    Q, D, n, Qp, Qa = P(lQ), P(min(lD, lQ)), P(ln), P(lp), P(70) if three else 12 * P(64)
    run = Dec(h) if lrun is None else P(lrun)
    G, s, n1, d = run / h, Q + n, n + P(25) * Qa, P(-512)
    prf = 4 * D * Q / P(256) if keys else Dec(0)
    euf = cca = 2 * prf
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    R = lambda kappa: 2 * PI * rt(6 * s / P(kappa)) * (2 * rt(D * Q) + n)

    def chain(e, nu):
        A = 2 * rt(D * Q) * (rt(e) + rt((nu * nu + nu + 2) * s * d)) + n * rt((nu + 1) * s * d)
        return (A + rt(n * e + 2 * A * rt(n * e))) ** 2

    once = h * euf + 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s * d + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(254) + (G * Qp) ** 2 / P(385)
    e0 = Dec("1.01") * run / P(256)
    erun = (comb(N, 2) + 1) * prf + B(h, 256) + B(max(1, N - 3) if three else 1, 256) + B(h * N, 512) + run / P(256) + N * N / P(511)
    rp = 3 * rt((Q + n1) * Qa / P(600))
    if three:
        u = 3 * 4096
        lead = chain(Dec("1.01") / P(256), 2) + sum(chain(x / (P(256) - P(16)), j + 3) for j, x in enumerate(DEG))
        sign = 2 * B(1, 256) + 11 * n / P(256) + s * Qp * d + lead
        late = Dec(0) if N == 3 else (2 * (1 + rt(u)) * rt(D * Q) + (1 + rt(2) * u) * rt(s) + rt(u * n)) / P(128)
        x = late + 2 * rt(3 * D * Q / P(256)) + R(512) + rt(s * Qp * d)
        core = rp + 4 * Qa / P(200) + Dec("1.6") * ((1 + P(-34)) * Qa * (P(-197) + P(-680))) ** (1 - Dec(1) / ORDER[N])
    else:
        sign = B(1, 256) + (2 * rt(32 * D * Q) + rt(264 * n)) ** 2 / P(256) + (5 * n + 1) / P(256) + Qp ** 17 / P(1328) + 68 * s * n * d
        x = 2 * rt(Dec("1.01") * D * Q / P(256)) + 67 * rt(s * n * d) + R(512) + 2 * R(432)
        core = rp + Dec("1.5") * ((1 + P(-34)) * Qa * (P(-443) + P(-680))) ** (1 - Dec(1) / 4080)
    Z = P(-219) + P(-230) + P(-540) + Dec("1.003") * core ** (1 - P(-14))
    return lg(once + (rt(2 * n * e0 + (h - 1) * run * cca + G * (erun + sign + Z)) + 2 * rt(D * Q * e0) + rt(G) * x) ** 2)


def first(test, lo, hi):
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if test(mid) else (mid, hi)
    return hi


price = lambda lQ, lD: 2 + lQ + lD - 225.35  # log2 of 4 D Q / 2^225.35, as in security/ogive-quantum.py
RANGE = [(112 + (223.35 - lD - 112) * i / 20, lD) for lD in (32, 40, 64, 96) for i in range(21)]  # the range of section 2, on the grid of that script

print("1. Control: the sums of security/ogive-quantum.out")
rows = re.findall(r"^(three|pairs), (\d+), (one each|2\^24), (\d+): .*, (-[\d.]+), 2\^[\d.]+$", (CALC / "security/ogive-quantum.out").read_text(), re.M)
ROWS = [(f, int(N), None if r == "one each" else 24, int(D), float(t)) for f, N, r, D, t in rows]
check(len(ROWS) == 14 and all(f"{total(f, N, 128, D, r):.1f}" == f"{t:.1f}" for f, N, r, D, t in ROWS), f"with Qp = 2^66 and no advantage all {len(ROWS)} sums come out")

print("\n2. ogive-quantum.md, section 2: ML-DSA-87, ML-KEM-1024 and the PRF put in, Q = 2^128, one run at each party")
text = (CALC / "margins/tables.out").read_text().split("### Reserves")[1].replace("\u2212", "-")
reserve = lambda name: [float(x) for x in re.search(rf"^\| {name} \|(.*)\|$", text, re.M).group(1).split("|")[3:5]]
for name in ("ML-KEM-1024", "ML-DSA-87"):
    off = [k - x for k, x in zip(reserve("a 256-bit key"), reserve(name))]
    check(all(abs(x) < 1 for x in off), f"{name} lies {off[0]:.1f} and {off[1]:.1f} bit under a 256-bit key at D = 2^40 and 2^64 (page: within one bit)")
for form, N, rise, gap in (("three", 3, None, 16), ("three", 5, None, 16), ("three", 13, None, 16), ("pairs", 4, "0.5", 20), ("pairs", 16, "2.5", 20)):
    up = [total(form, N, 128, D, keys=True) - total(form, N, 128, D) for D in (40, 64)]
    under = [price(128, D) - total(form, N, 128, D, keys=True) for D in (40, 64)]
    ok = all((x < 0.2 if rise is None else f"{x:.1f}" == rise) for x in up) and min(under) >= gap
    check(ok, f"{form}, N = {N}: the sum rises by {up[0]:.2f} and {up[1]:.2f} bit and lies {under[0]:.1f} and {under[1]:.1f} under the price (page: {rise or 'under 0.2'}; {gap})")
up = [total("pairs", N, 128, 40, keys=True) - total("pairs", N, 128, 40) for N in range(4, 17)]
check(up == sorted(up), "pairs, N = 4 to 16: the rise grows with N")
for form, Ns, page in (("three", (3, 5, 13), 141), ("pairs", (4, 16), 114)):
    top = min(first(lambda x: total(form, N, q, D, ln=x, keys=True) >= price(q, D), 90.0, 200.0) for N in Ns for q, D in ((128, 40), (128, 32), (112, 32)))
    check(top >= page, f"{form}: at the points of security/ogive-quantum.py the sum with these terms meets the price from n = 2^{top:.1f} (page: up to roughly 2^{page})")

print("\n3. ogive-quantum.md, section 9: the range of Qp among two pairs")
move = max(total(f, N, 128, D, r, lp=73) - total(f, N, 128, D, r) for f, N, r, D, _ in ROWS)
check(move < 0.02, f"at Qp = 2^73 the sums move by at most {move:.3f} bit (page: under 0.02)")
for N in (4, 16):
    meet = first(lambda x: total("pairs", N, 128, 40, lp=x) >= price(128, 40), 66.0, 90.0)
    worst = min(first(lambda x: total("pairs", N, q, D, lp=x) >= price(q, D), 66.0, 90.0) for q, D in RANGE)
    void = first(lambda x: total("pairs", N, 128, 40, lp=x) >= 0, 66.0, 90.0)
    check(all(abs(x - y) < 0.06 for x, y in zip((meet, worst, void), (74.9, 73.4, 78.1))),
          f"N = {N}, one run each: meets the price from 2^{meet:.2f} at Q = 2^128, D = 2^40, from 2^{worst:.2f} at the worst point, passes 1 from 2^{void:.2f} (page: 74.9, 73.4, 78.1)")

print("\n4. opaque-tokens.md, Corollary 3: Qs = 2^30, Qh = 2^64, l = 2^25,000, an attempt accepted with chance 0.0629 (low-bits.md, the count)")
gamma = lambda Qh, l, B: Qh * (P(-256) + P(-512)) + 2 * l * B / P(25600)
for B, miss, page in ((814, -76, -45), (13107, -1228, -148)):
    count = lg((1 - Dec("0.0629")) ** B)
    loss = lg(P(30) * (P(miss) + (13107 + 2) * P(64 - 256) + gamma(P(64), P(25000), 13107)))
    check(count < miss and loss < page, f"{B} attempts all miss with chance 2^{count:.1f} (page: {miss}); with this term the loss at B = 13,107 is 2^{loss:.1f} (page: under {page})")

print("\n5. opaque-tokens.md, Corollary 4: nA = nB = 2^64, error 2^-10, 400 nA nB / error^2 calls (enrolment.md, Theorem 1 (b))")
own = P(64)  # calls of the experiment, as in Corollary 3, which also bound the own keys
Q = 400 * P(128) / P(-20)
calls = 6 * 5 + 4  # verification of ML-DSA-65: 30 entries of the matrix, tr, mu, the challenge and its expansion
Qh = calls * Q + own
theta = Qh ** 2 / P(385) + own ** 2 / P(256)
check(lg(Q) < 156.7, f"Q = 2^{lg(Q):.2f} (page: under 156.7)")
check(calls == 34 and lg(Qh) < 161.8 and lg(theta) < -61, f"{calls} calls a test: Qh = 2^{lg(Qh):.2f}, theta = 2^{lg(theta):.1f} (page: 34, under 161.8, under -61)")
term = lg(P(30) * gamma(Q + own, (Q + 1) * P(24000), 13107))
check(term < -69, f"Qs gamma at Qs = 2^30, Q more calls and the count (Q + 1) 2^24,000 is 2^{term:.1f} (page: under -69)")
check(abs(lg(P("192.5") ** 2 / P(385))) < 1e-9, "the bound in (d) is 1 at Qh = 2^192.5")
print(f"\n{bad} checks failed")
sys.exit(bad > 0)
