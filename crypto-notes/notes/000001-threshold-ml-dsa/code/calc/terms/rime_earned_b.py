"""Figures in the prose of six proofs on Rime: the check, renewal and bound sessions of earned responses, Rime in turns, second committees and quantum queries.

Run: python3 rime_earned_b.py
All figures are log2 unless a label says otherwise. Each is a term of a theorem at the counts of its page. Nothing is priced here:
reserves and plateaus are read from margins/tables.out, and searches for a secret take the forms that the pages state.
A line ends in ok if the value meets the figure that the page prints.
"""
import json
import re
import sys
from decimal import Decimal as Dec, getcontext
from math import comb
from pathlib import Path

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
calc, held = Path(__file__).resolve().parent.parent, []
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: Dec(x).ln() / Dec(2).ln()
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
read = lambda name: (calc / name).read_text().replace("\u2212", "-")


def near(label, value, printed):
    """The value rounds to the printed figure."""
    places = len(printed.partition(".")[2])
    holds(f"{label}: {value:.{places + 2}f}, printed {printed}", abs(Dec(value) - Dec(printed)) <= Dec(10) ** -places / 2)


def holds(label, ok):
    held.append(bool(ok))
    print(f"  {label}: {'ok' if ok else 'FAIL'}")


def root(f, lo, hi):
    """The point where the rising function f passes 0."""
    lo, hi = Dec(lo), Dec(hi)
    for _ in range(30):
        lo, hi = (lo, (lo + hi) / 2) if f((lo + hi) / 2) >= 0 else ((lo + hi) / 2, hi)
    return hi


tables = read("margins/tables.out")
cells = lambda name, after: [x.strip() for x in next(y for y in tables.split(after)[1].splitlines() if y.startswith(f"| {name} |")).split("|")[2:-1]]
kem, key = ([Dec(x) for x in cells(name, "### Reserves")] for name in ("ML-KEM-1024", "a 256-bit key"))

print("rime-earned-renewal.md, section 4: starts on a list with a check. Rows from _earned_sets_rows.json of earned_nearer_sets_check.py, where pp is the chance that all 25 places pass")
rows = json.loads(next(calc.glob("*/_earned_sets_rows.json")).read_text(), parse_float=Dec).values()
two, level = ([1 - r["pp"] for r in rows if (r["L"] == 2) == x] for x in (True, False))
low, high = [x for x in two if x < Dec("0.1")], [x for x in two if x >= Dec("0.1")]
holds(f"rows at two bits: {len(two)}, of which {len(high)} fail as often as rows at the level", (len(two), len(high)) == (31, 4) and min(level) <= min(high) and max(high) <= max(level))
near("chance that a place fails, the 27 rows at two bits, largest (not log2)", max(low), "0.046")
near("the same, the four other rows and the rows at the level", max(high + level), "0.162")
near("rime-earned-nearer.md, the check on all sets: chance that all pass, the 27 rows at two bits, least", 1 - max(low), "0.95")
near("the same, largest", 1 - min(low), "0.96")
holds("the same, the four other rows and the rows at the level: each rounds to 0.84", all(abs(1 - x - Dec("0.84")) <= Dec("0.005") for x in high + level))
for phi, starts, printed in (("0.1", 16, "2.2"), (max(low), 16, "1.0"), (max(level), 16, "3.5"), ("0.1", 64, "8.8")):
    near(f"bits for {starts} starts at the chance {Dec(phi):.3f}", starts * lg(1 + Dec(phi)), printed)
holds(f"keys of F for a name at 25 places, N + C(N, 2) = {25 + comb(25, 2)}; reserve in gates {key[2]}", 25 + comb(25, 2) == 325 and key[2] == Dec("70.2"))

print("rime-earned-together.md, section 7: terms of the key at 17 of 25, one run on small groups, from Table 2 there and Table Q1 of rime-earned-properties.md")
T, N = 17, 25
g = N - T + 1
over = lambda count: lg(sum(comb(N, f) * Dec(N - f) / g * count(N - f) for f in range(T)))
a, b = over(lambda h: h * (h - 1)), over(lambda h: g + comb(h, 2))
near("ML-KEM-1024 under Theorem 3 (b)", a, "32.8")
near("ML-KEM-1024 under Theorem 2, C(N, T - 1) g (g - 1)", lg(comb(N, T - 1) * g * (g - 1)), "27.1")
near("keys of F under Theorem 3 (b), g + C(h0, 2) keys", b, "31.9")
holds(f"both pass the reserves at the depth 2^64, {kem[4]} and {key[4]}, and stay under those at 2^40, {kem[3]} and {key[3]}",
      a > kem[4] and b > key[4] and a < kem[3] and b < key[3] and min(kem[3], key[3]) > 52)

print("rime-in-turns.md, section 3: the rest of Theorem 1 (a), from Table 3 of rime.md at C empty, Qh = 2^128, Qrun = Qg = 2^24, Qoff = 2^92, Qc = 2^68, Qa <= 2^80")


def rest(N, Qh=P(128), run=P(24), off=P(92), Qc=P(68), Qa=P(80)):
    once = off ** 2 / P(385) + 3 * Qh ** 2 / P(513) + (run ** 2 + N * Qh + (N + Dec("0.01")) * Qh * run) / P(256)
    core = Qa * (Qh + 8 * Qa) * 2 / P(6000) + P("0.58") * ((1 + P(-34)) * Qa / P(443)) ** (1 - Dec(1) / 4080)
    return once + run * (Qh / P(256) + N * N / P(512) + Qc * Qh / P(384) + Qh / P(256) + P(-219) + P(-540) + Dec("1.011") * core ** (1 - P(-14)))


holds("the rest is under (N + 2.02) 2^-104 for N from 3 to 25", all(rest(N) < (N + Dec("2.02")) / P(104) for N in range(3, 26)))
holds("control, it is not under (N + 2) 2^-104", all(rest(N) > (N + 2) / P(104) for N in range(3, 26)))
for label, x, printed in (("N = 5", rest(5), -101), ("N = 25", rest(25), -99), ("N = 25, times C(25, 2) for Corollary 2", comb(25, 2) * rest(25), -91)):
    holds(f"{label}: {lg(x):.2f}, printed under 2^{printed}", printed - 1 < lg(x) < printed)
holds(f"keys of F at N = 25, C(N + 1, 2) + 1 = {comb(26, 2) + 1}", comb(26, 2) + 1 == 326)
near("the PRF terms at a search for 32 bytes, 326 Qg Qh 2^-256", lg(326 * P(24 + 128 - 256)), "-95.7")
print("rime-in-turns.md, section 5: a key passes on f + 1 teams if each piece passes. Rates of one draw from rime/_variant_rates.txt, suite 5 (not log2)")
rates = {int(t): Dec(x) / Dec(y) for t, x, y in re.findall(r"^5 \| (\d) \1 \| pieces (\d+) of (\d+)", read("rime/_variant_rates.txt"), re.M)}
for t, printed in ((2, "0.82"), (3, "0.72"), (4, "0.67"), (5, "0.42")):
    near(f"{t} teams", rates[t] ** t, printed)

print("second-committees-rime-nunatak.md, section 1.7: 3 of 5, Q = Qh = 2^128, D = 2^40, nK = 16, nL = 2^20, c = 16, Qrun = 2^24")
search = P(2 + 40 + 128 - 256)  # 4 D Q 2^-256
cell = 16 * P(20) * 16  # nK nL c
small = {x[0]: Dec(x[1]) for x in re.findall(r"^(\d of \d), depth 2\^40: \S+ \S+ (\S+)$", read("security/second-committees-rime-reset.out"), re.M)}
near("a key of F in Theorem 1.1, game R, (N + 1) Qrun searches", lg(6 * P(24) * search), "-59.4")
near("the same in Theorem 1.2, times nK", lg(16 * 6 * P(24) * search), "-55.4")
three = [lg(cell * P(128 - 225)), lg(cell * 16 * P(128 - 256)), lg((comb(6, 2) + 1) * cell * P(128 - 256))]
for label, x, printed in zip(("search over challenges", "ML-KEM message, c challenges", "key of F, C(6, 2) + 1 keys"), three, ("-69", "-96", "-96")):
    near(f"Theorem 1.3, {label}", x, printed)
holds(f"all three lie above the small terms, {small['3 of 5']} in security/second-committees-rime-reset.out", min(three) > small["3 of 5"])
floor = lg(rt(P(31) / (256 * P(256))))
holds(f"floor for F from 2^31 bits of advice (counted-reductions.md, limit 2): {floor:.1f}; in Theorem 1.3 {floor + lg(16 * cell):.1f}, printed about -84", abs(floor + lg(16 * cell) + 84) < 1)
plateau = Dec(re.search(r"\{(-\d+)\}", cells("Rime", "### Counted")[-1])[1])
factor = lg(sum(comb(5, j) for j in range(5)) * P(24))
near("nK nL c at 5 of 5", factor, "29")
near(f"the plateau of Table 12 of the margins, {plateau}, times this factor", plateau + factor, "-50")
holds(f"it lies above the small terms, {small['5 of 5']}, and the search over challenges, {factor + 128 - 225:.1f}", plateau + factor > max(small["5 of 5"], factor + 128 - 225))
sent = lg(3 * P(20) * P(64) * 5 * 4)
near("messages: three keys, 2^20 descriptions, 2^64 sessions, five signers, four steps", sent, "90")
near("the plateau there, a bit for each doubling from 2^72 on", plateau + factor + sent - 72, "-32")

print("second-committees-rime-nunatak.md, section 2.6: Table 2.3 from security/second-committees-ramp.out; R = 1, 1, 2^16/25, 2^16/25, 25")
lines = [[Dec(x) for x in y] for y in re.findall(r"\| (\S+) \| 2\^40: (\S+), (\S+); (\S+), (\S+);", read("security/second-committees-ramp.out"))]
R, stock = (1, 1, P(16) / 25, P(16) / 25, 25), lg(P(2 + 40 + 128 - 225))
near("the search over challenges for a stock key, 4 D Q 2^-225", stock, "-55.0")
holds("these R give the stored column of the search", len(lines) == 5 and all(abs(stock + lg(r) - x[2]) < Dec("0.06") for r, x in zip(R, lines)))
holds("above the stock figure lie the static sum of line 5 and the adaptive sums of lines 2 to 5",
      [x[1] > stock for x in lines] == [False] * 4 + [True] and [x[3] > stock for x in lines] == [False] + [True] * 4)
for i, printed in ((0, "-97.0"), (2, "-85.6"), (4, "-92.4")):
    near(f"the classical search Qh R 2^-225 in line {i + 1}", lg(R[i] * P(128 - 225)), printed)
holds("the classical terms paid once lie above it in line 5 alone", [x[0] > lg(r * P(128 - 225)) for r, x in zip(R, lines)] == [False] * 4 + [True])

print("rime-quantum.md, sections 2 and 5: Theorem 1 at Q = 2^128, Qc = 2^68, Qs = 2^64, worst f, as in security/rime-quantum.py, with adv for each of CCA, PRF and EUF")


def terms(T, N, f, K, lD, ln, run, G, adv, fresh, bad):
    Q, D, n, Qc, Qa, h, k = P(128), P(lD), P(ln), P(68), P(64) * K, N - f, T - 1
    G, s, ng, adv = max(Dec(1), min(G, run / h)), Q + n, max(P(10) * run, Dec(N * N)), adv * 4 * D * Q / P(256)
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * ng * m)) ** 2 / P(kappa)
    once = h * adv + 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512) + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(255) + (G * Qc) ** 2 / P(385)
    e0, sd = Dec("1.01") * run / P(256), Qc / P(384)
    erun = (comb(h + 1, 2) + 1) * adv + B(h, 256) + B(1, 256) + B(h * N, 512) + run / P(256) + N * N / P(511) + 3 * n * sd
    pad = 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * 2331 * Qa / P(fresh) * (1 + P(-108)))
    core = rp + P("0.58") * ((1 + P(-34)) * (Qa * P(-442) + P(-bad) + Dec("2.69") * rp)) ** (1 - Dec(1) / 4080)
    Z = P(-bad) + P(-540) + Dec("1.011") * core ** (1 - P(-14))
    under = 2 * ng * e0 + (h - 1) * run * adv + G * (erun + Z)
    return once + (rt(under) + 2 * rt(D * Q * e0) + rt(G) * (2 * rt(D * Q * sd) + pad)) ** 2, G * pad ** 2


def worst(T, N, K, lD, run, G=1, ln=90, adv=0, fresh=6000, bad=219, part=0):
    return max(lg(terms(T, N, f, K, lD, ln, Dec(run), Dec(G), adv, fresh, bad)[part]) for f in range(T))


table = ((2, 3, 14, 40, 3, 1), (3, 5, 75, 40, 5, 1), (5, 5, 244, 40, 5, 1), (3, 5, 75, 64, 5, 1), (5, 5, 244, 64, 5, 1),
         (5, 5, 244, 40, P(24), P(24)), (5, 5, 244, 64, P(24), P(24)))
name = lambda r: f"{r[0]} of {r[1]}, {'one run each' if r[5] == 1 else '2^24 runs'}, depth 2^{r[3]}"
stored = [Dec(x) for x in re.findall(r", (\S+), 2\^[\d.]+$", read("security/rime-quantum.out"), re.M)]
holds("control, with no advantage the sums are those of security/rime-quantum.out", all(abs(worst(*r) - stored[i]) < Dec("0.06") for r, i in zip(table, (0, 4, 8, 5, 9, 10, 11))))
moved = lambda ln: max(worst(*r, ln=ln) - worst(*r) for r in table)
holds(f"Table 2, the most that a sum moves at n = 2^134: {moved(134):.2f} bit, printed under 0.1; control, at 2^136 {moved(136):.2f}", moved(134) < Dec("0.1") < moved(136))
for r, printed in zip(table, ("168", "167", "166", "167", "166", "158", "158")):
    near(f"the n at which the term of Small range passes 1, {name(r)}", root(lambda x: worst(*r, ln=x, part=1), 140, 180), printed)
for r, printed in zip(table, ("-80.7", "-79.6", "-79.6", "-55.6", "-55.6", "-58.1", "-34.1")):
    near(f"the sum with adv = 4 D Q 2^-256, {name(r)}", worst(*r, adv=1), printed)
among = 2 + 168 - lg(comb(256, 49) * 2 ** 49)
print(f"  the search among the challenges of ML-DSA-65, 4 D Q / (C(256, 49) 2^49) at D = 2^40: {among:.2f}")
gap = lambda x, adv: among - worst(3, 5, 75, 40, P(x), adv=adv)
near("gap at 3 of 5, Qg = 1, one run each", gap(lg(5), 0), "26")
near("gap at 2^24 runs", gap(24, 0), "6.6")
closes = root(lambda x: -gap(x, 0), 20, 40)
holds(f"it closes at 2^{closes:.2f} runs, printed before 2^31", 30 < closes < 31)
near("gap at 2^24 runs with adv", gap(24, 1), "3.5")
near("it closes at log2 runs", root(lambda x: -gap(x, 1), 20, 40), "27.5")
for T, N, printed in ((2, 3, "6.3"), (3, 5, "7.4"), (5, 5, "7.4"), (2, 10, "9.1")):
    near(f"ML-DSA-87, one key, depth 2^40, the sum with adv above 4 D Q / 2^257, {T} of {N}", worst(T, N, 244, 40, N, adv=1, fresh=8000, bad=290) - (2 + 168 - 257), printed)

print(f"{sum(held)} of {len(held)} checks hold")
sys.exit(0 if all(held) else 1)
