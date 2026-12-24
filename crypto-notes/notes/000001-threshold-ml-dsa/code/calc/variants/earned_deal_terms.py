"""Terms and margins of the dealer's link for earned responses (proofs/rime-earned-deal.md).

Run: python3 earned_deal_terms.py   (under a minute)

Part 1 bounds the chance that a try of the dealer fails on rows with no check. Part 2 sums the terms of the link that are no advantage.
Part 3 adds the terms of the link to the stored entries of calc/margins for a deal, by the programs there.
"""
import copy
import importlib
import os
import sys
from math import comb, log2, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
mg = importlib.import_module("_margins")
ok = []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


q, p = 8380417, 2**20 - 3
print("Part 1. A try of the dealer, as binary logarithms")
draw = log2(64*comb(60, 4)) - 4*36
check("one draw of Sample on 60 lanes fails under 2^-119 (%.2f); control: three ties would give %.1f" % (draw, log2(64*comb(60, 3)) - 3*36), -120 < draw < -119)
worst, record = -1e9, -1e9
for T, N in ((7, 10), (13, 19), (17, 25)):
    g = N - T + 1
    runs = -(-(N - 1)//(g - 1))
    count = N*(2 + (N - 1)*(g - 1) + (1 + runs)*892)
    mass = (1 + 2.0**-100)/sqrt(16*pi*N)
    lift = 256*log2(1 + q*mass**7)
    flat = 3 + log2(comb(1024, 127)) + 256*log2(127*8192/q) + lift
    real = (flat + N*2.0**-71.5/0.693)*(1 - 2.0**-14)
    shares = log2(7*(N + 1)) - 256*log2(p)
    matrix = log2(56*comb(298, 43)) + 43*log2((2**23 - q)/2**23)
    total = log2(count*2.0**-119 + 2.0**real + 2.0**shares + 2.0**matrix)
    worst, record = max(worst, total), max(record, real)
    print("   %d of %d: %d draws (2^%.2f), record %.1f (mean of q^r under %.2f), shares %.0f, matrix %.0f; a try %.2f" % (
        T, N, count, log2(count), real, 2**lift, shares, matrix, total))
check("a try fails under 2^-101 (%.2f), so Q_g < 1 + 2^-100" % worst, worst < -101)
check("the test of the record fails under 2^-216 (%.2f)" % record, record < -216)
check("pair keys and one run of step 5 cost under N^3 2^-257", all(comb(N, 2) + N*comb(N - 1, 2) + N <= N**3/2 for N in range(2, 33)))
check("control: with 192 values of t1 in place of 128 the count on the record is void",
      3 + log2(comb(1024, 191)) + 256*log2(191*8192/q) > 0)

print("\nPart 2. Terms with all advantages at zero")
for T, N in ((13, 19), (17, 25)):
    g = N - T + 1
    classical = lambda ask: log2(g*2.0**(ask - 174) + 2.0**-128 + 2.0**-256 + N**3*2.0**-257)
    print("   %d of %d, classical, Q_h = 2^128: %.2f at one ask, %.2f at 2^20; with no query: %.1f and %.1f" % (
        T, N, classical(0), classical(20), log2(g) - 174, log2(g) - 154))
    for ld in (40, 64):
        Q, D, n, t = 2.0**128, 2.0**ld, 2.0**104, lambda e: 2.0**-e
        B = lambda m, k: (2*sqrt(D*Q*m) + sqrt(3*n*m))**2*t(k/2)*t(k/2)
        col = 4*(2*sqrt(2*D*Q) + sqrt(n))**2*t(256)*(Q + n)*t(256)
        rest = col + B(g + 1, 512) + 4*B(n, 512) + N**3*t(257) + n*t(256)*n*t(256) + g*t(174)
        print("   quantum, Q = 2^128, n = 2^104, D = 2^%d: the pad %.2f times DQ 2^-256, all others %.1f" % (ld, B(1, 256)/(D*Q*t(256)), log2(rest)))

print("\nPart 3. Margins of the approval win beside a stock ML-DSA-65 key, on rows of proofs/rime-earned.md")
files = [os.path.join(mg.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = mg.load(files)
pr = {k: mg.Pricer(instances, designs, m) for k, m in mg.models().items()}


def linked(d, alone=False):
    """The stored entry for a deal, with the terms of the link beside it or alone. The count ask is the logarithm of the asks of a holder."""
    d, under = copy.deepcopy(d), {"sets": "adr"}
    d["id"] = ("alone-" if alone else "linked-") + d["id"]
    d["counts"].update(dealt=1, ask=0)
    terms = [dict(instance="mldsa-87", role="machinery", loss={"keys": "log2(g + 1)", "sets": "adr"}),
             dict(instance="mlkem-1024", role="machinery", loss={"hybrid": "log2(g) + ask", "sets": "adr"})]
    if d["model"] == "ROM":
        hashes, stat = ["Qh - 256", "2*Qh - 512"], ["own - 256"]
    else:
        hashes = ["b - 256", "b + log2(g + 1 + 4*2**Hn) - 512", "2 + 2*log2(2*sqrt(2*2**(D + Qh)) + 2**(Hn/2)) + s - 512"]
        stat = ["log2(3) + Hn - 256", "2*Hn - 512"]
    hashes = [dict(log2=x, short="link", under=under) for x in hashes]
    stat = [dict(log2=x, under=under) for x in stat + ["log2(g) + ask - 174", "3*log2(N) - 257"]]
    for key, new in (("terms", terms), ("hash", hashes), ("stat", stat)):
        d[key] = new if alone and key != "stat" else [] if alone else d[key] + new
    return d


margin = lambda d, model, **over: pr[model].level(d, over)[0] - mg.yardstick(pr[model], False)
entry = lambda model, row: next(x for x in designs if x["id"] == "rime-earned-groups" and x["model"] == model and not x.get("strong") and x["setting"].get("row") == row)


def three(row, form, **over):
    c, x = form(entry("ROM", row)), form(entry("QROM", row))
    return [margin(c, "gates", **over), margin(x, "q40", **over), margin(x, "q64", **over)]


show = lambda v: "%+.1f; %+.1f; %+.1f" % tuple(v)
same, alone = lambda d: d, lambda d: linked(d, True)
check("control, printed margins of row 14 for one run: %s" % show(three(14, same)), show(three(14, same)) == "+16.4; +16.3; +18.2")
print("row: gates; depth 2^40; depth 2^64 | one run | a deal on an ideal link | on the link at 1, 2^10 and 2^20 asks | online error at one ask and 2^20")
keep = True
for r in (13, 14):
    ideal, got = three(r, same, dealt=1), [three(r, linked, ask=a) for a in (0, 10, 20)]
    keep &= max(abs(x - y) for x, y in zip(ideal, got[0])) < 0.05
    print("%d | %s | %s | %s | %.1f, %.1f" % (r, show(three(r, same)), show(ideal), " and ".join(map(show, got)),
          pr["gates"].online(linked(entry("ROM", r)), dict(ask=0)), pr["gates"].online(linked(entry("ROM", r)), dict(ask=20))))
check("at one ask no margin moves by 0.05 bit", keep)
print("the terms of the link alone: at 1, 8, 2^10 and 2^20 asks | under the guess of the final set, at one ask")
for r in (13, 14):
    print("%d | %s | %s" % (r, " and ".join(show(three(r, alone, ask=a)) for a in (0, 3, 10, 20)), show(three(r, alone, Ad=1))))
print("under the guess of the final set: a deal on an ideal link | on the link at 1 and 2^10 asks")
for r in (13, 14):
    print("%d | %s | %s" % (r, show(three(r, same, dealt=1, Ad=1)), " and ".join(show(three(r, linked, Ad=1, ask=a)) for a in (0, 10))))
print("%d of %d checks hold" % (sum(ok), len(ok)))
