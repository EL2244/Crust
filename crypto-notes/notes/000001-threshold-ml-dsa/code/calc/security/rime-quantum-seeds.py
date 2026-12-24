# Terms and checks for the sections of proofs/rime-quantum.md on keys from seeds, repair, estimates, the open form,
# and renewal. Command, from code/: python3 calc/security/rime-quantum-seeds.py
# Part 1 prints the small terms. Part 2 checks constants. Part 3 sets a bound beside a generic search.
# Part 4 counts two steps exactly on toys. Each check has a control that must fail.
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import product
from math import asin, comb, exp, log2, sin, sqrt

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(x.ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
q = 8380417


def terms(form, T, N, f, K, lQ, lD, G=1, repairs=1, gens=1, pf=-12, ln=90, lc=68, ls=64, search=True):
    """All advantages are 0, and failures of ML-KEM are left out. The second notion at the worst row:
    e^(Lambda/a) < 2^0.6 and 1 + 1/(M - 1) < 2.69. Each honest party makes G runs."""
    Q, D, n, Qc, Qs = P(lQ), P(lD), P(ln), P(lc), P(ls)
    h, s, Qa = N - f, Q + n, Qs * K
    run, seeds = Dec(G * h), form != "open"
    Qr, Qk, dev = (Dec(repairs * (N + 1)), Dec(repairs * (N - 1)), Dec(repairs)) if seeds else (Dec(0), Dec(0), Dec(0))
    if gens > 1:  # one resharing for each further generation: N new devices, T helpers for each
        dev = dev + (gens - 1) * N
        Qr, Qk = Qr + (gens - 1) * N * (T + 4), dev * N
    ng, L = P(13) * (run + Qr), comb(h, T - 1 - f) if seeds else 1
    on = 1 if search else 0
    B = lambda m, kappa: (2 * rt(D * Q * m) * (on if kappa == 256 else 1) + rt(3 * ng * m)) ** 2 / P(kappa)
    sr = lambda k: 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    once = col + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(255) + (G * Qc) ** 2 / P(385)
    if seeds:
        once += L * run ** 2 / P(257) + B(dev + Qk, 256) + B(N * Qr, 512) + n / P(511)
    e0, sd = Dec("1.01") * run / P(256), Qc / P(384)
    erun = B(h - 1 if seeds else h, 256) + B(1, 256) + B(h * N, 512) + L * run / P(256) + N * N / P(511) + 3 * n * sd
    erun += 2 * (gens - 1) * B(1, 256) + (gens * P(-160) + Qr / P(512) if gens > 1 else 0) + (0 if seeds else Qc * Qs / P(512))
    x0, x1 = on * 2 * rt(D * Q * e0), 2 * rt(D * Q * sd) + sr(1 if seeds else T - 1)
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * 2331 * Qa / P(6000 if seeds else 4557) * (1 + P(-108)))
    inner = Qa * P(-442) + P(-219) + Dec("2.69") * rp + (G * P(-303) if seeds else 0)
    Z = P(-219) + P(-540) + Dec("1.05") * (rp + P("0.6") * inner ** (1 - Dec(1) / 4080)) ** (1 - P(-14))
    if form == "open":
        Z = (Z + Qs * T * (K + 4) * P(-241)) / Dec("0.83")
    total = once + (rt(2 * ng * e0 + G * (erun + gens * Z)) + x0 + rt(G) * x1) ** 2
    return dict(once=once, run=G * erun, x0=x0 * x0 + P(-999), rp=rp, total=total)


def void(*a, **k):
    lo, hi = 64.0, 260.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if terms(*a[:5], mid, min(a[5], mid), **k)["total"] >= 1 else (mid, hi)
    return hi


print("Part 1. log2 of the small terms at Q = 2^128, n = 2^90, Qc = 2^68, Qs = 2^64, worst f, one repair")
print("form, T of N, runs of a party, generations, log2 D: once, Qg run, x0^2, total, void from")
for form, T, N, K, G, gens in (("seeds", 3, 5, 28, 1, 1), ("seeds", 7, 10, 480, 1, 1), ("open", 3, 5, 52, 1, 1),
                               ("seeds", 3, 5, 40, 1, 4)):
    for lD in (40, 64):
        f = max(range(T), key=lambda f: terms(form, T, N, f, K, 128, lD, G=G, gens=gens)["total"])
        t = terms(form, T, N, f, K, 128, lD, G=G, gens=gens)
        print(f"{form}, {T} of {N}, {G}, {gens}, {lD}: " + ", ".join(f"{lg(t[x]):.1f}" for x in ("once", "run", "x0", "total"))
              + f", 2^{void(form, T, N, f, K, lD, G=G, gens=gens):.1f}")

print("\nPart 2. Constants")
fr = lambda *parts: 64 + sum(8 + p for p in parts)
shown = {"coin": fr(64, 2, 32), "image, commit": fr(64, 2, 48), "open commit": fr(64, 2, 2, 48), "nonce-seed, coin-seed": fr(64, 2, 2, 48),
         "identifier in round 1": fr(64, 2, 32), "piece/key": fr(32, 64, 2), "piece": fr(64, 2, 1), "estimate": fr(64)}
shown.update({f"pair, {e} seeds": fr(64, 2, *[32] * e) for e in range(1, 85)})
print("lengths:", {k: v for k, v in shown.items() if not k.startswith("pair")}, "; pair: 146 + 40 e")
for name, used in (("ML-DSA-65", (48, 832)), ("ML-DSA-87", (64, 1088)), ("control", (212,))):
    print(f"no shown or refreshed input has a length among {used} ({name}): {(must_fail if 'control' in name else word)(not set(shown.values()) & set(used))}")

ROWS = {7: [(3, 5, 1990, 1, 0), (4, 5, 1075, 0, 1), (4, 7, 1852, 1, 0), (5, 7, 2033, 1, 1), (5, 9, 1617, 1, 0), (6, 9, 1796, 1, 0), (7, 10, 1685, 1, 1)],
        8: [(4, 7, 350, 1, 0), (5, 7, 465, 1, 0), (5, 8, 350, 1, 0), (6, 8, 465, 1, 0), (5, 9, 327, 1, 0), (6, 9, 350, 1, 0), (7, 10, 350, 1, 0)],
        9: [(2, 3, 552, 0, 0), (2, 2, 557, 0, 0), (3, 5, 599, 0, 0)]}  # T, N, vp2, pair estimates, own estimates
top = lambda v: 1 / sum(exp(-x * x / (2 * v)) for x in range(-200, 201))
for suite, size in ((7, 1536), (8, 2048), (9, 1536)):
    bits = min(-size * log2(top(r[2] / 256)) for r in ROWS[suite])
    print(f"suite {suite}: a guess of the hidden image has chance 2^-{bits:.0f}, under 2^-512: {word(bits > 520)}")
print(f"control, a second part of variance 0.1 in 1,536 places: {must_fail(-1536 * log2(top(0.1)) > 520)}")
bare = lambda T, N, pair, own: pair * comb(N - T + 1, 2) + own * (N - T + 1)
most = max(bare(T, N, p, o) for s in (7, 8) for T, N, _, p, o in ROWS[s])
print(f"estimates that hold the hidden piece: at most {most}, at most ten: {word(most <= 10)}; control 5 of 10: {must_fail(bare(5, 10, 1, 0) <= 10)}")


def calls(T, N):
    """Different inputs under the key labels: one run with keys from seeds and locks, and one call of Restore."""
    held, shared = comb(N - 1, T - 1), comb(N - 2, T - 1)
    run = 4 + (5 + N - 1) + (2 + held) + N + (N - 1) + N * (N - 1) // 2 + (N - 1) + 1 + 5 * (N - 1) + held + N
    return run, 1 + N * (2 + shared) + held + N + 2


sizes = [(T, N) for s in (7, 8) for T, N, *_ in ROWS[s]] + [(2, 3), (2, 10), (3, 8), (3, 10), (4, 7), (4, 8), (4, 9), (5, 7), (6, 7)]
most = max(max(calls(*x)) for x in sizes)
print(f"inputs under key labels in a run or a repair step: at most {most}, under 2^10: {word(most < 1024)}; control 6 of 12: {must_fail(max(calls(6, 12)) < 1024)}")
ex = 48 + 1536 * log2((2 ** 20 + 2) / q)
print(f"open form, a given string is a challenge input: 2^{ex:.1f}, under 2^-4557: {word(ex < -4557)}; control with three wraps: {must_fail(48 + 1536 * log2(3 * 2 ** 19 / q) < -4557)}")
rp, more = (lg(terms("open", 5, 5, 0, 1, 256, 256, ln=256, ls=x)["rp"]) for x in (80, 256))
print(f"open form, eps_rp at Q = D = n = 2^256, Qa = 2^80: 2^{rp:.0f}, under 2^-1900: {word(rp < -1900)}; control at Qa = 2^256: {must_fail(more < -1900)}")
pairs = 64 + log2(2 * (125 + 4))
print(f"pairs of key and label that a solver for PRF' takes: 2^{pairs:.1f}, under 2^76: {word(pairs < 76)}; control at Qs = 2^70: {must_fail(pairs + 6 < 76)}; both trials fail: 2^{2 * log2(64 * comb(44, 4)) - 288:.1f}")
r = 2 ** 192 % q
tv = log2(1280) + log2(r * (q - r)) - log2(q) - 192
print(f"a pad of 1,280 values from 24 bytes each: distance 2^{tv:.1f}, under 2^-160: {word(tv < -160)}; control with 16 bytes: {must_fail(tv + 64 < -160)}")
eq = 1536 * log2(2 ** 13 / q)
print(f"two uniform keys share their high part: 2^{eq:.0f}")

print("\nPart 3. A search for the hidden seed through its identifier, D steps on each of Q/D registers, 3 of 5, f = 2")
for lD in (40, 64):
    hit = log2(sin((2 * 2.0 ** lD + 1) * asin(2.0 ** -128)) ** 2) + 128 - lD
    full, cut = (lg(terms("seeds", 3, 5, 2, 28, 128, lD, search=c)["total"]) for c in (True, False))
    print(f"D = 2^{lD}: search 2^{hit:.1f}; bound 2^{full:.1f}: {word(full > hit)}; control with no term for 32-byte secrets 2^{cut:.1f}: {must_fail(cut > hit)}")

print("\nPart 4. Toys")
size, opened = 8, (1, 2, 3)  # three hidden fields; the seeds of another run have opened


def mass(rule):
    best = 0
    for x in product(range(size), repeat=3):
        best = max(best, sum(rule(x, w) for w in product(range(size), repeat=3)))
    return Fr(best, size ** 3)


one_run = lambda x, w: x == w
mixed = lambda x, w: all(a in (b, c) for a, b, c in zip(x, w, opened)) and any(a == b for a, b in zip(x, w))
print(f"renaming when all hidden fields hold the target's seeds: mass {mass(one_run)}, at most 1/8: {word(mass(one_run) <= Fr(1, 8))}; "
      f"control, fields of several runs may mix: {float(mass(mixed)):.3f}: {must_fail(mass(mixed) <= Fr(1, 8))}")
coins, heads = 4, 3  # a digest is (f(c), c xor Pi(f(c))); the control drops the coin from the second part
twice = {True: 0, False: 0}
for f_ in product(range(heads), repeat=coins):
    for pi_ in product(range(coins), repeat=heads):
        for keep in (True, False):
            d = [(f_[c], (c if keep else 0) ^ pi_[f_[c]]) for c in range(coins)]
            twice[keep] += len(set(d)) < coins
print(f"tables on which two coins open one long digest: {twice[True]}: {word(twice[True] == 0)}; control: {twice[False]}: {must_fail(twice[False] == 0)}")
