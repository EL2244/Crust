# Terms of the bounds for Rime under state reset beside second committees (proofs/second-committees-rime-nunatak.md, section 1).
# Command, from code/: python3 calc/security/second-committees-rime-reset.py
# Part 1 prints the small terms. Part 2 checks lengths, prefixes and sums of constants. Each check has a control that must fail.
from decimal import Decimal as Dec, getcontext
from math import comb, log2

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(Dec(x).ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
Q, n, Qc, Qs = P(128), P(90), P(68), P(64)


def inner(T, N, K, D, run, deal, fields):
    """The terms of the inner lemma with all advantages and failures of ML-KEM at 0: (additive part, part under the root, x)."""
    s, k, Qa = Q + n, T - 1, Qs * K
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    add = B((N - 1) * run, 256) + B((N - 1) * run, 512) + B(deal * run, 256) + run ** 2 / P(256) + n / P(254)
    eo = max(fields * run / P(256), Qc / P(384))
    x = 2 * rt(D * Q * eo) + 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * 2331 * Qa * 2 / P(6000))
    core = rp + P("0.58") * ((1 + P(-34)) * (Qa * P(-443) + P(-219) + Dec("2.69") * rp)) ** (1 - Dec(1) / 4080)
    Z = run * (run * P(-4000) + P(-219) + P(-540) + Dec("1.011") * core ** (1 - P(-14)))
    return add, Z + 4 * n * eo, x


def col(D):
    return 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * (Q + n) / P(512)


def static(T, N, K, lD, ids, allruns, run, deal=3):
    D = P(lD)
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    add, under, x = inner(T, N, K, D, run, deal, N)
    return col(D) + B(ids, 256) + 2 * B(allruns, 512) + add + (rt(under) + x) ** 2


def adaptive(T, N, K, lD, ids, allruns, lists, c):
    D, cells = P(lD), sum(comb(N, j) for j in range(T)) * lists
    ea, eb = ids / P(256), allruns / P(512)
    add, under, x = inner(T, N, K, D, c, 3, N)
    return col(D) + (rt(2 * n * (ea + 2 * eb) + cells * (add + (rt(under) + x) ** 2)) + 2 * rt(D * Q * ea) + 4 * rt(D * Q * eb)) ** 2


def classical(T, N, K, ids, allruns, lists, c, Qh=P(128)):
    cells, Qa = sum(comb(N, j) for j in range(T)) * lists, Qs * K
    core = Qa * (Qh + 8 * Qa) * 2 / P(6000) + P("0.58") * ((1 + P(-34)) * (Qa * P(-443) + P(-219))) ** (1 - Dec(1) / 4080)
    X = 2 * Qh / P(256) + N * N / P(512) + T * Qs * Qh / P(512) + c / P(4000) + Qc * Qh / P(384) + P(-219) + P(-540) + Dec("1.011") * core ** (1 - P(-14))
    return Qh ** 2 / P(513) + ids * Qh / P(256) + allruns * Qh / P(512) + cells * ((c * c + (N + Dec("0.01")) * Qh * c) / P(256) + c * X)


print("Part 1. log2 of the small terms, all advantages and failures of ML-KEM at 0; Q = 2^128, n = 2^90, Qc = 2^68, Qs = 2^64")
rows = ((2, 3, 14), (3, 5, 75), (5, 5, 244))
for lD, printed in ((40, -58.7), (64, -34.7)):
    old = lg(static(3, 5, 75, lD, 5, P(24), P(24), deal=1))
    print(f"depth 2^{lD}: one description at 3 of 5 with 2^24 runs {old:.1f}, meets Table 1 of resets-lift-rime.md: {word(abs(old - printed) < 0.06)}")
print(f"control, 2^25 runs meet that table: {must_fail(abs(lg(static(3, 5, 75, 40, 5, P(25), P(25), deal=1)) + 58.7) < 0.06)}")
print("2^20 machines, 2^64 runs in all, 2^20 protected descriptions with 2^4 runs each: static, adaptive, adaptive and classical")
for T, N, K in rows:
    for lD in (40, 64):
        st, ad = lg(static(T, N, K, lD, P(20), P(64), P(24))), lg(adaptive(T, N, K, lD, P(20), P(64), P(20), P(4)))
        print(f"{T} of {N}, depth 2^{lD}: {st:.1f}, {ad:.1f}, {lg(classical(T, N, K, P(20), P(64), P(20), P(4))):.1f}")
print("ML-KEM under cloned runs, priced by a search at 4 D Q Qrun c / 2^256 with D = 2^40, Qrun = 2^24: "
      f"2^{2 + 40 + 128 + 24 + 4 - 256} at c = 2^4, 2^{2 + 40 + 128 + 24 + 24 - 256} at c = 2^24")
print(f"the same in the adaptive bound at 3 of 5, times the 2^4 sets of places: 2^{2 + 40 + 128 + 24 + 4 + 4 - 256}")
print(f"the search over challenges, 4 D Q Qrun / 2^225: static 2^{2 + 40 + 128 + 24 - 225}, adaptive at 3 of 5 2^{2 + 40 + 128 + 24 + 4 - 225}")
print("bits of the split by sets of places, and of a guess of all N machines among 2^20: " + "; ".join(
    f"{T} of {N}: {log2(sum(comb(N, j) for j in range(T))):.1f}, {log2(comb(2**20, N)):.1f}" for T, N, _ in rows))

print("\nPart 2. Constants")
fr = lambda *parts: 64 + sum(8 + p for p in parts)
static_len = [fr(64, 2, 32), fr(64, 2, 48)] + [fr(64, 32 * N) for N in range(2, 6)]
draw = [fr(64, 64, len(w)) for w in ("role", "nonce", "kem", "sig")] + [fr(64, 64, 1, 2, 1568)]
deal = [fr(64, 4, 2), fr(64, 4, 2), fr(64, 4, 2), fr(64, 7, 64)]
seed = [fr(32), fr(32, 32, 32), fr(32, 64, 32), fr(32, 64)] + [fr(32, 64, 2, 32 * j) for j in range(1, 2000)]
print(f"no input with a shown entry has 48, 832 or 1,952 bytes: {word(not {48, 832, 1952} & set(static_len + draw + deal + seed))}; "
      f"control, none has 186 bytes: {must_fail(186 not in static_len)}")
small = [(T, N) for N in range(2, 6) for T in range(2, N + 1)]
most = lambda rows: max(comb(N - 2, T - 1) for T, N in rows if N > T)
print(f"a deal holds at most three seeds for N <= 5: {word(most(small) <= 3)}; control, at most two: {must_fail(most(small) <= 2)}")
print(f"prefixes with shown entries: 8 under 2^3: {word(4 * 2 <= 2**3)}, 16 under 2^4: {word(4 * 2 + 6 + 2 <= 2**4)}; control, 16 under 2^3: {must_fail(16 <= 2**3)}")
print(f"a collision of the 2,048-bit value on 2^257 cells of a stem, over both forms, all pid and 2^16 places: 2^{1 + 512 + 16 + 2 * 257 - 1 - 2048}")


def root_terms(N, run, Qc, n, scale=4):
    eo = max(N * run / P(256), Qc / P(384))
    return 2 * n * eo + run ** 2 / P(257) + n * Qc / P(385) + run ** 2 / P(512) + P(-1000) <= scale * n * eo


grid = [(N, P(r), P(c), N * P(r) * P(x)) for N in range(2, 6) for r in (0, 4, 24, 64) for c in (0, 68, 140, 200) for x in (0, 30)]
print(f"the terms under the root sum to at most 4 n eps_open: {word(all(root_terms(*g) for g in grid))}; "
      f"control, at most 2 n eps_open: {must_fail(all(root_terms(*g, scale=2) for g in grid))}")
hit = lambda fields, m, n: 2 * n * fields * m + n * m / 2 <= 3 * n * fields * m
print(f"classical calls and the hit of Never shown fit 3 n m for one and for three fields: {word(hit(1, 7, 9) and hit(3, 7, 9))}; "
      f"control, three fields fit the term for one: {must_fail(2 * 9 * 3 * 7 + 9 * 7 / 2 <= 3 * 9 * 7)}")
classes = lambda Qr, cmax: sum((Qr * 2 // 2**j) * 2**j for j in range(cmax + 1))
print(f"caps in classes: the products sum to at most 2 Qrun (1 + log2 cmax): {word(classes(2**24, 24) <= 2 * 2**24 * 25)}; "
      f"control, at most Qrun: {must_fail(classes(2**24, 24) <= 2**24)}")
