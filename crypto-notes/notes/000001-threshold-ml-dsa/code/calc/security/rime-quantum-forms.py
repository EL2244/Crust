# Terms and checks for the sections of proofs/rime-quantum.md on turns and wider Rime.
# Command, from code/: python3 calc/security/rime-quantum-forms.py
# Part 1 checks lengths and counts. Part 2 prints the small terms, and on two mixed lines figures labelled clear
# for a form with clear responses, which the theorems do not cover. Part 3 sets the bounds beside a generic
# search. Part 4 counts two exact steps on toys. Each check has a control that must fail.
from collections import Counter
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import product
from math import asin, comb, log2, sin, sqrt

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(x.ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
fr = lambda *parts: 64 + sum(8 + p for p in parts)

print("Part 1. Lengths and counts")
gate = lambda T, N, f: fr(64, 64, 64, 2, (N + 7) // 8, (N + 7) // 8, 32 * (T - f - 1))
hits = [(T, N, f) for N in range(2, 65) for f in range(1, 5) for T in range(f + 1, N + 1) if gate(T, N, f) == 832]
print(f"inputs under gate with 832 bytes, N <= 64, f <= 4: {len(hits)} settings, N from {min(h[1] for h in hits)} to {max(h[1] for h in hits)};"
      f" 19 of 24 with f = 2 among them: {word((19, 24, 2) in hits)}; control 17 of 25 with f = 2: {must_fail((17, 25, 2) in hits)}")

for bits, name in ((lambda N: 12544 * N, "12,544 N bits"), (lambda N: 2048, "control, 2,048 bits")):
    x = max(512 + log2(N) + 12544 * (N - 1) + 511 - bits(N) for N in range(2, 101))
    print(f"wider: a collision of the added value over all stems, N <= 100, {name}: 2^{x:.0f}, under 2^-1000: {(must_fail if 'control' in name else word)(x < -1000)}")
print(f"calls of trials in an attempt: 16 * 2701 = {16 * 2701}")


def rules(lQ, lD, ln, k):
    Q, D, n = P(lQ), P(lD), P(ln)
    s = Q + n
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    pad = 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    return Q, D, n, s, col, pad


def short(form, T, N, f, K, lQ, lD, ln, lG=0, keys=True):
    """Theorem 1 as Theorem QT (a) changes it, or as read for a form with clear responses, all advantages 0, Qrun = Qg (N - f), Qc = 2^68, Qs = 2^64."""
    k = f if form == "turns" else T - 1
    Q, D, n, s, col, pad = rules(lQ, lD, ln, k)
    h, G, Qc, Qa = N - f, P(lG), P(68), P(64) * K
    run, off = G * h, G * Qc
    ng = P(11) * run
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * ng * m)) ** 2 / P(kappa)
    once = col + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(255) + off ** 2 / P(385)
    eps = max(P(-256) if keys else Dec(0), Qc / P(384))  # offers under a key are counted as Qc
    erun = B(h, 256) + B(1, 256) + B(h * N, 512) + run / P(256) + N * N / P(511) + (3 if form == "turns" else 4) * n * eps
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * 2331 * Qa / P(6000) * 2)
    core = rp + P("0.58") * (2 * (Qa * P(-442) + P(-219) + 3 * rp)) ** Dec("0.9996")
    Z = P(-219) + P(64) * T * (K + 4) / P(241) * (form == "clear") + 2 * core
    e0 = Dec("1.01") * run / P(256)
    xo = 2 * rt(D * Q * eps)
    total = once + (rt(2 * ng * e0 + G * (erun + Z)) + 2 * rt(D * Q * e0) + rt(G) * (xo + pad)) ** 2
    return dict(opening=G * xo * xo, total=total, rp=rp)


def wider(T, N, f, K, lQ, lD, ln, lR=0, lR0=None):
    k = max(f, 1)
    Q, D, n, s, col, pad = rules(lQ, lD, ln, k)
    h, R, R0, Qc, Qa = N - f, P(lR), P(lR if lR0 is None else lR0), P(68), P(64) * K
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    hid = B(2 * R0 * h, 256) + B(R0 * h * h, 256) + B(R0, 256) + B(R * comb(h, 2) + R, 256) + B(h, 512) + B(R0 * h, 512) + B(R * Qc, 512)
    once = col + hid + (R0 * N) ** 2 / P(256) + R * Qc ** 2 / P(385)
    eo = max(Dec("1.01") * R0 / P(256), Qc / P(384))
    x = 2 * rt(D * Q * eo) + pad
    bind = (PI * rt(2 * D * Q) + 2 * rt(2) * n) ** 2 * (s + f) / P(512)
    gentle = 64 * s * s * f / P(512)
    rp = 7 * rt((D * Q + Q + n + 43216 * Qa) * 2701 * Qa / P(6095) * 2)
    st = (rt(bind) + rt(gentle)) ** 2
    core = rp + 4 * (2 * (Qa * P(-350) + P(-219) + 6 * (st + rp))) ** (1 - Dec(1) / 181)
    total = once + (rt(3 * n * eo + R * (P(-219) + 2 * core)) + x) ** 2
    return dict(hid=hid, x2=x * x, bind=bind, gentle=gentle, st=st, rp=rp, total=total)


print("\nPart 2. log2 of the small terms at Q = 2^128, n = 2^90, one key, all advantages and failures 0")
for form, T, N, f, K in (("turns", 3, 5, 1, 8), ("turns", 17, 25, 2, 23)):
    for lD in (40, 64):
        t = short(form, T, N, f, K, 128, lD, 90)
        print(f"{form}, {T} of {N}, f = {f}, D = 2^{lD}: openings {lg(t['opening']):.1f}, total {lg(t['total']):.1f}")
for T, N, f, K in ((7, 10, 3, 6), (17, 25, 8, 50), (3, 25, 2, 18)):
    for lD in (40, 64):
        t = wider(T, N, f, K, 128, lD, 90)
        print(f"wider, {T} of {N}, f = {f}, D = 2^{lD}: " + ", ".join(f"{x} {lg(t[x]):.1f}" for x in ("hid", "x2", "bind", "gentle", "total")))
gaps = [2 + 128 + lD - 225.35 - lg(t["total"]) for lD in (40, 64) for t in
        (short("turns", 17, 25, 2, 23, 128, lD, 90), wider(17, 25, 8, 50, 128, lD, 90), wider(3, 25, 2, 18, 128, lD, 90))]
many = 2 + 128 + 64 - 225.35 - lg(wider(3, 25, 2, 18, 128, 64, 90, lR=24)["total"])
print(f"least distance of these sums under the search among challenges: {min(gaps):.1f} bits, over 20: {word(min(gaps) > 20)}; control at 2^24 keys: {many:.1f}, {must_fail(many > 20)}")
dist = lambda t, c=225.35: 2 + 128 + 64 - c - lg(t["total"])
print(f"the same distance at D = 2^64: 3 of 64 {dist(wider(3, 64, 2, 18, 128, 64, 90)):.1f}; 17 of 25 with 2^22 runs started and one numbered {dist(wider(17, 25, 8, 50, 128, 64, 90, lR0=22)):.1f};"
      f" clear, 3 of 5, against the 2^257 challenges of ML-DSA-87 {dist(short('clear', 3, 5, 0, 84, 128, 64, 90), 257):.1f} to {dist(short('clear', 3, 5, 2, 84, 128, 64, 90), 257):.1f}")
print(f"eps_rp at Q = D = n = 2^256, Qa = 2^80: clear 2^{lg(short('clear', 5, 5, 0, 2 ** 16, 256, 256, 256)['rp']):.0f}, wider 2^{lg(wider(17, 25, 8, 2 ** 16, 256, 256, 256)['rp']):.0f}")
for ln, name in ((90, "n = 2^90"), (100, "control, n = 2^100")):
    gap = min(2 + lQ + lD - 225.35 - lg(wider(17, 25, 8, 50, lQ, lD, ln)["st"])
              for lQ in range(0, 225, 4) for lD in range(0, lQ + 1, 4) if 2 + lQ + lD <= 225.35)
    print(f"extraction lies under the search among challenges, 4 D Q / 2^225.35, wherever that is under 1 ({name}): least gap {gap:.1f} bits, {(must_fail if 'control' in name else word)(gap > 0)}")

print("\nPart 3. A search for one unsent key of 32 bytes, D steps on each of Q/D registers")
for lD in (40, 64):
    hit = log2(sin((2 * 2.0 ** lD + 1) * asin(2.0 ** -128)) ** 2) + 128 - lD
    for form, T, N, f, K in (("turns", 17, 25, 2, 23),):
        full, cut = (lg(short(form, T, N, f, K, 128, lD, 90, keys=c)["opening"]) for c in (True, False))
        print(f"D = 2^{lD}, {form}: search 2^{hit:.1f}; term for openings 2^{full:.1f}: {word(full >= hit - 1e-9)}; control with seeds of 48 bytes alone 2^{cut:.1f}: {must_fail(cut >= hit)}")

print("\nPart 4. Toys")
# (a) The key from the honest total and fixed claims: grid 4, modulus 7, image of the fraction a * phi / 4.
g, q, a = 4, 7, 3
inv = pow(g, -1, q)


def key(ph, th, fc, ic):
    img = (th + a * ph * inv) % q
    phi = (ph + fc) % g
    return phi, (img + ic - a * phi * inv) % q


fixed = all(len({key(ph, th, fc, ic) for ph in range(g) for th in range(q)}) == g * q for fc in range(g) for ic in range(q))
late = len({key(ph, th, (-ph) % g, (-(th + a * ph * inv)) % q) for ph in range(g) for th in range(q)}) == g * q
print(f"fixed claims: the total maps one to one onto fraction and key: {word(fixed)}; control, claims chosen after the total: {must_fail(late)}")


# (b) A gate hides sd until the approval key opens. The view holds the reply and the whole shown table of gates.
def views(shown_early, size=2):
    out = Counter()
    for ak, sd in product(range(size), repeat=2):
        for base in product(range(size), repeat=size):
            for entry in range(size):
                table = tuple(entry if shown_early and y == ak else base[y] for y in range(size))
                out[(sd ^ entry, table), (ak, sd)] += 1
    return out


def best_guess(out, part):
    by = {}
    for (view, secret), c in out.items():
        by.setdefault(view, Counter())[secret[part]] += c
    return Fr(sum(max(v.values()) for v in by.values()), sum(out.values()))


second, first = views(False), views(True)
print(f"second game: best guess of the key {best_guess(second, 0)}, of sd {best_guess(second, 1)}: {word(best_guess(second, 1) == Fr(1, 2))};"
      f" control, entry shown before the key opens: sd {best_guess(first, 1)}: {must_fail(best_guess(first, 1) == Fr(1, 2))}")
