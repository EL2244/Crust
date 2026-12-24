# Terms and checks for proofs/rime-quantum.md, sections 1 to 6.
# Command, from code/: python3 calc/security/rime-quantum.py
# Part 1 prints the small terms. Part 2 checks constants. Part 3 sets the bound beside a generic search.
# Parts 4 and 5 count steps B and C exactly on toys. Each check has a control that must fail.
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import permutations, product
from math import asin, comb, log2, sin, sqrt
import random

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(x.ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"


def terms(T, N, f, K, lQ, lD, ln, lrun, lg_, fresh=6000, bad=219, lc=68, ls=64, counts=True):
    """All advantages are 0. The released win at the worst row: e^(Lambda/a) < 2^0.58, 1 + 1/(M - 1) < 2.69."""
    Q, D, n, run, G, Qc, Qa = P(lQ), P(lD), P(ln), P(lrun), P(lg_), P(lc), P(ls) * K
    if not counts:
        run = G = Dec(1)
    G = max(Dec(1), min(G, run / (N - f)))  # a numbered view holds a run of each honest party
    h, k, s, ng = N - f, T - 1, Q + n, max(P(10) * run, Dec(N * N))
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * ng * m)) ** 2 / P(kappa)
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    once = col + B(h, 256) + 2 * B(run, 512) + run ** 2 / P(255) + (G * Qc) ** 2 / P(385)
    e0, sd = Dec("1.01") * run / P(256), Qc / P(384)
    erun = B(h, 256) + B(1, 256) + B(h * N, 512) + run / P(256) + N * N / P(511) + 3 * n * sd
    x0 = 2 * rt(D * Q * e0)
    xsd, xpad = 2 * rt(D * Q * sd), 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * 2331 * Qa / P(fresh) * (1 + P(-108)))
    core = rp + P("0.58") * ((1 + P(-34)) * (Qa * P(-442) + P(-bad) + Dec("2.69") * rp)) ** (1 - Dec(1) / 4080)
    Z = P(-bad) + P(-540) + Dec("1.011") * core ** (1 - P(-14))
    total = once + (rt(2 * ng * e0 + G * (erun + Z)) + x0 + rt(G) * (xsd + xpad)) ** 2
    return dict(col=col, once=once, run=G * erun, x0=x0 * x0, sd=G * xsd ** 2, pad=G * xpad ** 2, Z=G * Z, rp=rp, total=total)


def void(T, N, f, K, lD, ln, lrun, lg_):
    lo, hi = 64.0, 260.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if terms(T, N, f, K, mid, min(lD, mid), ln, lrun, lg_)["total"] >= 1 else (mid, hi)
    return hi


print("Part 1. log2 of the small terms at Q = 2^128, n = 2^90, Qc = 2^68, Qs = 2^64, worst f, all advantages 0")
print("T of N, log2 Qg, log2 Qrun, log2 D: once, Qg run, x0^2, Qg xsd^2, Qg xpad^2, Qg Z, total, void from")
for T, N, K in ((2, 3, 14), (3, 5, 75), (5, 5, 244)):
    for lg_, lrun in ((0, log2(N)), (24, 24)):  # Qg is cut at Qrun / (N - f)
        for lD in (40, 64):
            f = max(range(T), key=lambda f: terms(T, N, f, K, 128, lD, 90, lrun, lg_)["total"])
            t = terms(T, N, f, K, 128, lD, 90, lrun, lg_)
            print(f"{T} of {N}, {lg_}, {lrun:.1f}, {lD}: " + ", ".join(f"{lg(t[x]):.1f}" for x in ("once", "run", "x0", "sd", "pad", "Z", "total"))
                  + f", 2^{void(T, N, f, K, lD, 90, lrun, lg_):.1f}")
t = terms(3, 5, 0, 75, 120, 30, 90, 24, 0)
print(f"at the counts of Lean's number (Q = 2^120, DQ = 2^150, Qg = 1, Qrun = 2^24): total 2^{lg(t['total']):.1f}")

t = terms(3, 5, 0, 75, 128, 40, 90, log2(5), 0)
print(f"the search among challenges, 4 D Q / 2^225.35, lies {2 + 168 - 225.35 - lg(t['total']):.1f} bits above the total at 3 of 5 and one key")
worst = lambda T, N, K, ln, lrun, lg_, lD, **o: max(lg(terms(T, N, f, K, 128, lD, ln, lrun, lg_, **o)["total"]) for f in range(T))
moved = max(abs(worst(T, N, K, 103, r, g, d) - worst(T, N, K, 90, r, g, d))
            for T, N, K in ((2, 3, 14), (3, 5, 75), (5, 5, 244)) for g, r in ((0, log2(N)), (24, 24)) for d in (40, 64))
print(f"at n = 2^103 no total moves by more than {moved:.3f} bit")
print("on ML-DSA-87 at one key and D = 2^40 the total lies above 4 D Q / 2^257 by: " + ", ".join(
    f"{worst(T, N, 244, 90, log2(N), 0, 40, fresh=8000, bad=290) - (2 + 168 - 257):.1f} at {T} of {N}" for T, N in ((2, 3), (3, 5), (5, 5), (3, 8), (2, 10))))

print("\nPart 2. Constants")


def calls(T, N):
    """Different inputs under the key labels in one run, at the busiest place, with locks."""
    pieces = comb(N, T - 1)
    own = 1 + 1 + 2 + (5 + N - 1) + (3 + pieces)            # identity, run, mac and box, draw, dkg/draw
    digests = N + (N - 1) + N * (N - 1) // 2 + (N - 1) + 1  # coins; deals sent, empty, received; rho
    pairs = 6 * (N - 1)                                     # pair, pad, tag, give, open, pairkey
    return own + digests + pairs + 1 + pieces               # root/key, piece/key


most = max(calls(T, N) for N in range(2, 11) for T in range(2, N + 1))
wide = max(calls(T, 13) for T in range(2, 14))
print(f"inputs under key labels in one run, N <= 10: at most {most}, under 2^10: {word(most < 1024)}; control N = 13: {wide}, {must_fail(wide < 1024)}")
fr = lambda *parts: 64 + sum(8 + p for p in parts)
shown = {fr(64, 2, 32), fr(64, 2, 48)} | {fr(64, 32 * N) for N in range(2, 11)} | {fr(64, 2, 2, 32 * e) for e in range(1, 253)}
for name, used in (("ML-DSA-65", (48, 832, 1952)), ("ML-DSA-87", (64, 1088, 2592)), ("control", (186,))):
    print(f"no renamed input has a length among {used} ({name}): {(must_fail if 'control' in name else word)(not shown & set(used))}")
ok = all(Fr(q, 2 ** 256 - q) <= Fr(101, 100) * Fr(q, 2 ** 256) for q in (1, 2 ** 24, 2 ** 240))
print(f"Qrun / (2^256 - Qrun) <= eps_0 up to 2^240: {word(ok)}; control at 2^252: {must_fail(Fr(2 ** 252, 2 ** 256 - 2 ** 252) <= Fr(101, 100) / 16)}")
print(f"a guess of the hidden image: 9^-1536 = 2^{-1536 * log2(9):.0f}, 5^-2048 = 2^{-2048 * log2(5):.0f}")


def long_stream(tau, size):
    """The share of streams on which SampleInBall reads more than size bytes."""
    room = size - 8 - tau
    mass = [Fr(1)] + [Fr(0)] * room  # mass[r]: r bytes were refused so far
    for i in range(256 - tau, 256):
        no, new = Fr(255 - i, 256), []
        for r in range(room + 1):
            new.append(mass[r] * (1 - no) + (new[r - 1] * no if r else 0))
        mass = new
    x = 1 - sum(mass)
    return log2(x.numerator) - log2(x.denominator)


print(f"SampleInBall reads past 256 bytes: 2^{long_stream(49, 256):.2f} on ML-DSA-65, 2^{long_stream(60, 256):.2f} on ML-DSA-87; control at 136 bytes 2^{long_stream(60, 136):.1f}")
for fresh in (6000, 8000):
    print(f"eps_rp at Q = D = n = 2^256, Qa = 2^80, exponent {fresh}: 2^{lg(terms(5, 5, 0, 1, 256, 256, 256, 24, 0, fresh=fresh, ls=80)['rp']):.0f}")
random.seed(1)
join = half = mink = ctrl = True
for _ in range(20000):
    e, a, x = (random.random() for _ in range(3))
    v = [random.random() for _ in range(5)]
    join &= sqrt(e + (a + x) ** 2) <= sqrt(e + a * a) + x + 1e-12
    half &= sqrt(e + (a + x) ** 2) <= sqrt(e + a * a) + x / 2 + 1e-12
    mink &= sum((y + x) ** 2 for y in v) <= (sqrt(sum(y * y for y in v)) + sqrt(5) * x) ** 2 + 1e-12
    ctrl &= sum((y + x) ** 2 for y in v) <= (sqrt(sum(y * y for y in v)) + x) ** 2 + 1e-12
print(f"join of roots: {word(join)}; control with x / 2: {must_fail(half)}; sum over views: {word(mink)}; control with x for sqrt(Qg) x: {must_fail(ctrl)}")

print("\nPart 3. A search for one of the roots of Qg keys, D/2 steps of two layers on each of Q/D registers")
for lD in (40, 64):
    hit = log2(sin((2.0 ** lD + 1) * asin(sqrt(3 * 2.0 ** (20 - 256)))) ** 2) + 128 - lD
    full, cut = (lg(terms(3, 5, 2, 75, 128, lD, 90, 20 + log2(3), 20, counts=c)["total"]) for c in (True, False))
    print(f"D = 2^{lD}, Qg = 2^20, three honest parties: search 2^{hit:.1f}; bound 2^{full:.1f}: {word(full > hit)}; control with no counts 2^{cut:.1f}: {must_fail(cut > hit)}")

print("\nPart 4. Step B: five listed coins among 16 strings, three honest fields; coins 0 and 1 stay unopened")


def best_name(lists, size, opened=(2, 3, 4), fields=3):
    """The best chance to name an input that the two games answer from different entries."""
    views = {}
    for c in lists:
        views.setdefault(tuple(c[j] for j in opened), []).append(c)
    total, count = 0, 0
    for view, group in views.items():
        fresh = next(y for y in range(size) if y not in view)
        best = 0
        for x in product(set(view) | {fresh}, repeat=fields):
            hits = 0
            for c in group:
                real = tuple(c.index(y) for y in x) if all(y in c for y in x) else None
                second = tuple(opened[view.index(y)] for y in x) if all(y in view for y in x) else None
                hits += real != second
            best = max(best, hits)
        total, count = total + best, count + len(group)
    return Fr(total, count)


size = 16
bound = Fr(5, size - 5)
a = best_name([c for c in permutations(range(size), 5) if c[2:] == (0, 1, 2)], size)
print(f"different coins: {float(a):.4f}, at most unopened / (size - opened) = {2 / 13:.4f}: {word(a <= Fr(2, 13) <= bound)}")
b = best_name([c + (0, 1, 2) for c in product(range(size), repeat=2)], size)
print(f"control, coins that may repeat: {float(b):.4f}, at most {2 / 13:.4f}: {must_fail(b <= Fr(2, 13))}")

print("\nPart 5. Step C: one sender with one run, four runs of the receiver; a key is weak (1/16), shows it, and then leaks the shared bit;")
print("a ciphertext fails (1/8) and ends the view. The adversary numbers the view of the first weak key, or of the last key, and guesses the bit")
R, weak, fail = 4, Fr(1, 16), Fr(1, 8)


def win(uniform, rule, counts=lambda held, g: True, views=1, share=False, at_failure=0):
    """The chance of a win above a view g that counts. held lists the run on each numbered view, and a coin names the view under attack."""
    p = Fr(0)
    for ws in product((0, 1), repeat=R):
        mass, held = Fr(1, views), []
        for w in ws:
            mass *= weak if w else 1 - weak
        for _ in range(views):
            free = [r for r in range(R) if share or r not in held]
            held.append(next((r for r in free if ws[r]), free[-1]))
        for g, r in enumerate(held):
            guess = 1 if ws[r] and not uniform else Fr(1, 2)
            p += counts(held, g) * mass * (guess if rule else (1 - fail) * guess + fail * at_failure)
    return p


gap = lambda counts, **o: win(False, True, counts, **o) - win(True, True, counts, **o)
solver = lambda r: lambda held, g: r in held and held.index(r) == g  # its target is the first view that holds run r
real, ruled, ideal, loose = win(False, False), win(False, True), win(True, True), win(False, False, at_failure=1)
top = max(gap(solver(r)) for r in range(R))
adv = weak / 2  # the best test on one key: a weak key shows the bit, and a uniform bit meets it half the time
print(f"real {float(real):.4f} <= with the rule {float(ruled):.4f}: {word(real <= ruled)}; control, a failure counts as a win, {float(loose):.4f}: {must_fail(loose <= ruled)}")
print(f"largest gap of the four solvers {float(top):.4f} <= Adv = {adv}: {word(top <= adv)}; control, one solver for all runs, {float(ruled - ideal):.4f}: {must_fail(ruled - ideal <= adv)}")
print(f"real - ideal = {float(real - ideal):.4f} <= Qrun Adv = {R * adv}: {word(real - ideal <= R * adv)}; control Qg Adv = {adv}: {must_fail(real - ideal <= adv)}")
for share, name in ((False, "a sender with two runs, on two views"), (True, "control, one run of the receiver lies on both views")):
    by_view = sum(gap(lambda held, g: g == j, views=2, share=share) for j in range(2))
    by_run = sum(gap(solver(r), views=2, share=share) for r in range(R))
    print(f"{name}: the gaps sum to {float(by_view):.4f} over views and to {float(by_run):.4f} over solvers: {(must_fail if 'control' in name else word)(by_view == by_run)}")
