# Terms of the quantum bound for Rime with bound sessions, under copies (proofs/resets-lift-rime.md).
# Command, from code/: python3 calc/security/resets-lift-rime.py
# Part 1 prints the table of small terms. Part 2 checks constants. Part 3 sets the bound beside a
# generic search, with a control. Part 4 counts exactly that gates show a pad seed only at completion. Part 5 plays the
# search for one of many roots on roots cut to 12 bits, with classical calls and SHAKE256 in place of F.
import hashlib
from fractions import Fraction
from itertools import product
from collections import Counter
from math import log2, pi, sin, asin, sqrt

from decimal import Decimal as Dec, getcontext
getcontext().prec = 60
getcontext().Emin = -10**7
getcontext().Emax = 10**7
two = Dec(2)
def P(x): return two ** Dec(x)
def lg(x): return float(x.ln() / two.ln())
def rt(x): return Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")

def terms(N, T, f, K, lQ, lD, ln, lrun, lc=68, ls=64, copies_of_runs=False, drop_count=False):
    Q, D, n, run, Qc, Qs = P(lQ), P(lD), P(ln), P(lrun), P(lc), P(ls)
    s = Q + n
    Qa = Qs * K
    one = Dec(1)
    r = one if drop_count else run
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(kappa)
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    hid = B(N - f, 256) + B((N - 1) * r, 256) + B(r, 256) + 2 * B(r, 512) + B((N - 1) * r, 512)
    rest = run ** 2 / P(256) + n / P(255) + n / P(511)
    eo = max((N - f) * r / P(256), Qc / P(384))
    xo = 2 * rt(D * Q * eo)
    e = 4 * n * eo
    k = T - 1
    xp = 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    es = (1 + P(-110)) / (1 - P(-110))
    om = 2331 * Qa * es / P(6000)
    rp = 7 * rt((D * Q + Q + n + 37296 * Qa) * om)
    # core with all advantages at zero, released win, at the worst row: e^(Lambda/a) < 2^0.58
    Y = P(-219) + Dec("2.69") * rp
    core = rp + P("0.58") * ((1 + P(-34)) * (Qa * P(-443) + Y)) ** (1 - one / 4080)
    Z = run * (run * P(-4000) + P(-219) + P(-540) + Dec("1.011") * core ** (1 - P(-14)))
    total = col + hid + rest + (rt(Z + e) + xo + xp) ** 2
    return dict(col=col, hid=hid, xo2=xo * xo, xp2=xp * xp, e=e, Z=Z, rp=rp, total=total)

def void_from(N, T, f, K, lD, ln, lrun):
    lo, hi = 64.0, 260.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if terms(N, T, f, K, mid, lD, ln, lrun)["total"] >= 1: hi = mid
        else: lo = mid
    return hi

print("Part 1. log2 of the small terms, all advantages and decryption failures at zero; Q = 2^128, n = 2^90, Qc = 2^68, Qs = 2^64")
print("T of N, f, log2 Qrun, log2 D: col, hid, x_open^2, x_pad^2, e, Z, total, void from")
for (T, N, K) in [(2, 3, 14), (3, 5, 75), (5, 5, 244)]:
    for lrun in (5, 24):
        for lD in (40, 64):
            worst = max(range(T), key=lambda f: terms(N, T, f, K, 128, lD, 90, lrun)["total"])
            t = terms(N, T, worst, K, 128, lD, 90, lrun)
            print(f"{T} of {N}, f={worst}, {lrun}, {lD}: " + ", ".join(f"{lg(t[x]):.1f}" for x in ("col", "hid", "xo2", "xp2", "e", "Z", "total")) + f", 2^{void_from(N, T, worst, K, lD, 90, lrun):.1f}")
t = terms(5, 3, 0, 75, 120, 30, 90, 24)
print(f"at DQ = 2^150, Q = 2^120, Qrun = 2^24, 3 of 5: total 2^{lg(t['total']):.1f}")

print(f"ML-KEM in Theorem 2, priced by a search, 4 D Q Qrun^2 / 2^256 at D = 2^40, Q = 2^128, Qrun = 2^24: 2^{2 + 40 + 128 + 48 - 256}")

for lrun, lD in ((5, 40), (24, 40), (24, 64)):
    print(f"the search over challenges, Qrun D Q / 2^225 at Qrun = 2^{lrun}, D = 2^{lD}: 2^{lrun + lD + 128 - 225} at Q = 2^128, and 1 at Q = 2^{225 - lrun - lD}")

print()
print("Part 2. Constants")
fr = lambda *parts: 64 + sum(8 + p for p in parts)
L = {"coin": fr(64, 2, 32), "image": fr(64, 2, 48), "commit": fr(64, 2, 48)}
L.update({f"rho, N={N}": fr(64, 32 * N) for N in range(2, 6)})
print("lengths of inputs that the games overlay:", L, "; none is 48, 832 or 1952:", all(v not in (48, 832, 1952) for v in L.values()))
print(f"a collision of the extra 2,048-bit value, over all descriptions and places: 2^{512 + log2(5) + 511 - 2048:.1f}")
t = terms(5, 5, 0, 244, 256, 256, 256, 24, ls=72)
print(f"eps_rp at Q = D = n = 2^256 and Qa = 244 * 2^72: 2^{lg(t['rp']):.0f}")
worst = max((a * a + 4 * a * sqrt(1 + a * a) + 4 * a * a + a + a * a / 2) / a for a in [j / 7000 for j in range(1, 1001)])
print(f"the steps that take writes back sum to at most {worst:.2f} a for a <= 1/7, under 7 a: {worst <= 7}")
print(f"a guess of the hidden image: 9^-1536 = 2^{-1536 * log2(9):.0f}")
n_, run_, N_ = 2.0 ** 90, 2.0 ** 24, 5
ok = True
for f in range(5):
    eo = max((N_ - f) * run_ * 2.0 ** -256, 2.0 ** (68 - 384))
    used = 2 * n_ * eo + run_ ** 2 * 2.0 ** -257 + n_ * 2.0 ** (68 - 385) + run_ ** 2 * 2.0 ** -512
    ok = ok and used <= 4 * n_ * eo
print("the parts of e sum to under 4 n eps_open:", ok)

print()
print("Part 3. A search for one of Qrun roots, D/2 steps of two queries on each of Q/D registers")
def search(lQ, lD, lg_):
    theta = asin(sqrt(2.0 ** (lg_ - 256)))
    p = sin((2 * 2.0 ** (lD - 1) + 1) * theta) ** 2
    return log2(p) + lQ - lD
for lD in (40, 64):
    a = search(128, lD, 24)
    full = lg(terms(5, 3, 2, 75, 128, lD, 90, 24)["total"])
    cut = lg(terms(5, 3, 2, 75, 128, lD, 90, 24, drop_count=True)["total"])
    print(f"D = 2^{lD}, Qrun = 2^24, 3 of 5, f = 2: search 2^{a:.1f}; bound 2^{full:.1f}, above it: {'pass' if full > a else 'fail'}; control with no count of runs 2^{cut:.1f}: {'pass' if cut > a else 'fail'}")

print()
print("Part 4. Gates over Z_2: three honest signers; signers 0 and 1 are copied and bind two sessions, signer 2 binds one")
def views(q, mode, named):
    # A reply of i on session a is sd_i plus the gates of the others, then its own gates.
    # The adversary binds 0 and 1 on both sessions, reads the first reply, and lets signer 2 complete the session that it names.
    par = [0, 1, 2]
    cells = [(l, i, a) for a in ((0, 1) if named else (0,)) for l in par for i in par if l != i]
    out = Counter()
    order = [(0, 0), (1, 1), (0, 1), (1, 0)]
    if mode == "real":
        for sd in product(range(q), repeat=3):
            for gv in product(range(q), repeat=len(cells)):
                g = dict(zip(cells, gv)); G = lambda l, i, a: g[(l, i, a if named else 0)]
                rep = lambda i, a: ((sd[i] + sum(G(l, i, a) for l in par if l != i)) % q,) + tuple(G(i, l, a) for l in par if l != i)
                v = [rep(i, a) for (i, a) in order]
                pick = v[0][0] % 2
                before = tuple(v)
                out[(sd, before, rep(2, pick))] += 1
    else:
        # lazy: all four replies are uniform and read no seed; the last binder's gates open the strings of its session
        for sd in product(range(q), repeat=3):
            for u in product(range(q), repeat=12):
                v = [tuple(u[3 * j:3 * j + 3]) for j in range(4)]
                r = dict(zip(order, v)); pick = v[0][0] % 2
                own = lambda i, l: r[(i, pick)][1 + [x for x in par if x != i].index(l)]
                g20 = (r[(0, pick)][0] - sd[0] - own(1, 0)) % q
                g21 = (r[(1, pick)][0] - sd[1] - own(0, 1)) % q
                last = ((sd[2] + own(0, 2) + own(1, 2)) % q, g20, g21)
                out[(sd, tuple(v), last)] += 1
    tot = sum(out.values())
    return {k: Fraction(c, tot) for k, c in out.items()}
def dist(a, b): return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / 2
for q in (2,):
    lazy = views(q, "lazy", True)
    print(f"q = {q}: distance real to lazy {dist(views(q, 'real', True), lazy)}; control, gates that do not name the session {float(dist(views(q, 'real', False), lazy)):.3f}")

print()
print("Part 5. A search for a root of one party against the key identifiers of its certified runs; roots of 12 bits; 40 trials")
H = lambda *x, size=32: hashlib.shake_256(repr(x).encode()).digest(size)
F = lambda key, purpose, label: H("F", key, purpose, label, size=64)
def root_search(trial, runs, named):
    # Steps 11 and 14 of key generation. The key that is found also keys the nonces, whose labels were sent or supplied.
    sid = [H("sid", trial, r) for r in range(runs)]
    kappa = lambda root, r: H("root/key", root, sid[r] if named else None)
    true = [kappa(int.from_bytes(H("root", trial, r), "little") % 2**12, r) for r in range(runs)]
    label = [H("id", x) for x in sid]
    ids = [F(k, "ID", x) for k, x in zip(true, label)]
    # The adversary has sid and the identifiers. It forms the key of a guess as for run 0, and tests it on all runs.
    keyed = 0
    for guess in range(2**12):
        k = kappa(guess, 0)
        for r in range(runs):
            keyed += 1
            if F(k, "ID", label[r]) == ids[r]:
                return guess + 1, keyed, k == true[r]
for name, runs, named in (("64 runs", 64, False), ("control, one run", 1, False), ("control, 64 runs and an input that names the run", 64, True)):
    got = [root_search(t, runs, named) for t in range(40)]
    calls, keyed = (sum(g[j] for g in got) / 40 for j in (0, 1))
    print(f"{name}: the key of the party after {calls:.0f} calls of the oracle and {keyed:.0f} of F in the mean")
    assert all(g[2] for g in got) and (calls < 200) == (name == "64 runs") and keyed > 1500
