# Terms and checks for Rime on a ramp with bound sessions, under quantum queries and falls (proofs/resets-lift-ramp.md).
# Command, from code/: python3 calc/security/resets-lift-ramp.py
# Part 1 prints the small terms, static and under falls. Part 2 checks constants. Part 3 runs all schedules of a toy list
# for the lemma on guards. Part 4 counts exactly what a reader of a whole table learns under three rules. Part 5 plays the
# search for a pair key among the views of a resumed dealer, on keys cut to 16 bits, with classical calls and an ideal ML-KEM.
# Controls: a count that is dropped, a guard that need only stand until it binds, rules that move with the falls, one view,
# and an input under seal that names the view.
import hashlib
import sys
from decimal import Decimal as Dec, getcontext
from fractions import Fraction
from itertools import combinations, product
from math import comb, cosh, exp, log, log2, pi, sinh, sqrt

getcontext().prec, getcontext().Emin, getcontext().Emax = 60, -10**7, 10**7
two, PI = Dec(2), Dec("3.14159265358979323846264338327950288419716939937511")
P = lambda x: two ** Dec(x)
lg = lambda x: float(x.ln() / two.ln())
rt = lambda x: Dec(x).sqrt()
failed = []
def need(ok, what):
    if not ok:
        failed.append(what)
cD = lambda lD: 1 + min(J * sinh(s) / sqrt(cosh(s)) for J in range(1, 80) for s in [lD * log(2) / (2 * J)])
# T, N, f, K, most pieces at one party, least piece variance (grid steps squared), pass rate, log2 Xi at orders 181 and 256 (variants/rime_wider_tables_certify.out)
ROWS = [(7, 10, 3, 6, comb(9, 6), 347056, 0.7794, -61.27, -59.39), (9, 13, 4, 9, comb(12, 8), 132044, 0.7911, -61.02, -59.36),
        (13, 19, 6, 20, comb(18, 12), 14279, 0.8039, -61.04, -59.66), (17, 25, 8, 50, comb(24, 16), 1186, 0.8092, -61.32, -60.08),
        (17, 25, 8, 103, 30000, 38463, 0.7818, -61.90, -60.66)]


def terms(row, lQ, lD, l0, l1, falls, ln=90, lc=68, ls=64, kem=False, fields=True, wide=False):
    """The small terms, with the lattice advantages, EUF and failures of ML-KEM at zero. kem prices CCA by a search for 32 bytes."""
    T, N, f, K, fld = row[:5]
    Q, D, n, R0, R1, Qc, Qs = P(lQ), P(lD), P(ln), P(l0), P(l1), P(lc), P(ls)
    s, k, h = Q + n, max(f, 1), N if falls else N - f
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    eo = max(Dec("1.01") * R0 * (N if falls else 1) / P(256), R1 / P(256), Qc / P(384))
    x = 2 * rt(D * Q * eo) + 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
    R, sets = min(R1, h * R0), sum(comb(N, j) for j in range(f + 1)) if falls else 1
    rp = 7 * rt((D * Q + Q + n + 43216 * K * Qs) * 2701 * K * Qs / P(6094))
    Z = sets * R * (P(-219) + P(-540) + Qc ** 2 / P(385) + 4 * (rp + 4 * (P(-219) * 5 + K * Qs * P(-350)) ** (1 - Dec(1) / 181)) ** (1 - P(-14)))
    kb = 512 if wide else 256
    lv = [(R1 * h * h, kb), (R0 * (fld if falls and fields else 1), 256), (R1 * comb(h, 2) + R1, kb), (h, 512), (R0 * h, 512), (Qc, 512), (R1 * Qc, 512)]
    search = 4 * D * Q * sets * R / P(225)
    if not falls:
        hid = sum((2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(b) for m, b in lv + [(2 * R0 * h, 256)])
        cca = R0 * comb(h, 2) * 4 * D * Q / P(256) if kem else 0
        return dict(hid=hid, x=x * x, total=col + hid + cca + (R0 * N) ** 2 / P(256) + (rt(3 * n * eo + P(-1000) + Z) + x) ** 2, search=search)
    xh, eh = sum(2 * rt(D * Q * m / P(b)) for m, b in lv), sum(3 * n * m / P(b) for m, b in lv)
    pairs, mu = comb(N, 2), 2 * R0 / P(256)
    Kem = pairs * 4 * D * Q * R0 / P(256) if kem else Dec(0)
    xk = Dec(cD(lD)) * rt(Kem) + 4 * rt(D * pairs * Q * mu)
    e = 2 * Kem + pairs * (2 * rt(D * Q * mu) + rt(n * mu)) ** 2 + (R0 * pairs) ** 2 / P(256) + eh + N * R0 ** 2 / P(257) + 4 * n * eo + P(-1000)
    return dict(hid=xh * xh, k=xk * xk, x=x * x, total=col + (rt(e + Z) + x + 2 * rt(D * Q * eo) + xk + xh) ** 2, search=search)


def void(row, lD, l0, l1, falls, **o):
    lo, hi = 64.0, 260.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if terms(row, mid, lD, l0, l1, falls, **o)["total"] >= 1 else (mid, hi)
    return hi


print("1. log2 of the small terms at Q = 2^128, n = 2^90, Qc = Qoff = 2^68, Qs = 2^64")
print("   T of N; log2 R0, R1; log2 D | static: hid, x^2, sum, with CCA by search, void from, search in ST | falls: x_hid^2, x_K^2, x^2, sum, with CCA, void from, search in ST times sets")
for row in (ROWS[0], ROWS[3]):
    for l0, l1 in ((0, 0), (0, 24), (10, 24), (10, 40)):
        for lD in (40, 64):
            a, b = terms(row, 128, lD, l0, l1, False), terms(row, 128, lD, l0, l1, True)
            ak, bk = terms(row, 128, lD, l0, l1, False, kem=True), terms(row, 128, lD, l0, l1, True, kem=True)
            print(f"   {row[0]} of {row[1]}; {l0}, {l1}; {lD} | {lg(a['hid']):.1f}, {lg(a['x']):.1f}, {lg(a['total']):.1f}, {lg(ak['total']):.1f}, {void(row, lD, l0, l1, False):.1f}, {lg(a['search']):.1f}"
                  f" | {lg(b['hid']):.1f}, {lg(b['k']):.1f}, {lg(b['x']):.1f}, {lg(b['total']):.1f}, {lg(bk['total']):.1f}, {void(row, lD, l0, l1, True):.1f}, {lg(b['search']):.1f}")
for row in (ROWS[0], ROWS[3]):
    meet = [next(l for l in range(0, 90) if terms(row, 128, 40, 0, l, F, kem=True)["total"] > terms(row, 128, 40, 0, l, F)["search"] / (sum(comb(row[1], j) for j in range(row[2] + 1)) if F and not g else 1))
            for F, g in ((False, True), (True, True), (True, False))]
    print(f"   {row[0]} of {row[1]}, R0 = 1: least log2 R1 at which the sum passes the search in ST: static {meet[0]}, with a guess {meet[1]}, with none {meet[2]}")
wide = [next(l for l in range(0, 90) if terms(row, 128, 40, 0, l, False, kem=True, wide=True)["total"] > terms(row, 128, 40, 0, l, False)["search"]) for row in (ROWS[0], ROWS[3])]
print(f"   the same, static, with inner keys of 64 bytes: {wide[0]} at 7 of 10, {wide[1]} at 17 of 25")
for T, N, f, *_ in (ROWS[0], ROWS[3]):
    t = terms((T, N, f, 6, 1), 128, 40, 0, 24, False)["total"]
    print(f"   {T} of {N}, R1 = 2^24, D = 2^40: a search for one pad under seal among R1 (g - 2) lies {lg(t) - lg(4 * P(168 + 24) * (N - T - 1) / P(256)):.1f} bits under the static sum")
one, flat = terms(ROWS[3], 128, 64, 0, 0, True), terms(ROWS[3], 128, 64, 0, 0, True, fields=False)
gap = lambda t: lg(4 * P(192) / P(225)) - lg(t["hid"])
print(f"   17 of 25, one run, falls: x_hid^2 under the search for one key {gap(one):.1f} bits; control, with one field for all: {gap(flat):.1f}")
need(11 < gap(one) < 12 and gap(flat) > 19, "the count of fields shows")
print(f"   c_D at 2^32, 2^40, 2^64: {cD(32):.2f}, {cD(40):.2f}, {cD(64):.2f}; log2 of C(N, 2) (c_D + sqrt 2)^2 at 17 of 25: {log2(300 * (cD(40) + sqrt(2))**2):.1f}, {log2(300 * (cD(64) + sqrt(2))**2):.1f}")
need(abs(cD(32) - 11.26) < 0.01 and abs(cD(64) - 21.51) < 0.02, "c_D as printed")

print("2. T of N | log2 of sets of f; up to f | hot attempts per session | loss at 2^-192 with 4 releases; with the hot count | log2 of the largest mass of a fraction")
for T, N, f, K, fld, v, p, x1, x2 in ROWS:
    hot = 1.01 * K * (p * (1 + 2**-20))**(T - f)
    loss = lambda c: min(c * 2**(64 + x) / (a * log(2)) + 192 / a for a, x in ((181, x1), (256, x2)))
    mass = log2(sum(exp(-(1024.0 * j)**2 / (2 * v)) for j in range(-8, 9)) / sqrt(2 * pi * v))
    print(f"   {T} of {N}, K = {K} | {log2(comb(N, f)):.1f}; {log2(sum(comb(N, j) for j in range(f + 1))):.1f} | {hot:.1f} | {loss(4):.2f}; {loss(hot):.2f} | {2816 * mass:.0f}")
    need(2816 * mass * (1 - 2**-14) + 1 < -16000, f"the mass at {T} of {N}")
big = P(256)
x1, e1, x2, e2 = rt(2 * big / P(28160)), 2 * big / P(28160), 2 * rt(big * big / P(16000)), 2 * big / P(16000)
bare = e1 + e2 + 2 * (x1 + x2) * rt(1 + e1 + e2) + (x1 + x2) ** 2
print(f"   a bare digest of the contribution, at Q, D, n up to 2^256: 2^{lg(bare):.0f}; masks modulo q move a mass by 2^{log2(1536 * 2**-56 / log(2)):.0f} bit")
need(bare < P(-7000), "the bare digest")
print(f"   too many hot attempts: 2^-{2**14 * 0.0198 / log(2):.0f}; masks of all K attempts add 2^{log2(max(K * T * T for T, _, _, K, *_ in ROWS) * 1280) + 64 - 105.1:.1f} to Lambda_s")
need(exp(0.0198) - 1 <= 1.01 * 0.0198, "the Chernoff step")

print("3. one list with a good signer g, hit signers a and b and sessions 0 and 1; all schedules of binds, tests and falls, at most two falls")
def explore(rule):
    """rule says when g guards: always (stands at each step), bind (stands until it has bound), none. Returns a schedule with a test off the first session."""
    start = (frozenset(), frozenset(), None, True, ())  # bound pairs, fallen, first sessions, guarded so far
    todo, seen = [start], {start[:4]}
    while todo:
        bound, down, first, ok, path = todo.pop()
        up = [z for z in "gab" if z not in down]
        moves = [("bind", z, s) for z in up for s in (0, 1) if (z, s) not in bound and not (z == "g" and any(y == "g" for y, _ in bound))]
        moves += [("test", z, s) for z in up for s in (0, 1) if (z, s) in bound] + [("fall", z, None) for z in up if len(down) < 2]
        for m in moves:
            kind, z, s = m
            b2, d2 = bound | {(z, s)} if kind == "bind" else bound, down | {z} if kind == "fall" else down
            ok2 = ok and not (kind != "fall" and "g" in down and rule == "always") and not (m == ("fall", "g", None) and rule == "bind" and not any(y == "g" for y, _ in bound))
            done = tuple(t for t in (0, 1) if all((y, t) in b2 for y in "gab" if y not in d2))
            f2 = first if first is not None else (done or None)
            if kind == "test" and s in done and ok2 and f2 != (s,):
                return path + (m,)
            key = (b2, d2, f2, ok2)
            if key not in seen:
                seen.add(key)
                todo.append(key + (path + (m,),))
    return None
for rule in ("always", "bind"):
    bad = explore(rule)
    print(f"   {'lemma' if rule == 'always' else 'control'}, g stands {'at each step' if rule == 'always' else 'until it has bound'}: " + ("no test passes off the first session" if bad is None else "a test passes off it: " + " ".join(k + ":" + z + ("" if s is None else str(s)) for k, z, s in bad)))
    need((bad is None) == (rule == "always"), f"the schedules under {rule}")

print("4. a key hashed from two seeds in {0, 1, 2}; a fall exposes the first; the best guess of the second from the whole table, read before and after")
def best_guess(address):
    """address(x, seeds, t) is the entry that the oracle shows at input x and time t. Entries are fair bits, so only the cells that change matter."""
    cells, total = list(product(range(3), repeat=2)), Fraction(0)
    for s1 in range(3):
        moved = [[address(x, (s1, s2), 0) != address(x, (s1, s2), 1) for x in cells] for s2 in range(3)]
        for d in product((0, 1), repeat=9):
            total += max(Fraction(1, 2**sum(m)) if all(a or not b for a, b in zip(m, d)) else Fraction(0) for m in moved)
    return total / 9
full = lambda x, s: tuple("symbol" if a == b else a for a, b in zip(x, s))
RULES = [("lemma, exposed seeds are read as symbols", lambda x, s, t: ("symbol" if t and x[0] == s[0] else x[0], x[1])),
         ("control, an entry shows once all its listed seeds are exposed", lambda x, s, t: full(x, s) if t and x[1] != s[1] else x),
         ("control, the first field whose holders stand decides", lambda x, s, t: x if x[t] == s[t] else full(x, s))]
for name, rule in RULES:
    g = best_guess(rule)
    print(f"   {name}: {g} = {float(g):.3f}")
    need((g == Fraction(1, 3)) == name.startswith("lemma"), name)

print("5. 7 of 10: dealer 0 is resumed after step 1 on views that cheater 9 makes by a new entry; pair keys of 16 bits; 40 trials")
H = lambda *x, size=32: hashlib.shake_256(repr(x).encode()).digest(size)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b))
HOLD, CHEAT = list(combinations(range(10), 4)), {7, 8, 9}
def pair_search(trial, views, named):
    """Gives the calls under seal until a guess meets a pad, and the hidden seeds that it opens and that the holder took on view 0."""
    seal = lambda key, m, view: H("seal", key, m, view if named else None)
    pair = lambda view, l: H("pair", view, 0, l, H("encapsulation", trial, 0, l), H("encapsulation", trial, l, 0), size=2)
    step2 = lambda view: {(l, m): xor(H("draw", trial, "seed", m), seal(pair(view, l), m, view)) for m, U in enumerate(HOLD) if U[0] == 0 for l in U[1:]}
    view = [H("view", trial, "entry of 9", v) for v in range(views)]
    sent = [step2(v) for v in view]
    # The adversary: the bodies of step 2, and the pair keys of cheater 9. If the input names the view, a call serves one view, so it keeps to one.
    m0 = HOLD.index((0, 1, 2, 9))
    seed = xor(sent[0][9, m0], seal(pair(view[0], 9), m0, view[0]))
    pads = {xor(sent[v][l, m0], seed): (v, l) for v in range(views) for l in (1, 2)}
    for calls in range(1, 2**16 + 1):
        guess = (calls - 1).to_bytes(2, "little")
        if seal(guess, m0, view[0]) in pads:
            break
    v, l = pads[seal(guess, m0, view[0])]
    opened = {m: xor(x, seal(guess, m, view[v])) for (j, m), x in sent[v].items() if j == l and not CHEAT & set(HOLD[m])}
    return calls, sum(x == xor(sent[0][l, m], seal(pair(view[0], l), m, view[0])) for m, x in opened.items())
mean = {}
for name, views, named in (("64 views", 64, False), ("control, one view", 1, False), ("control, 64 views and an input that names the view", 64, True)):
    got = [pair_search(t, views, named) for t in range(40)]
    mean[name] = sum(c for c, _ in got) / 40
    print(f"   {name}: {mean[name]:.0f} calls in the mean, against 2^16 / (pads + 1) = {2**16 / (2 * (1 if named else views) + 1):.0f}; "
          f"the key opens {min(n for _, n in got)} of the {sum(not CHEAT & set(U) for U in HOLD)} hidden seeds of view 0")
    need(all(n == 10 for _, n in got) and (mean[name] < 1000) == (name == "64 views"), name)
print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
sys.exit(bool(failed))
