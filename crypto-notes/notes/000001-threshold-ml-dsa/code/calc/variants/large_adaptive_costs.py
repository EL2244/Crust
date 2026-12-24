"""Counts, terms and prices of proofs/seed-engine-large-adaptive.md.

Run:  python3 large_adaptive_costs.py        (seconds)
Part 6, on limit 6, is a rough count from the degrees of the rings, with no timing.
"""
import sys
from functools import lru_cache
from math import ceil, comb, log2
from pathlib import Path

from _large import Large

HERE, q, bad = Path(__file__).resolve().parent, 8380417, []
sys.setrecursionlimit(10 ** 5)
QT = {}
exec((HERE / "engine_quantum_terms.py").read_text().split("\ndef controls():")[0], QT)
add, LQ = QT["add"], log2(q)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@lru_cache(None)
def A(n, d, w):
    """Johnson's upper bound on sets of size w among n of which each two differ in d / 2 members or more."""
    h, w = d // 2, min(w, n - w)
    if w <= h:
        return 1 if w < h else n // h
    den = w * w - w * n + h * n
    return min(comb(n, w), h * n // den if den > 0 else comb(n, w), n * A(n - 1, d, w - 1) // w, n * A(n - 1, d, w) // (n - w))


def counts(M, f):
    """The guess, the factor of the test of form, the bound on systems, and that for single wires."""
    d = f + (M - 2 * f + 1) // 2 - 1
    return log2(sum(comb(M, j) for j in range(f + 1))), log2(comb(M, d + 2)) - log2(comb(M - f - 1, d + 1)), log2(A(M, 2 * (M - f - d), f)), A(M, 2 * (M - 2 * f), f)


def rings(w, more):
    """Bits of a binary check ring, and the degree over F_q, that are 'more' bits larger than the printed ones."""
    return -(-(-(-256 // w) * w + ceil(more)) // w) * w, 11 + ceil(more / LQ)


inv = lambda r, n=3: add(log2(n) - r[0], -r[1] * LQ)      # the sum of 1 / k over bits, two rings and residues, as in key generation
PROFILES = ("printed", "W", "F", "all")


def sizes(name, w, n0, L):
    """Rings of the rows and of the test of form, and one more echo."""
    return {"printed": (0, 0, 0), "W": (L, n0, 0), "F": (0, max(n0, 2 * L), 1), "all": (max(L, n0), max(L, n0), 0)}[name]


def call(name, w, n0, L, n=3):
    a, b, first = sizes(name, w, n0, L)
    return max(1 + (add(n0, 2 * L - 1) if first else n0) + inv(rings(w, b), n), log2(14) + (0 if first else L) + inv(rings(w, a), n))


old, P = Large.batch, {}


def batch(s, entries, rs=(), leaves=0, dealers=None, primes=(), **kw):
    def run(more):
        keep, (s.ell, deg) = s.ell, rings(s.w, more)
        kw["n_rho"] = 9 + (s.ell - 256) // 23
        x = old(s, entries, rs, leaves, dealers, [(32, n) for _, n in primes], **kw)
        wide, M, f, d, k = ceil(23 * deg / 8) - 32, s.M, s.f, s.d, s.k      # the further bytes of an element over F_q, by the same formulas
        y = old(Large(M, f, s.g, k, s.w, s.l, s.columns), 2, (), 0, None, [(wide, n) for _, n in primes])
        z = old(Large(M, f, s.g, k, s.w, s.l, s.columns), 2, (), 0, None, [(0, n) for _, n in primes])
        for side in ("up", "parts"):
            for key in ("form", "levels", "end"):
                x[side][key] += y[side][key] - z[side][key]
        s.ell = keep
        return x
    a, b = run(P["rows"]), run(P["form"])
    a["up"]["form"], a["parts"]["form"] = b["up"]["form"], b["parts"]["form"]
    a["up"]["echoes"] += P["echo"] * 32 * (s.M - 1) + P["note"] - 32
    a["parts"]["echoes"] += P["echo"] * 32 + (P["note"] - 32) * (s.M - 1)
    return dict(a, sent=sum(a["up"].values()), down=sum(a["parts"].values()), rounds=a["rounds"] + 2 * P["echo"])


def load(name):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().rsplit('if __name__ == "__main__":', 1)[0], space)
    return space


Large.batch = batch
T = load("tables_large_costs.py")
SET = ((25, 8, 17, 5, 3, (30, 255)), (34, 11, 23, 6, 3, (36, 270)), (50, 16, 34, 8, 4, (36, 288)), (64, 21, 43, 8, 4, (44, 264)), (100, 33, 67, 8, 4, (68, 272)), (128, 42, 86, 8, 4, (66, 264)), (200, 66, 134, 8, 4, (70, 280)))


def price(name, M, f, t, w, l, size, note=32, fn=None):
    _, n0, L, _ = counts(M, f)
    P.update(zip(("rows", "form", "echo"), sizes(name, w, n0, L)), note=note)
    return fn(Large(M, f, 2, w=w, lanes=l)) if fn else T["rows"](Large(M, f, 2, w=w, lanes=l), t, size)


print("1. Controls")
check("the bound on sets gives %s, and the known sizes are 14, 759, 22, 112 and 2,576" % [A(8, 4, 4), A(24, 8, 8), A(12, 6, 6), A(16, 6, 6), A(24, 8, 12)], (A(8, 4, 4), A(24, 8, 8), A(12, 6, 6), A(16, 6, 6)) == (14, 759, 22, 112) and A(24, 8, 12) >= 2576)
x = [price("printed", *s) for s in SET]
check("the printed profile returns the printed bytes: %s" % ["%.0f; %.0f" % (y["kB"], y["down"]) for y in x], [(round(y["kB"]), round(y["down"])) for y in x] == [(97, 72), (100, 74), (76, 57), (69, 51), (57, 43), (55, 42), (58, 45)])
check("with one system and two binary rings a call has 2^%.2f, printed as 2^-248.8" % (log2(14) + inv((256, 11), 2)), -248.9 < log2(14) + inv((256, 11), 2) < -248.8)
check("the guess at 67 of 100 is the 88.8 and 87.9 bits of the tools", [round(counts(100, 33)[0], 1), round(log2(comb(100, 33)), 1)] == [88.8, 87.9])
check("with one spare point the factor of the test is the number of sets: %s" % [round(2 ** counts(m, f)[1]) for m, f in ((7, 2), (9, 3))], all(round(2 ** counts(m, f)[1]) == comb(m, f) for m, f in ((7, 2), (9, 3))))
check("with two spare points among ten it is %d, against %d sets" % (round(2 ** counts(10, 3)[1]), comb(10, 3)), round(2 ** counts(10, 3)[1]) == 35 < comb(10, 3))

print("2. Bits: the guess; sets of f; the factor of the test; systems; systems on single wires; loss on key-only forgery at 2^-128 and 2^-192; the far end under the guess")
KEY = log2(1 / 0.98)
for M, f, *_ in SET + tuple((m, 16) for m in (35, 39, 43, 47)):
    g, n0, L, one = counts(M, f)
    print("   %d, %d: %.1f; %.1f; %.1f; %.1f; %d; %.2f, %.2f; %.1f" % (M, f, g, log2(comb(M, f)), n0, L, one, *(ceil(100 * (b + KEY + log2(comb(M, f)) / 256)) / 100 for b in (0.6875, 0.9375)), g - 100))
print("   the static loss at 2^-128 and 2^-192: %.2f and %.2f, with a dealer %.2f and %.2f (inputs: 0.6875 and 0.9375, the losses that tables_large_costs.py computes, rounded up, and the proved share 0.98 of generated keys that pass)" % tuple(ceil(100 * (b + k)) / 100 for k in (KEY, 0) for b in (0.6875, 0.9375)))
link = lambda w, more, n=0: add(-(n or 9 + (rings(w, more)[0] - 256) // 23) * LQ, log2(q + 1) + 43 - rings(w, more)[0])
print("3. The engine's terms at 2^128 calls, 2^62 batches, 2^62 links and 2^76 tests: static; under the guess; under falls as printed, W, F and all; rings of W (rows; form) and of F (form)")
for M, f, t, w, l, size in SET:
    g, n0, L, _ = counts(M, f)
    rest = lambda n, r: add(log2(n) + 128 - 256, 76 - 256, r)
    each = lambda name: add(128 + call(name, w, n0, L), rest(f + 1, 62 + add(0 if name == "F" else L, log2(f + 2)) + inv(rings(w, sizes(name, w, n0, L)[0]))), 62 + L + link(w, 0 if name == "printed" else L))
    static = add(128 + call("printed", w, 0, 0), rest(1, 62 + 2 + inv(rings(w, 0))), 62 + link(w, 0))
    print("   %d: %.2f; %.2f; %s; %s; %s and %s" % (M, static, static + g, ", ".join("%.2f" % each(n) for n in PROFILES), rings(w, L), rings(w, n0), rings(w, max(n0, 2 * L))))
print("   the link for one run, static and times the systems, as printed, under W with nine sums and with the sums of W:", ", ".join("%d: %.0f, %.0f, %.0f, %.0f" % (M, link(w, 0), *(counts(M, f)[2] + link(w, a, n) for a, n in ((0, 9), (counts(M, f)[2], 9), (counts(M, f)[2], 0)))) for M, f, _, w, *_ in SET))
check("under W the load of an opened coin keeps 2^l q^-n over 2^49, with n <= 11 and l <= 320", all(x - (9 + (x - 256) // 23) * LQ >= 49 and 270 <= x <= 320 and (x - 256) // 23 <= 2 for x in (rings(w, counts(M, f)[2])[0] for M, f, _, w, *_ in SET)))
print("4. Frazil, kB sent; received per later signature: printed | W | F | all | W with notes of 64 bytes and a coin of two elements; key generation printed | W")
for s in SET:
    M, f, t, w, l, size = s
    row = [price(n, *s) for n in PROFILES]
    z, e = price("W", *s, note=64), Large(M, f, 2, w=w, lanes=l)
    tries, coin = row[0]["rounds"] / 3, e.drawn(e.ell, "residue", True)
    more = [tries * (e.ell + c) / 8e3 for c in coin]
    kg = [price(n, *s, fn=T["keygen"]) for n in ("printed", "W")]
    bits = 256 * (e.drawn(1, "wire", True)[0] - e.drawn()[0]) / 8
    print("   %d: %s | %.2f; %.2f || %s; rho on single wires %.0f bytes more" % (M, " | ".join("%.3f; %.3f" % (y["kB"], y["down"]) for y in row), z["kB"] + more[0], z["down"] + more[1], " | ".join("%.0f; %.0f" % k for k in kg), bits))
print("   rounds after the message on these rows: %.2f to %.2f" % (lambda r: (min(r), max(r)))([price(n, *s)["rounds"] for n in PROFILES for s in SET]))
x = [(price(n, *SET[4][:5], (8, 68)), price(n, *SET[4], fn=lambda e: T["rows"](e, 67, (3, 4), first=True, profile=(50, 68, 13))), price(n, *SET[4], fn=lambda e: T["rows"](e, 67, (68, 272), chain=(3, 1)))) for n in PROFILES[:3]]
print("   among 100, batches of 8 and 68; a first batch; a chain of three at once, printed | W | F:", " | ".join(", ".join("%.1f/%.1f" % (y["kB"], y["down"]) for y in row) for row in x))
for m in (35, 47):      # the further test of rule (K), on bits and residues: notes, an echo, a list with its MACs and blinds
    kg = price("W", m, 16, 33, 6, 3, 0, fn=lambda e: e.batch(2, primes=[(32, 2)]))
    print("   the further test among %d: %.1f kB sent, %.1f received" % (m, (kg["up"]["form"] + 64 * (m - 1) + 32) / 1e3, (kg["parts"]["form"] + 32 * (m + 1)) / 1e3))
print("   beside 16 corrupt, printed | W | F:", "; ".join("%d: " % m + " | ".join("%.0f/%.0f" % (y["kB"], y["down"]) for y in (price(n, m, 16, max(33, (m + 18) // 2), 6, 3, (36, 270)) for n in PROFILES[:3])) for m in (35, 39, 43, 47)))

root, col, theta, hc, c_d, DEL, n, NONE = QT["root"], QT["col"], QT["theta"], QT["hc"], QT["c_d"], QT["DEL"], QT["N_"], -1e9


def quantum(M, f, w, Q, D, falls, name="W", long=True, named=False, priced=False, honest=None, parts=False, runs=0, links=0, apart=False, built=False, tie=False, three=False):
    """All oracle terms for one run of pair keys and one key, with 2^62 batches and 2^65 attempts. long: options (Q1) and (Q2).
    tie: keys from the run with no link, with the terms of Theorem 1 of proofs/tables-large-keys-adaptive.md. No batch then has more than two binary rings.
    runs: log2 of the number R of runs. apart: labels under pair keys name no run, so the first use of Lemma 1 of the ledger has m = 2R.
    three: each run has a set-up of keys of three, which the label of the wedge does not name, so the second use has m = R."""
    _, n0, L, _ = counts(M, f) if falls else (0, 0, 0, 1)
    a, b, first = sizes(name, w, n0, L)
    s, th, u, h = add(Q, n), theta(Q, D, n), (D + Q) / 2 - 128, honest or M
    v, nct, m, short = s / 2 - 128, runs + log2(M * (M - 1)), log2(M), DEL if long else -256
    H = lambda e: hc(e, QT["W"], QT["NU"], Q, D, n)
    big = rings(w, L if name != "printed" else 0)[0]      # key generation has the link, and takes (W) beside (F)
    links, own, tree, nb = (NONE, 1.02, -263, 2) if tie else (links, 1, L + 1 - big, 3)
    om = add(62 + m + short, links + 1 + L - big)
    lk = root((s + om) / 2, add(H(1 + (add(n0, 2 * L - 1) if first else n0) + inv(rings(w, b), nb)), H(log2(14 * own) + (0 if first else L) + inv(rings(w, a), nb)), H(tree), n + 62 + m + DEL, add(n, s) + om))
    circ = add(76 - 256, 62 + add(L, log2(f + 2)) + inv(rings(w, a), nb), links + L + link(w, L if name != "printed" else 0), -256, th - 256 if long else NONE)
    xl, el = add(1 + (D + Q + add(-255, n + DEL)) / 2, n + (1 + s + DEL) / 2), add(n - 255, 1 + 2 * n + DEL, s + n + DEL)
    sw = s + 65 + add(short, -627)
    core = add(col(Q, D, n), th + DEL, log2((1 + tie * 2 ** -13) / 0.98) + M * 2.0 ** (65 - 88.4) * 1.45 + add(-216, root((1 + sw) / 2, add(n + short, 65 - 370, -100, 1 + sw))))
    x0, e0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2), add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    kem = runs + log2(h * (h - 1)) + (2 + 2 * u if priced else NONE)
    if not falls:
        rest = add(lk, circ, log2(5) + th - 256, m + 65 + th - 384, el, col(Q, D, n), add(log2(5) + n, 2 * nct) - 256, core)
        return root(x0, add(e0, kem, root(xl, add(rest, 1 + th - 256)) if named else root(add(2 + u, 1.5 + nct + v, xl), rest)))
    A_ = 2 + Q - 256 + 0.01
    xk, ek = (add(log2(c_d(D)) + kem / 2, 2 + (D + A_) / 2), add(1 + kem, root(1 + (D + A_) / 2, 2 + n - 256 + 0.01))) if named else (add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256))
    n1, n2 = add(nct, m + tie), add(runs + log2(comb(M, 3)), log2(comb(M, 2)), m)
    if built:      # own keys and notes from F on 32 fresh bytes for each batch
        n1, n2 = add(n1, 63 + m), add(n2, 62 + m)
    x2 = add(1.5 + (runs / 2 if apart else 0) + u, 1 + (runs / 2 if three else 0) + u, v + n1 / 2, v + n2 / 2, (s + m + 65 - 384) / 2, x0)
    e2 = add(add(0, 1 + apart * runs, three * runs) + n - 256, s + add(n1, n2) - 256, 2 * add(n1, n2) - 256, s + m + 65 - 384, e0, col(Q, D, n))
    return (lk, s + om + 2, 3 + sw, 2 * xk, 2 * x2, 2 * xl) if parts else root(x0, add(e0, ek, root(add(xk, x2, xl), add(lk, e2, circ, el, core))))


up = lambda x: "void" if x > -1 else QT["up"](x)
x = quantum(25, 8, 8, 128, 64, False, "printed")
check("control: the static terms among 25 at 256 bits are 2^%s, within a bit of the 2^-54.3 that Frazil on seeds prints, since here luck stands under the root" % up(x), abs(x + 54.3) < 1)
print("5. Quantum queries, Q = 2^128: static as printed, with (Q1) and (Q2), named | the guess | falls as printed | falls under W with short notes and coin, with (Q1) and (Q2), named, priced, named and priced | F, named")
for D in (64, 40):
    for M, f, t, w, *_ in SET:
        guess = add(*[log2(comb(M, j)) + quantum(M, f, w, 128, D, False, "printed", honest=M - j) for j in range(f + 1)])
        print("   D 2^%d, %d: %s %s %s | %s | %s | %s %s %s %s %s | %s" % (D, M, *map(up, (quantum(M, f, w, 128, D, False, "printed", False), quantum(M, f, w, 128, D, False, "printed"), quantum(M, f, w, 128, D, False, "printed", named=True), guess,
              quantum(M, f, w, 128, D, True, "printed", False), quantum(M, f, w, 128, D, True, "W", False), quantum(M, f, w, 128, D, True), quantum(M, f, w, 128, D, True, named=True),
              quantum(M, f, w, 128, D, True, priced=True), quantum(M, f, w, 128, D, True, named=True, priced=True), quantum(M, f, w, 128, D, True, "F", named=True)))))
    print("   parts among 100 under W, short notes and coin: luck %s, notes %s, coin %s, secrets of ML-KEM %s, keys %s, shut values %s" % tuple(map(up, quantum(100, 33, 8, 128, D, True, "W", False, parts=True))))
first = lambda M, f, **k: next((r for r in range(61) if quantum(M, f, 8, 128, 64, True, runs=r, **k) > -33), "over 60")
print("   log2 of the runs of pair keys at which the bound passes 2^-33, plain, priced, named, named and priced:", {M: [first(M, f, named=a, priced=b) for a in (False, True) for b in (False, True)] for M, f in ((100, 33), (200, 66))})
print("   named, where labels under pair keys do not name their run:", {M: first(M, f, named=True, apart=True) for M, f in ((100, 33), (200, 66))})
tenths = lambda M, f, **k: next(r / 10 for r in range(610) if quantum(M, f, 8, 128, 64, True, runs=r / 10, named=True, apart=True, **k) > -33)
print("   the same if each run has a set-up of keys of three, which labels do not name:", {M: first(M, f, named=True, apart=True, three=True) for M, f in ((100, 33), (200, 66))}, "| in tenths of a bit, on pair keys and on keys of three:",
      {M: [tenths(M, f, three=x) for x in (False, True)] for M, f in ((100, 33), (200, 66))}, "| the bound among 100 at 2^26 and 2^27 runs on keys of three:", [up(quantum(100, 33, 8, 128, 64, True, runs=r, named=True, apart=True, three=True)) for r in (26, 27)])
print("   own keys and notes from F on 32 bytes, among 100, short, long and named:", {D: [up(quantum(100, 33, 8, 128, D, True, "W", a, named=b, built=True)) for a, b in ((False, False), (True, False), (True, True))] for D in (40, 64)})
print("   one link adds 2^%.1f among 100 at any depth; with 2^62 links, falls under W at depth 2^40 give %s" % (2 + 128 + 1 + counts(100, 33)[2] - 280, up(quantum(100, 33, 8, 128, 40, True, links=62))))
wide = lambda M, f, w: counts(M, f)[0] + add(128 + log2(14) + inv(rings(w, counts(M, f)[0])), 128 - 256, 76 - 256)
print("   the guess on rings that are wider by the guess, engine's terms:", ", ".join("%d: %.1f" % (M, wide(M, f, w)) for M, f, _, w, *_ in SET))
_, n0, L, _ = counts(100, 33)
# The work of the test of form on a wire is linear in the degree: under layout 3 a run of wires joins along a basis before one product, and else a party sums over b before the product with alpha_a.
# In Galois rings and over F_q a coefficient takes a word. An element for bits takes whole words of 64 bits, and a product takes the power 1.58 of their number, as in _sets_yedoma_costs.py.
print("6. Growth of the work of the check among 100 under W: on rows, from linear in the degree to its square | in the test of form, on wires of a program and on those of the check, whose number grows with the ring for rows")
for name, a, b, c in zip(("Galois rings", "F_q"), rings(8, 0), rings(8, L), rings(8, n0)):
    print("   %s, degree %d to %d and %d: %.2f to %.2f | %.2f and %.2f" % (name, a, b, c, b / a, (b / a) ** 2, c / a, b * c / a ** 2))
a, b, c = (rings(8, x)[0] for x in (0, L, n0)); x, y = (ceil(z / 64) / ceil(a / 64) for z in (b, c)); test = sorted((y ** 1.58 * a / c, y))
print("   bits, %d to %d and %d words: %.2f for sums to %.2f for products | %.2f to %.2f and %.2f to %.2f, along a basis or by sums over b" % (*(ceil(z / 64) for z in (a, b, c)), x, x ** 1.58, *test, *(z * b / a for z in test)))
sys.exit(1 if bad else 0)
