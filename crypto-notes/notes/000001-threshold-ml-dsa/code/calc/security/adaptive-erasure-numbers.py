# The numbers for proofs/adaptive-quantum-erasure.md.
# Run: python3 adaptive-erasure-numbers.py
from math import log2, sqrt, log, sinh, cosh

EK = CT = 1568
SIG = 4627  # ML-DSA-87
kb = lambda b: "%.1f kB" % (b / 1e3)
share = lambda b, mb: "%s (%.1f%%)" % (kb(b), 100 * b / (mb * 1e6))
N, T = 25, 17
print("Table 1: added bytes sent at 17 of 25 (base sizes in MB from the specifications)")
for name, b, mb in [
    ("majority Moulin key generation, signed", EK + SIG, 0.68), ("majority Moulin key generation, covered", EK + CT * (N - 1), 0.68),
    ("majority Moulin resharing, old party, signed", EK + SIG, 0.110), ("majority Moulin resharing, old party, covered", EK + CT * N, 0.110),
    ("changing committees, packed batch of 32", EK + SIG + 32 * (N - 1), 6.26),
    ("unaided Moulin key generation", EK + CT * (N - 1), 6.07), ("unaided Moulin resharing, old party", EK + CT * N, 5.17),
    ("unaided Moulin resharing, new party", EK + CT * (T + N - 1), 0.069),
    ("Graupel key generation, not an uploader", EK + CT * (N - 1), 43.1), ("Graupel resharing, old party", CT * N, 2.95),
]:
    print("  %-44s %s" % (name, share(b, mb)))
print("  %-44s %s" % ("Graupel resharing, new party", kb(EK + CT * (N - 1))))
print("  %-44s %s" % ("Gyre key generation, member", kb(EK + SIG)), "; newcomer", kb(64 + EK + 2 * SIG + CT * (2 * N - 1)), "of which links", kb(CT * (N - 1)), "; stored", 64 * N, "bytes")
print("  %-44s %s" % ("Flurry, each party; party 1 built", kb(CT * (N - 1) + 2 * 3309)), ";", kb((CT + 3309) * (N - 1)))
print("  %-44s %s" % ("Varve, session", kb(SIG + 48 * (N - 1))))
print("  double keys:", kb((2 * EK + CT + 128) * (N - 1) + 2 * SIG))
print("  the record of rule (B1): %s a key run by hashes of 32 bytes, or %s in all by serial numbers with a window of 64, and %s with one of 384, at 255 peers" % (kb(32 * 255), kb(16 * 255), kb(56 * 255)))

lam = lambda w: 1.0 if w == 0 else (w + 1) * (1 + 1 / w) ** w
Z = lambda keys, m: max(keys, m)   # targets, each at 4 D Q / 2^256: the seeds of all keys, or the ciphertexts to one key
E256 = 1                           # Never shown on 32 bytes, in the same unit
swap = lambda nk, m, no: min(nk * m, 2 * lam(no) * Z(nk / (no + 1), m))
early = lambda nk, m, no: 2 * min(nk * (m + E256), lam(no) * (Z(nk / (no + 1), m) + E256))
T64 = lambda planted: 2            # eps_tag where pair keys have 64 bytes: x_K^2 alone
NK = 2 * (2 * 2 ** 22 + 1)         # keys in one class of 32-byte pair keys, unaided Moulin at 2^22 resharings
T32 = lambda planted: (sqrt(2) + 2 * sqrt(min(NK, 2 * max(planted, 1)))) ** 2   # two levels of keys, under the planted secrets alone
auth = lambda nk, m, no, tag=T64: min(nk * (m + tag(1)), lam(no) * (Z(nk / (no + 1), m) + tag(nk / (no + 1))))
coins = lambda nk, m: nk * m * (3 + 2 * E256 + 2)   # key runs with kept coins pay for each ciphertext
cD = lambda d: 1 + min(J * sinh(d * log(2) / 2 / J) / sqrt(cosh(d * log(2) / 2 / J)) for J in range(1, 60))

def table(Q, D):
    u = 2 + D + Q - 256
    g = lambda y: "void" if y >= 0 else "%.1f" % y
    f = lambda x: g(log2(x) + u)
    two = lambda a, b: f(a) if f(a) == f(b) else "%s; %s" % (f(a), f(b))
    n0q = lambda n: f(4 * (2 ** D + 1) * n)
    def k1(n):  # Theorem K1, part 1, named inputs: 16 D A = 8 units and E = 2 units
        return f((cD(D) * sqrt(n) + sqrt(8)) ** 2 + n + 2)
    rows = []
    for name, old, made, nk, m, falls, nl, ml, listed, tag, static in [
        ("majority Moulin, 17 of 25, one key run", 600, 600, 25, 24, 8, 25, 24, 25, T64, 24),
        ("majority Moulin, two committees of 128, 2^23 key runs", 2 ** 39, 2 ** 39, 2 ** 31, 255, 126, 256, 255 * 2 ** 23, 384, T64, 2 ** 31),
        ("majority Moulin, 2^20 places, 2^23 key runs", 2 ** 51, 2 ** 39, 2 ** 31, 255, 2 ** 20, 2 ** 20, 2 ** 31, 2 ** 21, T64, 2 ** 31),
        ("unaided Moulin, Graupel, 128 parties, 2^22 resharings", 2 ** 38, 2 ** 38, 2 ** 30, 255, 2 ** 29, 2 ** 29, 383, 2 ** 30, T32, 2 ** 38),
    ]:
        cell = lambda w: (swap(nk, m, w) + auth(nl, ml, w, tag), swap(nk, m, w) + auth(nk, m, w, tag) + nl, swap(listed, m, w) + auth(listed, m, w, tag))
        a, b = cell(falls), cell(min(falls, 2 ** 10))
        rows.append((name, n0q(old), k1(old) + ("" if made == old else " (%s)" % k1(made)), two(a[0], b[0]), two(a[1], b[1]), two(a[2], b[2]), f(static)))
    kept = None
    for name, old, n, runs, kruns, places, static in [
        ("changing committees, 25 parties, 2^41 runs", 600 * 2 ** 41, 25, 2 ** 41, 2 ** 22, 25 * 2 ** 13, 24 * 2 ** 41),
        ("changing committees, 128 parties, 2^71 ciphertexts", 2 ** 71, 128, 2 ** 57, 2 ** 23, 2 ** 20, 127 * 2 ** 57),
    ]:
        ff = (n - 1) // 3
        cell = lambda w: early(n * runs, n - 1, w * 3 * n) + auth(n * runs, n - 1, w * 3 * n) + coins(2 * n * kruns, 2 * n - 1) + places
        rows.append((name, n0q(old), k1(old), "", two(cell(places * ff // n), cell(2 ** 10)), "", f(static)))
        kept = kept or f(coins(16 * places, 2 * n - 1) + places)
    k = 2 ** 22
    rows.append(("Gyre, 17 of 25, 2^22 resharings", n0q(1225 * k), k1(1225 * k), "", two(swap(50 * k, 25, 8 * k), swap(50 * k, 25, 2 ** 10)), "", f(1225 * k)))
    k = 2 ** 20  # 25 keys times 24 ciphertexts a list; inputs name no ciphertext, so Theorem K1 takes its general form: 16 D A = 4 n units and E = n units
    rows.append(("Flurry, 17 of 25, 2^20 lists", n0q(600 * k), f(((cD(D) + 2) ** 2 + 2) * 600 * k), "", "", two(swap(25 * k, 24, 16 * k), swap(25 * k, 24, 2 ** 10)), f(600 * k)))
    n, nk = 2 ** 34, 2 ** 34 / 99  # a claim of secrecy pays the root; inputs name no ciphertext, so D A = n / 4 units
    both = 2 * (cD(D) * sqrt(n) + 2 * sqrt(n))
    rows.append(("Varve, 100 parties, 2^34 ciphertexts", g(1 + (log2(2 ** D + 1) + 34 + u) / 2), g(log2(both) + u / 2), "",
                 two(early(nk, 99, int(nk * 0.33)), early(nk, 99, 2 ** 10)), "", ""))
    return rows, kept
rows, kept = table(128, 32)
print("Table 2: Lemma N0-Q | Theorem K1 | covered | signed | listed | static; with all falls; 2^10 falls")
for r in rows:
    print("  " + " | ".join(r))
unit = lambda x: "%.1f" % (log2(x) - 94)
print("  uniform keys of a forgery: 64 bytes %s; unaided Moulin %s; Gyre %s; Flurry %s"
      % (unit(2), unit((sqrt(2) + 2 * sqrt(NK)) ** 2), unit((sqrt(2) + 1) ** 2), unit((sqrt(2) + sqrt(25 * 2 ** 20)) ** 2)))
print("  Varve at Q = D = 2^64:", " | ".join(table(64, 64)[0][-1][1:5]))
epsG = 21.7 - 256  # (N_r + 2) / 2^256, as adaptive-seed-numbers.py has it at 2^20 epochs
uni = lambda Q, D: log2(9) + (D + Q + epsG) / 2
print("  uniform keys of the seed: %.1f, and %.1f at Q = D = 2^64" % (uni(128, 32), uni(64, 64)))
print("  double keys at 2^39 pairs: %.1f; kept keys, row 5: %s; static idea at 2^52 slots, advantage 0: %.1f"
      % (log2(3 * (Z(2 ** 39, 1) + E256)) - 94, kept, 52 + log2(2 * E256 + 2) - 94))
print("  reprogramming in Lemma 2 at 2^71 ciphertexts: %.1f" % ((129 + 71 - 512) / 2))

print("Table 3: the signed form with both rules | without (B1) | without (B1), 2^10 live keys at a fall; all falls; 2^10 falls")
pair = lambda fn, w: unit(fn(w)) if unit(fn(w)) == unit(fn(min(w, 2 ** 10))) else "%s; %s" % (unit(fn(w)), unit(fn(min(w, 2 ** 10))))
void = lambda s: "; ".join("void" if float(x) >= 0 else x for x in s.split("; "))
bare = {}
for name, nk, falls, nl in [("majority Moulin, two committees of 128", 2 ** 31, 126, 256), ("majority Moulin, 2^20 places", 2 ** 31, 2 ** 20, 2 ** 20)]:
    c = lambda m, live: (lambda w: swap(nk, m, min(nk, w * live)) + auth(nk, m, min(nk, w * live)) + nl)
    bare[name] = [pair(c(255, 1), falls), pair(c(255 * 2 ** 23, 1), falls), pair(c(255 * 2 ** 23, 2 ** 10), falls)]
    cov = lambda w: swap(nk, 255 * 2 ** 23, w) + auth(nl, 255 * 2 ** 23, w)
    print("  %s | %s | covered, without (B1): %s; with (B1) and 2^10 live keys: %s" % (name, " | ".join(bare[name]), pair(cov, falls), pair(c(255, 2 ** 10), falls)))
for name, n, runs, kruns, places in [("changing committees, 25 parties", 25, 2 ** 41, 2 ** 22, 25 * 2 ** 13), ("changing committees, 128 parties", 128, 2 ** 57, 2 ** 23, 2 ** 20)]:
    ff = (n - 1) // 3
    c = lambda r, live: (lambda w: early(n * runs, (n - 1) * r, w * live) + auth(n * runs, (n - 1) * r, w * live) + coins(2 * n * kruns, (2 * n - 1) * min(r, kruns)) + places)
    bare[name] = [pair(c(1, 3 * n), places * ff // n), void(pair(c(runs, 3 * n), places * ff // n)), void(pair(c(runs, 2 ** 10), places * ff // n))]
    print("  %s | %s" % (name, " | ".join(bare[name])))
k = 2 ** 22
c = lambda r, live: (lambda w: swap(50 * k, 25 * r, min(50 * k, w * live)))
print("  Gyre, 17 of 25 | %s | %s | %s" % (pair(c(1, 1), 8 * k), pair(c(k, 1), 8 * k), pair(c(k, 2 ** 10), 8 * k)))
print("  Gyre, 2^22 reruns of one resharing: Theorem K1 %s on 1,225 links, the variant %s" % (unit((cD(32) * sqrt(1225) + sqrt(8)) ** 2 + 1227), unit(swap(50 * k, 25, 16))))
print("  Flurry, the ML-KEM term and the term on uniform keys together: %s; %s" % tuple(unit(swap(25 * 2 ** 20, 24, w) + (sqrt(2) + sqrt(25 * 2 ** 20)) ** 2) for w in (16 * 2 ** 20, 2 ** 10)))

print("Table 4: margin at depth 2^40 and 2^64, 17 of 25, 2^22 resharings, new keys for each committee")
k, m = 2 ** 22, 17 + 24
nct = k * (2 * 17 * 25 + 600)
low = lambda w: max(swap(42 * k, m, w) + auth(25 * k, m + 25, w), swap(42 * k, m, w) + auth(42 * k, m, w) + 25 * k)
for name, loss in [("static, one hybrid", lambda d: nct), ("Lemma N0-Q", lambda d: 4 * (2 ** d + 1) * nct), ("Theorem K1", lambda d: (cD(d) ** 2 + 1) * nct),
                   ("erasure, all falls", lambda d: low(8 * k)), ("erasure, 2^10 falls", lambda d: low(2 ** 10))]:
    print("  %-22s %+.1f %+.1f" % (name, 52.4 - log2(loss(30)), 31.1 - log2(loss(54))))

assert [r[1] for r in rows[:3]] == ["-50.8", "-21.0", "-9.0"] and rows[4][1] == "-9.8"
assert [r[2] for r in rows[:3]] == ["-77.7", "-48.0", "-36.0 (-48.0)"] and rows[4][2] == "-36.8"
assert [r[6] for r in rows[:3]] == ["-89.4", "-63.0", "-63.0"] and rows[4][6] == "-48.4" and round(uni(64, 64)) == -50
print("three columns agree with Table 3 of proofs/adaptive-quantum-kem.md, and uniform keys with proofs/adaptive-seed.md: pass")
a = b = 1 / 128; R = 16   # R runs of j show R keys, and R runs of i get the weak one
late = (1 - (1 - a) ** R) * (1 - (1 - b) ** R)
once = (1 - (1 - a) ** R) * b
print("weak keys: chance %.5f with replays and %.5f under (B1), beside the count n_k a b = %.5f" % (late, once, R * a * b))
print("under (B1) the count holds:", "pass" if once <= R * a * b else "FAIL", "; control, replays:", "fails as wanted" if late > R * a * b else "DID NOT FAIL")
wrong = 2 * lam(2 ** 10) * 255
print("control, a price with no search on key seeds:", "fails as wanted" if log2(swap(2 ** 31, 255, 2 ** 10)) - log2(wrong) > 5 else "DID NOT FAIL")
