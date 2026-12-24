#!/usr/bin/env python3
"""Numbers behind the notes on seeds and timelocks that no benchmark gives.

Use: python3 numbers.py      (from code/calc/seeds; under a minute)
Each line is a label and a value. Triples read N = 25, 37, 100 unless a label says otherwise, with
f = (N - 1) // 3 and T = N - f. A value in the text is asserted beside its formula.
"""
import cmath
import hashlib
from collections import Counter
from math import ceil, comb, e, erfc, exp, floor, lgamma, log, log2, pi, sqrt

P, V = 3329, 16384
SIZES = (25, 37, 100)


def show(label, value, expect=None, tol=0.0):
    if expect is not None:
        pairs = zip(value, expect) if isinstance(value, tuple) else [(value, expect)]
        for got, want in pairs:
            assert abs(got - want) <= tol * abs(want), (label, value, expect)
    fmt = lambda x: str(x) if isinstance(x, int) else f"{x:.4g}" if abs(x) < 1000 or abs(x) >= 1e7 else f"{x:.1f}"
    print(f"{label}: " + (", ".join(fmt(x) for x in value) if isinstance(value, tuple) else fmt(value)))


def each(fn, sizes=SIZES):
    return tuple(fn(n, (n - 1) // 3, n - (n - 1) // 3) for n in sizes)


print("# Release point and counts")
show("release point N - 2f", each(lambda n, f, t: n - 2 * f), (9, 13, 34))
show("widely shared points C(N,f)/C(2f,f)", each(lambda n, f, t: comb(n, f) / comb(2 * f, f)), (84, 685, 4.1e7), 0.01)
show("all sets of f parties, bits, N = 25, 100", each(lambda n, f, t: log2(comb(n, f)), (25, 100)), (20.0, 87.9), 3e-3)
show("replicated keys C(N-1,f) at N = 7, 10, 16, 19, 25, 37",
     each(lambda n, f, t: comb(n - 1, f), (7, 10, 16, 19, 25, 37)), (15, 84, 3003, 18564, 735471, 1251677700))
show("votes with one 32-byte link a key, N = 10, 16", each(lambda n, f, t: 32 * comb(n - 1, f), (10, 16)), (2688, 96096))

print("# Own keys: tickets and chained reveals")
# A corrupt proposer drops f honest tickets, so a run ends only if the f + 1 lowest tickets are all honest.
show("mean run of corrupt leaders, lowest ticket", each(lambda n, f, t: comb(n, f + 1) / comb(t, f + 1)),
     (84, 685, 4.1e7), 0.01)
show("share of honest leaders if honest proposers include all tickets, N = 100",
     1 / (1 + comb(100, 34) / comb(67, 34) * 0.33), 7.4e-8, 0.01)


def chained_share(n, f, t):
    """Each corrupt leader includes or withholds its reveal: the longest path in a Binomial(2, f/N) tree."""
    p, u, run = f / n, (1 - f / n) ** 2, 1.0
    while 1 - u > 1e-15:
        run += 1 - u
        u = (1 - p * (1 - u)) ** 2
    return run / (run + 1 / p)


show("share of corrupt leaders, fair", each(lambda n, f, t: f / n, (25, 100)), (0.32, 0.33))
show("share of corrupt leaders, chained reveals", each(chained_share, (25, 100)), (0.431, 0.449), 0.002)

print("# Lower bounds, in bytes at 32 bytes a value")
show("set-up, f values a view", each(lambda n, f, t: 32 * f), (256, 384, 1056))
show("late vote, f + 1 values", each(lambda n, f, t: 32 * (f + 1)), (288, 416, 1088))
show("certificate of one-value votes, 2f + 1 values", each(lambda n, f, t: 32 * (2 * f + 1)), (544, 800, 2144))


def parties_reached(n, f, t):
    return next(k for k in range(1, f + 2) if comb(f, k) * 2 ** 64 < comb(n, k))


show("parties that encapsulations must reach (2^-64), N = 10, 25, 37, 100, 1000",
     each(parties_reached, (10, 25, 37, 100, 1000)), (4, 9, 13, 28, 39))
show("bytes for each, ML-KEM-768: ciphertext less message", 1088 - 32, 1056)
show("bytes for all, N = 25, 37", each(lambda *a: 1056 * parties_reached(*a), (25, 37)), (9504, 13728))

print("# Varve")
show("bits of 21 values", 21 * log2(P), 245.7, 1e-3)
show("calls a side against a hashed coin, bits", 21 * log2(P) / 2, 122.9, 1e-3)
# A vector of 21 values takes 31.5 bytes.
show("table row: N + f vectors", each(lambda n, f, t: ceil(31.5 * (n + f))), (1040, 1544, 4190))
show("table row, f late: T + 2f(2f + 1) vectors", each(lambda n, f, t: ceil(31.5 * (t + 2 * f * (2 * f + 1)))),
     (9104, 19688, 141404))
show("table, MB", each(lambda n, f, t: 31.5 * (n + f) * V / 1e6), (17.0, 25.3, 68.6), 0.01)
show("growth of the table at N = 25", 9104 / 1040, 8.75, 0.01)
show("field of a late party, with its set of helpers", each(lambda n, f, t: 16 + 32 * (f + 1)), (304, 432, 1104))
show("fields of a certificate", each(lambda n, f, t: 32 * t), (544, 800, 2144))
show("fields of a certificate, f late", each(lambda n, f, t: 32 * (t - f) + f * (16 + 32 * (f + 1))), (2720, 5600, 37520))


def session_sent(n, f, dealt, opened):
    """Bytes that a party sends for a row: parts to all but f others, and N + 1 slices of the opened list."""
    return 1.5 * ((n - 1 - f) * dealt + (n + 1) * opened / (f + 1))


# The first line is a control: the benchmark measures 1,508, 4,016 and 6,037 bytes, with the session's fixed costs.
show("session, bytes sent for a row, N = 10, 25, 37", each(lambda n, f, t: session_sent(n, f, 42, 21 * (n + f)), (10, 25, 37)),
     (1508, 4016, 6037), 0.01)
show("more for a keyed row, kB, N = 10, 25, 37, 100",
     each(lambda n, f, t: session_sent(n, f, 205, 205 * f) / 1e3, (10, 25, 37, 100)), (4.4, 12, 18, 50), 0.015)
rows = 36 * log2(P)
show("dealing check at N = 128, degree f: sets of f + 2, bits", log2(comb(128, 44)) - rows, -306.2, 2e-4)
show("dealing check at N = 128, degree 2f: sets of 2f + 1, bits", log2(comb(128, 85)) - rows, -307.1, 2e-4)
show("with two candidate points, degree f, bits", log2(comb(128, 44)) - rows + 44 - 174.8, -436.9, 2e-4)
show("with two candidate points, degree 2f, bits", log2(comb(128, 85)) - rows + 85 - 174.8, -396.9, 2e-4)
show("cap on ciphertexts in a session, each of f + 1 batches counted twice, N = 128, bits",
     log2(128 * 127 * (1 + 2 * 43) + 42 * 128), 20.44, 1e-3)


def row_of(u, fresh):
    if u <= fresh:
        return u
    y = u - fresh + 15
    a = y.bit_length() - 5
    return fresh + 1 + 16 * a + (y >> a) - 16


near = [row_of(u, V) for u in range(1, V + 2 ** 18)]
assert all(b - a in (0, 1) for a, b in zip(near, near[1:]))
show("spare rows that views below 2^64 read", row_of(2 ** 64 - 1, V) - V, 960)
sizes = list(Counter(near[V:]).values())[:-1]  # views of each spare row, the last one cut off
assert sizes == [2 ** (i // 16) for i in range(len(sizes))]
show("views of the spare rows 1, 16, 17, 32, 33 and 200", tuple(sizes[i - 1] for i in (1, 16, 17, 32, 33, 200)),
     (1, 1, 2, 2, 4, 4096))


def hashed_coin_toy(runs=20, q=16777213, side=3 * 4096):
    """The MAC r + coin * x over a field of 24 bits. A dealer grinds coins and false keys, or meets one coin."""
    h = lambda *a: int.from_bytes(hashlib.sha256(repr(a).encode()).digest(), "big") % q
    ground = shared = 0
    for run in range(runs):
        x, r = h(run, "x"), h(run, "r")
        need = {(r - h(run, "r", j)) * pow(h(run, "x", j) - x, -1, q) % q for j in range(side) if h(run, "x", j) != x}
        ground += any(h(run, "coin", i) in need for i in range(side))
        shared += h(run, "coin", 0) in need
    return ground, shared


show("toy, wins in 20 runs: hashed coin, shared coin", hashed_coin_toy(), (20, 0))

print("# Other seeds prepared ahead (bytes)")
show("low threshold: vote of 9 values modulo 8380417", ceil(9 * 23 / 8), 26)
show("low threshold: certificate", each(lambda n, f, t: 26 * t), (442, 650, 1742))
show("commit and check: certificate for outsiders, T pairs and f hashes", each(lambda n, f, t: 64 * t + 32 * f), (1344, 1984, 5344))
show("the same with 40-byte values, N = 100", 80 * 67 + 32 * 33, 6416)


def opened_dealings(n, f, t, block=60000):
    """f + 1 logs of N hashes and f masked pairs a view, signed receipts and headers, two lists a dealer."""
    fixed, view = 3376, 48 * n + 64 * f
    logs = ceil(V / ((block - 1 - fixed) // view))
    receipt, header = 3324 + 48 * logs, 3324 + ceil(n / 8) + 48 * n
    total = (f + 1) * (logs * fixed + view * V) + 2 * n * n * receipt + 2 * n * header
    return ceil((total + (f + 1) * logs + 2 * n * n + 2 * n) / V)


show("opened dealings: log a view", each(opened_dealings), (18418, 41623, 373519))
show("dealers in turn, N = 25: view known early, m = 1, 2, 4, 8",
     tuple(comb(8, m) / comb(25, m) for m in (1, 2, 4, 8)), (0.32, 0.0933, 0.00553, 9.2e-7), 0.01)
show("public dealing: vote", each(lambda n, f, t: 32 * (f + 1)), (288, 416, 1088))
show("public dealing: certificate", each(lambda n, f, t: 32 * (f + 1) * t), (4896, 10400, 72896))


def late_binding(n, f, t):
    """Values modulo 8380417 (23 bits), 11 a share, checks in an extension of degree r, 48-byte hashes."""
    b, r, x = 23 / 8, 12 if n <= 38 else 16, n - f - 2
    return x * (11 * t * ceil(V / (t - f)) + r) * b / V + (n - 1) * (11 * b + 48 + r * b) + x * r * b


def late_binding_disk(n, f, t):
    b, r = 23 / 8, 12 if n <= 38 else 16
    return ((n - f - 2) * (11 * t * ceil(V / (t - f)) + r) * b + n * V * (48 + r * b) + 32 * V) / 1e6


show("late binding: sent a view, leading terms", each(late_binding), (4150, 6300, 19500), 0.01)
show("late binding: disk, MB, leading terms", each(late_binding_disk), (49, 73.4, 221), 0.01)
show("late binding and tables of proved hashes: digests that a certificate names, 48 bytes a voter", each(lambda n, f, t: 48 * t),
     (816, 1200, 3216))
# A point of 32 bytes and one bit of flag for each of f + 1 dealings. The fixed size adds f more points and a set of holders in f dealings.
show("rerun dealings: vote, no convicted dealer", each(lambda n, f, t: 32 * (f + 1) + ceil((f + 1) / 8)), (290, 418, 1093))
show("rerun dealings: vote, fixed size", each(lambda n, f, t: 32 * (f + 1) + f * (32 * f + ceil(n / 8)) + ceil((f + 1) / 8)),
     (2370, 5086, 36370))
show("rerun dealings: certificate", each(lambda n, f, t: 32 * (f + 1) + ceil((f + 1) / 4)), (291, 420, 1097))
show("rerun dealings: table a view", each(lambda n, f, t: (f + 1) * (n * (2 * 48 + 32) + 32)), (29088, 61984, 436288))
show("rerun dealings: relayed a view, kB", each(lambda n, f, t: (f + 1) * (128 * n + 32) * (n - 1) / n / 1e3), (27.9, 60.3, 432), 0.01)
show("rerun dealings: disk, MB", each(lambda n, f, t: (f + 1) * (128 * n + 32) * V / 1e6), (477, 1016, 7148), 0.01)
show("columns in the vote: vote", each(lambda n, f, t: 32 * (f + 1) ** 2), (2592, 5408, 36992))
show("columns in the vote: certificate", each(lambda n, f, t: 32 * (f + 1) ** 2 * t), (44064, 135200, 2478464))
show("presigned seed: share of z, 5 x 256 values of 23 bits", 5 * 256 * 23 // 8, 3680)

print("# Varve keys")
tail = lambda n, p, k: sum(exp(lgamma(n + 1) - lgamma(i + 1) - lgamma(n - i + 1) + i * log(p) + (n - i) * log(1 - p))
                           for i in range(k, k + 200))
show("no key: over 32 zeros among 8224, bits", log2(tail(8224, 1 / P, 33)), -83.19, 1e-4)
over = P ** 44 % 2 ** 256
show("distance of rho from uniform, bits", log2(over) + log2(2 ** 256 - over) - 256 - 44 * log2(P), -261.43, 1e-4)
show("factors in which a short element can vanish: norm at most 64^256", floor(256 * log2(64) / (2 * log2(P))), 65)
show("second short pair, bits", 2048 * log2(5) - 4 * 2 * (128 - 65) * log2(P), -1141.93, 1e-4)
show("values of pack, its bytes, long pad, coin", (ceil(1024 / 5), ceil(205 * 12 / 8), 21 + 205, 21 + 226 - 1), (205, 308, 226, 246))
show("sealed message", 1568 + 32 + 32, 1632)


def asynchronous_squares(n, f, t, fallback):
    """Bytes sent for one key by kings with one check, and with the proved fallback; no complaints counted."""
    x, h, yld = n - f - 2, f + 1, n - 2 * f
    values = 205 * (x + 1 + 2 * f * (n - 1) / h) + x * 8268 / yld + 8224 * (n - 1 + 2 * f) / n + 2546 * (n - 1) / h
    return 1.5 * (values + fallback * (x * 8224 * f * f / (h * yld) + 16448 * (n - 1) / h))


show("asynchronous engine, kB a key", each(lambda *a: asynchronous_squares(*a, 0) / 1e3), (68.6, 80.3, 135), 0.01)
show("the same with its fallback, kB", each(lambda *a: asynchronous_squares(*a, 1) / 1e3), (281, 390, 962), 0.01)

print("# ML-KEM with other keys: failure of decapsulation, bits")


def add(a, b, op=lambda x, y: x + y):
    out = {}
    for x, px in a.items():
        for y, py in b.items():
            out[op(x, y)] = out.get(op(x, y), 0) + px * py
    return out


def cbd(eta):
    return {i - eta: comb(2 * eta, i) / 4 ** eta for i in range(2 * eta + 1)}


def rounding(d):
    law = {}
    for x in range(P):
        y = (x * 2 ** d + P // 2) // P % 2 ** d
        err = (x - (y * P + 2 ** (d - 1)) // 2 ** d + P // 2) % P - P // 2
        law[err] = law.get(err, 0) + 1 / P
    return law


def upper_tail(parts, a, size=8192):
    """Pr[sum >= a] for independent terms [(law, count)], by exponential tilting and a discrete Fourier sum."""
    def tilt(law, s):
        z = sum(p * exp(s * x) for x, p in law.items())
        return z, {x: p * exp(s * x) / z for x, p in law.items()}
    lo, hi = 0.0, 1.0
    for _ in range(60):
        s = (lo + hi) / 2
        mean = sum(c * sum(x * p for x, p in tilt(law, s)[1].items()) for law, c in parts)
        lo, hi = (s, hi) if mean < a else (lo, s)
    tilted = [(tilt(law, s), c) for law, c in parts]
    root = [cmath.exp(2j * pi * i / size) for i in range(size)]
    total = 0
    for k in range(size):
        phi = 1
        for (_, law), c in tilted:
            phi *= sum(p * root[k * x % size] for x, p in law.items()) ** c
            if abs(phi) < 1e-30:
                break
        else:
            ratio = exp(-s) * root[-k % size]
            total += phi * root[-k * a % size] * (1 - ratio ** (size // 2)) / (1 - ratio)
    return exp(sum(c * log(z) for (z, _), c in tilted) - s * a) * total.real / size


def failure(rank, key_eta, du, dv, bound=832):
    """The method of the Kyber specification: independent terms and a union over 256 message bits."""
    mul = lambda x, y: x * y
    parts = [(add(cbd(key_eta), cbd(2), mul), 256 * rank),
             (add(cbd(key_eta), add(cbd(2), rounding(du)), mul), 256 * rank), (add(cbd(2), rounding(dv)), 1)]
    flip = [({-x: p for x, p in law.items()}, c) for law, c in parts]
    return min(0.0, log2(256 * (upper_tail(parts, bound) + upper_tail(flip, bound))))


show("control: ML-KEM-768, ML-KEM-1024 (FIPS 203, Table 1)", (failure(3, 2, 10, 4), failure(4, 2, 11, 5)), (-164.8, -174.8), 1e-3)
show("sum of 2, 3, 4, 9, 11, 34 ML-KEM-768 keys", tuple(failure(3, 2 * k, 10, 4) for k in (2, 3, 4, 9, 11, 34)),
     (-83.5, -55.5, -41.3, -16.5, -12.7, -0.25), 0.01)
show("eight bits a coefficient, ML-KEM-1024", failure(4, 4, 11, 5), -87.7, 1e-3)

print("# A hashed ML-KEM key")
show("a pair in [-2, 2] exists, ML-KEM-768 and -1024, bits",
     (1536 * log2(5) - 768 * log2(P), 2048 * log2(5) - 1024 * log2(P)), (-5420, -7226), 1e-3)
show("a pair of width 3 exists, ML-KEM-768, bits", 1536 * log2(3 * sqrt(2 * pi * e)) - 768 * log2(P), -3407, 1e-3)
width = sqrt(P / (2 * pi * e))
dev = sqrt(768 * width ** 2 * (2 + (P / 2 ** 10) ** 2 / 12) + 1 + (P / 16) ** 2 / 12)
inside = lambda lo, hi: (erfc(lo / dev / sqrt(2)) - erfc(hi / dev / sqrt(2))) / 2
show("shortest pair: width, noise, bit error", (width, dev, 2 * sum(inside((k + 0.25) * P, (k + 0.75) * P) for k in range(3))),
     (13.96, 659.4, 0.207), 2e-3)

print("# Other timelocks (bytes unless said)")
show("point keys: ciphertext", each(lambda n, f, t: 80 + ceil(n / 8) + 1600 * (2 * f + 1) + 32 * f), (27540, 40469, 108349))
show("point keys: sent a view, kB",
     each(lambda n, f, t: (n - 1) * (f * 31.6 + t * 34.5 * (f - 1) / (f + 1) + 1568) / 1e3), (55, 96, 474), 0.01)
show("point keys: a sender reads, kB", each(lambda n, f, t: (2 * f + 1) * (1568 + 9 * 48) / 1e3), (34, 50, 134))
show("shared coins, ML-KEM-768: ciphertext at N = 25, 100", each(lambda n, f, t: 960 + 128 * n + 32, (25, 100)), (4192, 13792))
show("shared coins: gap between candidates, largest error", (min(abs((333 * a + 1665 * b + P // 2) % P - P // 2) for a in range(-4, 5) for b in (-1, 0, 1) if a or b),
      max(map(abs, rounding(4))) + 2), (332, 106))
show("summed key: rank 6 at 15 and 3 bits, rank 4 at 12 and 3 bits", (32 * (6 * 15 + 3) + 72, 32 * (4 * 12 + 3) + 72), (3048, 1704))
show("ML-KEM-1024 with a 16-byte tag and a 32-byte message", 1568 + 48, 1616)
ands = (23 * 1600 + 512, 23 * 1600 + 1024)
show("key generation in MPC, AND gates: G, each PRF, all", (*ands, ands[0] + 6 * ands[1]), (37312, 37824, 264256))


def keygen_in_mpc(n, f, t):
    """Packed Shamir, 11 elements a packed product with abort; bits move to F_3329 by the parity of a sum, with one bit test."""
    k = (n - 2 * f + 1) // 2
    products = ceil(sqrt(2 * t)) + ceil(log2(t)) + 1
    return ((ands[0] + 6 * ands[1]) * ceil(log2(n + k + 1)) + 6144 * products * 12) * 11 / 8 / k / 1e3


show("key generation in MPC, kB sent at N = 10, 25, 50, 100", each(keygen_in_mpc, (10, 25, 50, 100)), (1132, 607, 423, 269), 0.01)
show("one SHA3-512 call with 256 bits opened: AND gates", 23 * 1600 + 256, 37056)
show("the same in MPC, kB sent at N = 10, 50, 100",
     each(lambda n, f, t: 37056 * ceil(log2(n + (n - 2 * f + 1) // 2 + 1)) * 11 / 8 / ((n - 2 * f + 1) // 2) / 1e3, (10, 50, 100)),
     (102, 34, 21), 0.01)
show("the same unpacked, f silent, kB", each(lambda n, f, t: 37056 * 5.5 * 1.1 * ceil(log2(n + 2)) / 8 / 1e3, (10, 50, 100)),
     (112, 168, 196), 0.01)
show("ML-KEM-768 with a 32-byte tag and message", 1088 + 64, 1152)
show("boxed shares: one pad from each party, N = 10, 50, 100, 200", tuple(32 * n for n in (10, 50, 100, 200)), (320, 1600, 3200, 6400))
ibe = lambda blocks, v: 32 * (sum(cols * bits for cols, bits in blocks) + v) + 32
show("IBE at degree f: ciphertext, rank 8 and rank 6", (ibe([(8, 32), (8, 16), (8, 16)], 5), ibe([(6, 29), (6, 14), (6, 14)], 4)), (16576, 11104))
show("IBE at degree f: master key, rank 8", 8 * 8 * 256 * 63 // 16, 64512)
# This form fixes no widths, so only a part of one attempt is counted: the signs of a mask of 2 x 8 polynomials, at Moulin's 22 signs a
# coefficient (specs/moulin-majority.md, section 7.1) and its prime of 44 bits, each at the price of a square of the asynchronous engine.
show("IBE at degree f: the signs of one mask at N = 25, MB", 22 * 2 * 8 * 256 * asynchronous_squares(25, 8, 17, 0) / 8224 * 44 / 12 / 1e6, 2.76, 0.01)
show("IBE at the quorum, flooded: ciphertext, rank 15", ibe([(15, 59), (15, 18), (15, 18)], 7), 45856)
show("IBE at the quorum, flooded: master key", 15 * 15 * 256 * 60 // 8, 432000)
show("IBE at the quorum, under FHE: ciphertext, rank 9", ibe([(9, 32), (27, 11)], 5), 18912)
show("IBE under FHE: chance that an attempt passes", (1 - 1717 / 2 ** 23) ** 4608, 0.389, 2e-3)

print("# Far keys at epsilon = 1/4, beyond 864,000 covered views")


def far(d, u=864000, eps=0.25):
    least = (log2((eps * (d + 1) + 1) / (eps * (u + 1) + 1)) - 0.0861) / eps
    lead = lambda j: min(d + floor(eps * d) + 1, 2 ** j + 4 * (2 ** (j + 1) - 1))
    return least, sum(max(0, lead(j) - u) / 2 ** (j + 1) for j in range(200))


show("horizon 2^64: lower bound, binary schedule", far(2 ** 64), (176.7, 200.9), 1e-3)
show("horizon 2^27: lower bound, binary schedule", far(2 ** 27), (28.7, 34.4), 3e-3)
