"""Sizes in the proofs on outside servers, on Frazil for outside signers and on the own-key timelock.

Run: python3 outside_servers.py   (a few seconds)
All figures are base-2 logarithms unless a line says otherwise. Counts of blocks and minutes are read from the named outputs in calc/variants.
The rules bound(), miss(), collide() and runs() are those of the named scripts. Prices are the stored ones of margins/.
"""
import contextlib
import io
import os
import re
import sys
from math import ceil, comb, e, log, log2

CALC = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
read = lambda name: open(os.path.join(CALC, name)).read()
add = lambda *xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


def near(text, value, printed, room=0.05):
    check("%s: %.2f, printed %s" % (text, value, printed), abs(value - printed) <= room + 1e-9)


def load(name, end):
    """The definitions of a script, up to the text end."""
    env = {"__file__": os.path.join(CALC, name), "__name__": "loaded"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(read(name).split(end)[0], env)
    return env


def cross(fn, lo=0.0, hi=256.0):
    """The x at which a rising fn reaches 0."""
    for _ in range(60):
        lo, hi = ((lo + hi) / 2, hi) if fn((lo + hi) / 2) < 0 else (lo, (lo + hi) / 2)
    return lo


print("1. outside-servers-steps.md, adaptive corruption: Lemma 4 on channels at 2^128 calls of each oracle")
near("2 Q_h 2^-256 + 2 Q_F 2^-256", add(129 - 256, 129 - 256), -126)
near("2 Q_h 2^-256 over 25 approvers and 25 servers", log2(25 * 25) + 129 - 256, -117.7)

print("\n2. outside-tables.md, streams from AES (blocks from outside_tables_streams.out, part 2)")
rows = {(int(m), int(h)): [[int(x.replace(",", "")) for x in part.split(", ")] for part in (big, usual)] for m, h, big, usual in
        re.findall(r"^(\d+); (\d+): largest ([\d, ]+) \| \S+ 36 attempts ([\d, ]+) \|", read("variants/outside_tables_streams.out"), re.M)}
sigma = lambda blocks: log2(1.01 * sum((b + 2600) ** 2 for b in blocks)) - 129      # with 2,600 spares, Lemma 1 on streams
big, usual = (max(sigma(r[i]) for r in rows.values()) for i in (0, 1))
check("ten rows; the longest streams have %.1f and %.1f Mbit, printed 59 and 28" % tuple(128 * max(r[0][i] for r in rows.values()) / 1e6 for i in (0, 1)),
      len(rows) == 10 and [round(128 * max(r[0][i] for r in rows.values()) / 1e6) for i in (0, 1)] == [59, 28])
for size, each, count, total in ((36, usual, 59.7, -35), (128, big, 57.8, -33)):
    batches = 64 + log2(1.8 / size)
    near("batches of %d for 2^64 signatures at 1.8 attempts" % size, batches, count)
    near("their sigma, at %.2f for a batch" % each, batches + each, total, 0.3)
    check("this count passes the cap of 2^57", batches > 57)

print("\n3. outside-tables.md, the forger after Theorem 4")
check("2,816 places and the coin are under 2^12 draws, and 2^65 attempts within 2^-401 a draw give 2^%d, under 2^-320" % (12 + 65 - 401), 2817 < 2 ** 12 and 12 + 65 - 401 < -320)
check("known seeds over the seeds of one helper, M/(M - h), stay under 2 up to 25; 12: %.2f" % (25 / 13), all(comb(M, h) < 2 * comb(M - 1, h) for M, h in [*rows, (25, 12)]))
costs = read("variants/outside_tables_more_costs.out")
minutes = float(re.search(r"core-minutes: .*, ([\d.]+)'\]", costs)[1])
slow = float(re.search(r"over the work on AES: .*'([\d.]+)'\]", costs)[1])
near("core-seconds of 25 helpers with 12 corrupt for 2^65 attempts, at %.1f minutes a batch of 36 and %.1f times on KMAC" % (minutes, slow),
     65 + log2(25 * 60 * minutes * slow / 36), 79, 0.5)
for name, M, h, most, values, printed in (("outside", 13, 4, 512, 480, 153.6), ("outside", 25, 8, 512, 480, 143), ("outside", 25, 12, 512, 480, 140.8),
                                          ("frazil.md, three rounds", 25, 8, 512, 480, 143), ("frazil.md, two rounds", 25, 8, 128, 992, 144)):
    near("Lean's written solvers, %s, %d; %d: looks at which the values read reach the 2^181 of MLWE-65" % (name, M, h),
         181 - log2(most * (comb(M, h) - 1) * values), printed, 0.06)
near("the same for runs of 512 at 25; 12, from 2^159 steps for 2^100 runs of 2^19", 181 - (159 - 100 - 19 + 9), 132)
near("the same for frazil.md's streams of 2^32 pages of 1,088 bytes, in words of eight", 181 - log2(2 ** 32 * 1088 / 8), 142, 0.2)

print("\n4. outside-tables-adaptive-specified.md, Theorem 1 at 2^30 keys, Q = 2^65, Q_h = 2^128, T_2 = 17")
factor = log2(1.0018) + 17 * 2.0 ** (65 - 88.4) * log2(e)
far = lambda keys: keys + factor + 66 - 160
near("the far end", far(30), -64)
rest = add(*(30 + factor + x for x in (-217, 65 + 128 - 379, 128 - 319)))
check("the other terms of the bracket with no advantage come to 2^%.1f, and those outside to under 2^-120 (outside_tables_adaptive_specified.out)" % rest, max(rest, -120) < far(30))

print("\n5. outside-tables-quantum-specified.md, Table 4 at D = 2^40 against 2^-57: static; priced; adaptive; priced")
QS = load("variants/outside_tables_quantum_specified.py", '\nprint("1. Controls')
bound, up = QS["bound"], QS["up"]
caps = lambda M, h, N, D, k: [next(r for r in range(61) if bound(M, h, N, 128, D, pr, **{k: r})[i] > D + 128 - 225) for i in (0, 1) for pr in (False, True)]
for M, h, N in ((4, 1, 5), (13, 4, 25), (25, 8, 64)):
    for k, name in (("Rp", "runs of pair keys"), ("Rs", "set-ups")):
        a, b = caps(M, h, N, 64, k), caps(M, h, N, 40, k)
        check("%d; %d; %d, %s: %s, from %s at D = 2^64" % (M, h, N, name, "; ".join(map(str, b)), "; ".join(map(str, a))), [y - x for x, y in zip(a, b)] == [-12, 0, 0, 1])
check("the last row has 22 and 25", [caps(25, 8, 64, 40, k)[0] for k in ("Rp", "Rs")] == [22, 25])
many, one = (tuple(map(up, bound(25, 8, 64, 128, 40, **kw)[:2])) for kw in (dict(K=30, drop=("kid",)), {}))
check("limit 3, labels that name kid, D = 2^40, rounded up: %s and %s at 2^30 keys, %s and %s for one key" % (*many, *one), many + one == ("-63.9", "-63.6", "-78.5", "-69.5"))

print("\n6. outside-tables-second-committees.md, names over all fit lists, 25 helpers with 8 corrupt, 2^57 largest batches a name")
n0 = log2(comb(25, 8))
bits = lambda names: 2.0 ** (n0 + names + 57 + sigma(rows[25, 8][0])) / log(2)      # what the factor of Theorem 2 (a) on streams costs
reach = cross(lambda k: bits(k) - 1, 0, 30)
near("names at which the factor reaches 2", reach, 13.5, 0.1)
check("one list passes this count at a cap of 2^9 for each helper (2^%.1f) and not at 2^8" % log2(25 * 2 ** 9), log2(25 * 2 ** 8) < reach < log2(25 * 2 ** 9))
check("far end times factor: 2^%.0f at 2^19 names and 2^%.0f at 2^20" % (far(19) + bits(19), far(20) + bits(20)), far(19) + bits(19) < 0 < far(20) + bits(20))
check("static, 2^22 names: sigma under 2^%.2f, printed 2^-11.9" % add(79 - 91, 22 - 101), add(79 - 91, 22 - 101) < -11.9)
near("static, 2^22 names: 2^128 calls of an ideal cipher", add(2 + 79, log2(29) + 22) + 128 - 256, -47)
near("the far end at 2^22 names", far(22), -72)

print("\n7. outside-tables-streams.md, AES as a pseudorandom permutation, 25 helpers with 8 corrupt")
calls = n0 + log2(sum(rows[25, 8][0]))
near("calls of AES for a largest batch over all seeds", calls, 39.5)
for batches, keys, time, first, second, gap in ((57, 0, 96.5, -100.5, -80.5, -6.5), (64, 7, 103.5, -86.5, -66.5, 0.5)):
    term = add(2 + batches, log2(29) + keys) + batches + calls - 256
    near("2^%d batches, calls of the solver" % batches, batches + calls, time)
    near("  first term of Theorem 1", term, first)
    near("  first term of Theorem 2 (b)", term + n0, second)
    near("  over the far end of 2^%d keys" % keys, term - far(keys), gap)
near("the far end for one key in (b)", far(0) + n0, -74)

print("\n8. own-key-timelock.md, Theorem 4 at N = 100, decryption failure 2^-174.8")
N, dec = 100, -174.8
near("Q from which the second term leads", cross(lambda q: 2 * q - 256 - (log2(N) + q + dec)), 88, 0.5)
second = add(log2(2 * N) + 128 + dec, log2(N + 1) + 128 - 256, 3 * 128 - 514)
check("the second form at Q = 2^128: 2^%.2f, under 2^-39.1" % second, second < -39.1)
check("Q^3 2^-514 reaches 1 at Q = 2^%.1f, under 2^172, which lies below the limit 2^266 of the last step" % (514 / 3), 171 < 514 / 3 < 172 < 266)

print("\n9. own-key-timelock.md, loss: Keccak permutations of one verdict (FIPS 203 at k = 4, eta = 2; labels of 256 bytes at most)")
blocks = lambda size, rate: size // rate + 1
short = sum(comb(336, j) * 3329 ** j * 767 ** (336 - j) for j in range(256)) / 4096 ** 336      # three blocks give under 256 coefficients
matrix = 16 * (3 + short)
keygen, encaps, decaps = 1 + matrix + 8 + blocks(1568, 136), blocks(1568, 136) + 1 + matrix + 9, 1 + blocks(32 + 1568, 136) + matrix + 9
wrap = blocks(64 + 256 + 32 + 64 + 1568 + 32 + 100, 136)      # head, ciphertext, key and room for lengths
slot = keygen + encaps + decaps + 2 * wrap + 3                # and the digest, the seed and a share of the expansion
print("     KeyGen %.1f, Encaps %.1f, Decaps %.1f, a wrap %d, a slot %.1f" % (keygen, encaps, decaps, wrap, slot))
for N, top in ((25, 13), (100, 15)):
    check("N = %d: %d permutations, under 2^%d" % (N, ceil(N * slot), top), N * slot < 2 ** top)

print("\n10. own-key-timelock-runs.md, Theorem 4: Q at which a bound reaches 1, N = 100, n = 2^12, a seed of 192 bits, rounded down")
TL = load("security/own-key-timelock-runs.py", "\ndef show(")
miss, collide, n = TL["miss"], TL["collide"], 2.0 ** 12
down = lambda x: int(10 * x) / 10
for text, fn, printed in (("(b), one view, d = Q", lambda q: miss(100, 2.0 ** q, 2.0 ** q, n, 1, 192), 81.6),
                          ("(b), 65,536 views, d = Q", lambda q: miss(100, 2.0 ** q, 2.0 ** q, n, 65536, 192), 75.0),
                          ("(a), d = Q", lambda q: collide(2.0 ** q, 2.0 ** q, n, 256), 84.3),
                          ("(b), one view, d = 2^30", lambda q: miss(100, 2.0 ** q, 2.0 ** 30, n, 1, 192), 108.0),
                          ("(b), one view, d = 2^54", lambda q: miss(100, 2.0 ** q, 2.0 ** 54, n, 1, 192), 96.0)):
    x = cross(lambda q: log2(fn(q)))
    check("%s: %.2f, printed %.1f" % (text, x, printed), down(x) == printed)
for q, d in ((108, 30), (96, 54)):
    whole, small = (miss(views, 2.0 ** q, 2.0 ** d, n, 1, h) ** 0.5 for views, h in ((100, 192), (0, None)))
    check("at Q = 2^%d, d = 2^%d the term for small range is %.3f of the root" % (q, d, small / whole), small / whole > 0.9)

print("\n11. own-key-timelock-runs.md, Table 1 with a new committee of 25 in each of 2^10 epochs: level (bracket) at depth 2^40; 2^64")


def renewed():
    """runs(25) with N_keys = nu = 25 2^10 and three strings for each key."""
    d = TL["runs"](25)
    d["let"]["St"] = "log2(3*N*2**10 + 3*2**Ks)"
    d["terms"][0]["loss"]["x"] = "log2(N) + 10"
    roots = next(x for x in d["hash"] if x["short"] == "search on roots and releases")
    roots["log2"] = "2 + log2(1 + sqrt(N*2**10)) + D/2 + r - 128"
    return d


entries = lambda d, over: ["%.1f" % TL["pricers"][k].level(d, over)[i] for k in ("q40", "q64") for i in (0, 3)]
for over, old, new in (({"Kt": 26, "Hn": 44}, "94.3 181.5 87.7 134.4", "94.3 176.9 87.7 134.4"),
                       ({"Kt": 26, "Kv": 10, "Hn": 48}, "87.3 171.6 78.7 124.4", "87.3 171.6 78.7 124.4")):
    a, b = entries(TL["runs"](25), over), entries(renewed(), over)
    online = [int(TL["pricers"]["q40"].online(d, over)) for d in (TL["runs"](25), renewed())]
    check("%s (%s); %s (%s), from %s (%s); %s (%s); online 2^%d, from 2^%d" % (*b, *a, *online[::-1]), (a, b) == (old.split(), new.split()) and online[0] == online[1])
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
