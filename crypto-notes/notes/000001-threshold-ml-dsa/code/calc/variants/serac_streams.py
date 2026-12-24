"""Serac on streams from AES: blocks, spares and the terms of proofs/serac-streams.md.

Run:  python3 serac_streams.py   (a few seconds)

The blocks come from code/serac/runs/stream-caps.txt, which the crate's example stream_caps writes from the built programs.
All logarithms are to the base 2, and those in tables are rounded up.
"""
import os
import random
from hashlib import shake_128
from math import ceil, comb, exp, log, log2

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 8380417
P = 330 * 2 ** 17 * Q + 1
RQ = (2 ** 23 - Q) / 2 ** 23                                   # a string of four bytes is refused
RP = 1 - P * ((2 ** 64 - 1) // P) / 2 ** 64                    # a string of eight bytes is refused
LEVELS = 10 * 14 * (2 + 3) + 2                                 # blocks of masks for ten levels in K and in F, with spares
ok = True


def up(x):
    """log2 of x, rounded up to a tenth."""
    return f"{ceil(10 * log2(x) - 1e-9) / 10:.1f}"


def check(text, good):
    global ok
    ok &= bool(good)
    print(("ok    " if good else "FAIL  ") + text)


rows, over, depth = {}, None, None
for line in open(os.path.join(HERE, "..", "..", "serac", "runs", "stream-caps.txt")):
    part = line.strip().split(" | ")
    if line.startswith("smaller bodies"):
        over = int(line.split()[-2])
    elif line.startswith("the check of"):
        depth = int(line.split()[-2])
    elif len(part) == 3 and part[0][0].isdigit():
        rows.setdefault(tuple(map(int, part[0].split())), {})[part[1]] = [tuple(map(int, s.split())) for s in part[2].split("; ")]


def listed(row, name):
    """B' for each stream of a name: main blocks, the allowance for levels, and the cap on spare blocks."""
    out = []
    for i, (blocks, four, eight, _) in enumerate(rows[row][name]):
        if blocks:
            more = LEVELS if name == "128 attempts" and i == 1 and row[3] == 1 else 0
            more4 = 10 * 14 * 11 if more else 0
            out.append(blocks + more + (2 * (four + more4) * RQ + 480 if four + more4 else 0) + (8 * (2 * eight * RP + 256) if eight else 0))
    return out


def sigma(row, name):
    return 1.01 * sum(b * b for b in listed(row, name)) / 2 ** 129


first = lambda row: row[0] == row[2] + 1
seeds = lambda row: 2 if first(row) else 1
BATCH = ("128 attempts", "128 nonces", "1024 kits", "key")
every = [(r, n, s) for r in rows for n in rows[r] for s in rows[r][n]]

print("1. Layout")
check(f"a string is refused with 2^{log2(RQ):.4f} modulo q and 2^{log2(RP):.2f} modulo P; all spares with 2^{33 * log2(RQ):.0f} and 2^{17 * log2(RP):.1f}",
      RQ < 2 ** -10 and RP < 2 ** -16 and 17 * log2(RP) < -265)
check(f"ten rows, and no smaller body that the example tries passes the largest one of its kind (by {over} blocks)", len(rows) == 10 and over == 0)
check(f"the check of the largest batch of attempts has at most {depth} levels, so that of a smaller one has at most 10", depth <= 9)
end = max(s[3] for _, _, s in every) + LEVELS
four, eight = max(s[1] for _, _, s in every), max(s[2] for _, _, s in every)
check(f"all regions end before block {end:,}, under 2^19, so whitening refuses no body", end < 2 ** 19)
check(f"a stream has at most {four:,} strings of four bytes and {eight:,} of eight: {four * RQ:.0f} and {eight * RP:.2f} refusals in the mean, under 660 and 1", four * RQ < 660 and eight * RP < 1)
most = max(b for r in rows for n in rows[r] for b in listed(r, n))
check(f"a reader lists at most {most:,.0f} blocks unless the stream is long, under 2^19", most < 2 ** 19)
NUM = 33 * 2 ** 23                                             # numbers under the test of whitened streams, spares included
NUMR = 33 * max(rows[r]["release"][3][3] for r in rows if not first(r))
check(f"numbers of a whitened stream: 2^{log2(NUM):.2f} in a batch and 2^{log2(NUMR):.2f} in a release, under 2^28.1 and 2^13", NUM < 2 ** 28.1 and NUMR == 33 * 178 < 2 ** 13)
for r in rows:
    if not first(r):
        k = r[2] + 1
        fill = lambda x: -(-x // 16)
        blocks = 2 * fill(32 * k) + k * (4 + 3 + 3) + fill(44 * k) + fill(48 * k)
        ok &= rows[r]["release"][3] == (blocks, 12 * k + 4 * fill(44 * k), 12 * k, blocks)
check("a release reads the blocks that Algorithm 8 lists, on each row of the second kind", ok)

print("\n2. Table 1. T of N, f; hidden seeds | thousands of main blocks in source; mask for 128 attempts | log2 sigma under all hidden seeds: 128 attempts, 36 and 128 nonces, 256 and 1,024 kits, key, release")
for r in rows:
    a = rows[r]["128 attempts"]
    cells = [up(seeds(r) * sigma(r, n)) if n in rows[r] else "-" for n in ("128 attempts", "36 nonces", "128 nonces", "256 kits", "1024 kits", "key", "release")]
    print(f"{r[0]} of {r[1]}, {r[2]}; {seeds(r)} | {a[0][0] / 1000:.0f}; {a[1][0] / 1000:.0f} | " + ", ".join(cells))
worst = lambda n: max(seeds(r) * sigma(r, n) for r in rows if n in rows[r])
one = lambda n: max(sigma(r, n) for r in rows if n in rows[r])
name, release = max(worst(n) for n in BATCH), worst("release")
check(f"a batch or key generation adds under 2^{log2(name):.2f} to sigma, and a release under 2^{log2(release):.2f}", log2(name) < -91.7 and log2(release) < -106.1)
check(f"under one seed: 2^{log2(max(one(n) for n in BATCH)):.2f}", log2(max(one(n) for n in BATCH)) < -91.7)
printed = {"128 attempts": -89, "36 nonces": -93, "256 kits": -97, "key": -99}
check("128 attempts, 36 nonces, 256 kits and a key lie under 2^-89, 2^-93, 2^-97 and 2^-99: " + ", ".join(f"{log2(worst(n)):.1f}" for n in printed),
      all(log2(worst(n)) < v for n, v in printed.items()))
bare = max(1.01 * rows[r]["release"][3][0] ** 2 / 2 ** 129 for r in rows if not first(r))
check(f"a release with no spare block: 2^{log2(bare):.1f}, under 2^-110; control: the cap on spares passes this figure", log2(bare) < -110 < log2(release))

print("\n3. Table 2, at 2^128 calls. Row | counts | log2 of keys; sigma; plain; whitened")
CALLS = 2.0 ** 128
LUCK = 1 + CALLS * 2.0 ** -249


RELEASE = 2 ** 13                                              # the numbers of a release in B


def static(r, nb, nr):
    """n_b names and n_r attempts with a call of Release, under keys of one kind."""
    n0, nr = comb(r[1], r[2]), 0 if first(r) else nr
    keys, streams = 3 * seeds(r) * nb + nr, n0 * (3 * nb + r[0] * nr)
    s = nb * max(seeds(r) * sigma(r, n) for n in BATCH) + (nr * sigma(r, "release") if nr else 0)
    cap, reads = 3 * seeds(r) * nb * NUM + nr * RELEASE, n0 * (3 * nb * NUM + r[0] * nr * RELEASE)
    return keys, s, (CALLS + streams) * keys * 2.0 ** -256 + keys * 2.0 ** -450, (CALLS + reads) * cap * 2.0 ** -383 + cap * cap * 2.0 ** -383 + keys * 2.0 ** -450, cap


def adaptive(r, nb, views):
    """nb names that any honest holder joins, and all views of releases."""
    n0, views = comb(r[1], r[2]), 0 if first(r) else views
    keys, cap = n0 * (3 * nb + views), n0 * (3 * nb * NUM + views * RELEASE)
    s = n0 * (nb * max(sigma(r, n) for n in BATCH) + (views * sigma(r, "release") if views else 0))
    plain = LUCK * ((CALLS + keys) * keys * 2.0 ** -256 + keys * 2.0 ** -450)
    white = LUCK * ((CALLS + cap) * cap * 2.0 ** -383 + cap * cap * 2.0 ** -383 + keys * 2.0 ** -450)
    return keys, s, plain, white, cap


show = lambda text, x: print(f"{text} | {up(x[0])}; {up(x[1])} ({x[1] / log(2):.4f} bit); {up(x[2])}; {up(x[3])}")
PICK = [r for r in rows if r[:3] in ((2, 3, 1), (5, 9, 4), (9, 13, 4), (17, 25, 8))]
for r in PICK:
    t, n = r[0], r[1]
    show(f"{t} of {n} | static, 2^52 batches at each caller", static(r, 2.0 ** 52, 2.0 ** 58))
    show(f"{t} of {n} | static, 2^64 batches, 2^65 releases", static(r, 2.0 ** 64, 2.0 ** 65))
    show(f"{t} of {n} | adaptive, 2^52 batches at each caller", adaptive(r, n * 2.0 ** 52, n * 2.0 ** 58))
    show(f"{t} of {n} | adaptive, 2^64 batches in all, 2^65 releases on T views each", adaptive(r, 2.0 ** 64, t * 2.0 ** 65))
top = PICK[-1]
check("adaptive: at most 2^100 streams", all(adaptive(r, 2.0 ** 64, r[0] * 2.0 ** 65)[0] <= 2 ** 100 for r in rows))
check("static: sigma under 2^-27.5 at 2^64 batches and under 2^-39.5 at 2^52, on all rows",
      all(static(r, 2.0 ** 64, 2.0 ** 65)[1] < 2 ** -27.5 and static(r, 2.0 ** 52, 2.0 ** 58)[1] < 2 ** -39.5 for r in rows))
check(f"static: the squares of the blocks sum to 2^{log2(static(top, 2.0 ** 64, 2.0 ** 65)[1] / 1.01) + 129:.1f} at 2^64 batches, under 2^106", log2(static(top, 2.0 ** 64, 2.0 ** 65)[1] / 1.01) + 129 < 106)
guess = log2(sum(comb(25, j) for j in range(9)))
for text, nb, nr in (("2^52 batches at each caller", 2.0 ** 52, 2.0 ** 58), ("2^64 batches", 2.0 ** 64, 2.0 ** 65)):
    print(f"17 of 25, the guess of the corrupt set ({guess:.1f} bits) on the plain static term, {text}: {up(2 ** guess * static(top, nb, nr)[2])}")
alone = max(comb(r[1], r[2]) * (3 * 2.0 ** 64 + (0 if first(r) else r[0] * 2.0 ** 65)) * static(r, 2.0 ** 64, 2.0 ** 65)[0] * 2.0 ** -256 for r in rows)
check(f"plain, static, with no call of the adversary: at most 2^{up(alone)} at 2^64 batches, under 2^-99", alone < 2 ** -99)
both = 6 * 2.0 ** 64 + 2.0 ** 65
check(f"keys of both kinds, among 3 or 5: at most 2^{up(both)} hidden keys, so a call adds at most 2^-189 on plain streams, and 2^{up(10 * 13 * 2.0 ** 64 * both * 2.0 ** -256)} reads no call",
      both * 2.0 ** -256 <= 2.0 ** -189 and 10 * 13 * 2.0 ** 64 * both * 2.0 ** -256 < 2 ** -99)
wide = static(top, 2.0 ** 64, 2.0 ** 70)
print(f"17 of 25, 2^64 names and no cap on nonces, so n_r = 64 n_b: a call adds 2^{up(wide[0] * 2.0 ** -256)}, and 2^{up(comb(25, 8) * (3 + 17 * 64) * 2.0 ** 64 * wide[0] * 2.0 ** -256)} reads no call")
for text, nb, views in (("2^52 batches at each caller", 25 * 2.0 ** 52, 25 * 2.0 ** 58), ("2^64 batches", 2.0 ** 64, 17 * 2.0 ** 65)):
    keys, _, _, _, cap = adaptive(top, nb, views)
    print(f"17 of 25, adaptive, {text}: on plain streams 2^{up(keys * keys * 2.0 ** -256)} reads no call; on whitened ones a call adds 2^{up(cap * 2.0 ** -383)}, and readers list up to 2^{up(cap)} numbers")
print("static, whitened, 2^64 batches: a call adds at most 2^" + up(max(static(r, 2.0 ** 64, 2.0 ** 65)[4] for r in rows) * 2.0 ** -383))
check("adaptive: the factor costs under 0.01 bit at 17 of 25", adaptive(top, 2.0 ** 64, 17 * 2.0 ** 65)[1] / log(2) < 0.01)
print(f"17 of 25, keys if both seeds and all views counted: {log2(6 * 2.0 ** 64 + 2 * 17 * 2.0 ** 65):.1f}, against {log2(static(top, 2.0 ** 64, 2.0 ** 65)[0]):.1f}")

print("\n4. Quantum queries, Q = 2^128, 17 of 25, 2^64 batches, 2^65 releases: log2 of x_E^2 at D = 2^40; 2^64")
cases = (("static, whitened", static(top, 2.0 ** 64, 2.0 ** 65), -55), ("adaptive, whitened", adaptive(top, 2.0 ** 64, 17 * 2.0 ** 65), -50))
for text, c, _ in cases:
    print(f"{text}: " + "; ".join(up(2.0 ** (2 + d + 128 - 383) * c[4]) for d in (40, 64)))
moved = [2 * log2(1 + 2 ** ((2 + 64 + 128 - 383 + log2(c[4]) - terms) / 2)) + c[1] / log(2) for _, c, terms in cases]
check(f"with the factor, these move oracle terms of 2^-55 and 2^-50 or more by {moved[0]:.4f} and {moved[1]:.4f} bit, under 0.01", max(moved) < 0.01)
for text, nb, nr in (("2^52 batches at each caller", 2.0 ** 52, 2.0 ** 58), ("2^64 batches", 2.0 ** 64, 2.0 ** 65)):
    keys = static(top, nb, nr)[0]
    print(f"static, plain, each key priced as a search at 4DQ 2^-256, {text}: " + "; ".join(up(keys * 2.0 ** (2 + d + 128 - 256)) for d in (40, 64)))

print("\n5. The search for one key, on a cipher with keys of 16 bits and blocks of eight numbers modulo 2^8")
rng = random.Random(1)
block = lambda k: list(shake_128(b"toy" + k.to_bytes(2, "little")).digest(8))      # a fixed block of the stream under the key k


ROOTS = [[x for x in range(256) if (x * x + x) % 256 == t] for t in range(256)]
roots = ROOTS.__getitem__


check(f"36 uniform rows of five bits have rank under 5 with chance at most 31 * 2^-36 = 2^{log2(31) - 36:.2f}, under 2^-31", log2(31) - 36 < -31)
check("X^2 + X takes each even value modulo 2^8 twice", all(len(roots(t)) == (2 if t % 2 == 0 else 0) for t in range(256)))
for names in (4, 32, 256):
    wins = 0
    for _ in range(24):
        table, hidden = {}, []
        for i in range(names):
            key, known = rng.randrange(2 ** 16), [rng.randrange(256) for _ in range(8)]
            hidden.append(key)
            opened = [((h + c) ** 2 + h + c) % 256 for h, c in zip(block(key), known)]
            cands = [b""]
            for t, c in zip(opened, known):
                cands = [x + bytes([(y - c) % 256]) for x in cands for y in roots(t)]
            table.update(dict.fromkeys(cands, i))
        found = [(k, table[bytes(block(k))]) for k in rng.sample(range(2 ** 16), 256) if bytes(block(k)) in table]
        ok &= all(hidden[i] == k or k in hidden for k, i in found)
        wins += bool(found)
    print(f"{names} names, 256 tries: a key was found in {wins} of 24 plays; 1 - exp(-256 names / 2^16) gives {24 * (1 - exp(-names / 256)):.1f}")
check("each match was a true key", ok)
raise SystemExit(0 if ok else 1)
