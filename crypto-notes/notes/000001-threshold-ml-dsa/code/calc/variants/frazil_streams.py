"""Blocks of Frazil's long streams, and the chance of a large known error on streams from a cipher (proofs/frazil-streams.md).

Run:  python3 frazil_streams.py   (a few seconds)

Section 1 counts the blocks that one seed reads for a name, by sections 3 and 4 of specs/frazil.md, with levers and coverings.
Section 2 evaluates the bound of Lemma 2 on each row of both specifications. All logarithms are to the base 2.
"""
from math import ceil, comb, e, lgamma, log, log2, prod, sqrt

# rounds: n, t_1, t_2, cells G, k_0, digits of the coin (width, compared bits)
ROW = {"3": (17, 48, 59, 128, 4, ((4, 27), (5, 32), (5, 37))),
       "2": (18, 48, 59, 16, 1, ((4, 27), (4, 31), (4, 35), (5, 40))),
       "2s": (17, 47, 59, 32, 1, ((4, 27), (4, 31), (4, 35), (4, 39)))}
# T, N, degree d, n_0, slots, row in two rounds, seeds
PROFILES = [(3, 3, 1, 1, "2s"), (3, 4, 1, 2, "2s"), (5, 5, 2, 1, "2s"), (5, 7, 2, 3, "2s"), (7, 10, 3, 4, "2s"), (9, 9, 4, 1, "2s"),
            (9, 13, 4, 5, "2s"), (13, 13, 6, 1, "2s"), (13, 19, 6, 7, "2"), (17, 17, 8, 1, "2s"), (17, 25, 8, 9, "2")]
PROFILES = [(t, n, d, comb(n, d), k, r, "base") for t, n, d, k, r in PROFILES]
PROFILES += [(t, n, d, comb(n, d), k, r, "all") for t, n, d, k, r in
             [(5, 6, 2, 2, "2s"), (17, 19, 8, 3, "2"), (17, 21, 8, 5, "2"), (17, 23, 8, 7, "2")]]
PROFILES += [(7, 9, 3, 12, 3, "2s", "covering"), (21, 25, 10, 39468, 5, "2", "covering"),
             (5, 9, 3, 10, 3, "2s", "signers"), (17, 25, 10, 24322, 5, "2", "signers")]
SPARES = 2 ** 11          # the cap on spare blocks of one stream
ok = True


def check(text, good):
    global ok
    ok &= bool(good)
    print(("ok    " if good else "FAIL  ") + text)


def number(m):            # bytes of a piece modulo 2^m
    return 2 if m <= 16 else 4


def products(w):
    return 2 ** w - 1 - w


def adders(w, sets, half):
    """Kept carries of the columns, and the carries that reach the top step."""
    carries, kept = (0 if half else 1), 0
    for _ in range(w + 1):
        bits = sets + carries
        listed = bits % 2 == 0
        kept += (bits + listed) // 2
        carries = (bits + listed) // 2 + (not listed)
    return kept, carries


def nonce(row, short, levers, sets):
    """Bits of the streams source and mask that one seed reads for a nonce."""
    shared, half, add = levers & 1, levers >> 1 & 1, levers >> 2 & 1 and not short
    n, source, mask = ROW[row][0], 0, 0
    for lanes, w, ring, t in ((1280, 4, n, 52 if shared else ROW[row][1]), (1536, 5, n - 1, 64 if shared else ROW[row][2])):
        if shared and not short:      # own rows, the picking bit and the counter; five coins for 64 places
            bits = w - 2 + 17 + 1 + (w - 1 + t - 17) * 5 / 64
            gates = products(w - 2) + 16 + 1 + 5 + (products(w - 1) + t - 18 + w) * 5 / 64
        else:
            bits = w + t - 1
            gates = products(w) + t - 1 if short else products(w - 1) + t - 1
        if add:
            kept, top = adders(w, sets, half)
            bits += 1 + (w + 1) + 8 * 2 * (1 + top // 2)
            gates += w + kept
        else:
            bits += 8 * (sum(number(ring - i) for i in range(w)) + number(ring - half * w))
        source, mask = source + lanes * bits, mask + lanes * gates
    return source, mask


def kit(row):
    """Bytes of numbers, and wires of bits in the streams source and mask."""
    _, _, _, cells, k0, digits = ROW[row]
    g = cells.bit_length() - 1
    numbers = sum(number(m) for m in range(1, 23)) + sum(number(22 - i) for i in range(22 - g))
    bits = sum(w + t for w, t in digits) + g + 44
    gates = sum(products(w) + t for w, t in digits) + 2 * products(g) + 44 + cells - 1 - k0 + cells
    return numbers, bits, gates


def batch(p, two, attempts, kits, coins, short, levers=0):
    """Blocks of source, mask, blind and pieces, with no spare."""
    _, holders, d, _, slots, row2, seeds = p
    row, folds = (row2 if two else "3"), holders <= 3 * d
    kits = attempts if two else kits
    source, mask = (attempts * x / 128 for x in nonce(row, short, levers, holders))
    numbers, bits, gates = kit(row)
    for s in range(slots):
        here = (kits + slots - 1 - s) // slots
        fill = 8 + 64 * (levers & 1)       # a region starts at a new block, and a wire of shared coins at a new word
        source += numbers * here / 16 + bits * ceil(here / 64) / 2 + fill
        mask += gates * ceil(here / 64) / 2 + fill
    mask += folds * (8 * 14 + slots) * 72     # eight levels of 14 values, in rings of 2, 64, 3 and 3 blocks
    blind = (slots + 1 if folds else 1) * 72 * holders
    pieces = attempts * (576 + 26 * (d + 1) if two else 384) + kits * (2 + (4 if two else 10) * holders)
    pieces += coins * (4 + 6 * holders) + two * 26 * holders
    return [ceil(x) for x in (source, mask, blind, pieces)]


def sigma(blocks):
    return 1.01 * sum((b + SPARES) ** 2 for b in blocks) / 2 ** 129


print("1. Blocks that one seed reads for a name: source, mask, blind, pieces | log2 of sigma for one name; for 2^64 names")
strings = 128 * 1280 + 512 * (2 + 12 * 25)
over = SPARES * log2(e * (strings + SPARES) / (SPARES * 2 ** 10))
check(f"a stream has {strings:,} strings at most, under 2^19, each refused with under 2^-10; {SPARES:,} refusals have a chance of 2^{over:.0f}",
      strings < 2 ** 19 and 8191 / 2 ** 23 < 2 ** -10 and SPARES * log2(e * (2 ** 19 + SPARES) / (SPARES * 2 ** 10)) < -1000)
top = PROFILES[10]
show = lambda text, b: print(f"{text}: {', '.join(f'{x:,}' for x in b)} | {log2(sigma(b)):.1f}; {log2(sigma(b)) + 64:.1f}")
show("17 of 25, three rounds, 36 attempts, 128 kits, 20 coins", batch(top, 0, 36, 128, 20, 0))
show("17 of 25, two rounds, 36 attempts, 20 coins", batch(top, 1, 36, 0, 20, 0))
show("17 of 25, three rounds, 512 kits and 128 coins alone", batch(top, 0, 0, 512, 128, 0))
show("17 of 25, three rounds, the largest batch", batch(top, 0, 128, 512, 128, 1))
show("17 of 25, two rounds, the largest batch", batch(top, 1, 128, 0, 128, 1))
admitted = lambda p, x: x == 0 or (p[6] == "base" and (x & 1 or not x & 2) and (p[2] == 1 or not x & 4))
every = [batch(p, two, 128, 512, 128, short, x) for p in PROFILES for two in (0, 1) for short in (0, 1) for x in range(8) if admitted(p, x)]
most = [max(b[i] for b in every) for i in range(4)]
worst = max(sigma(b) for b in every)
check(f"all rows and levers: at most {', '.join(f'{x:,}' for x in most)} blocks, so under 2^20 with spares; sigma under 2^{log2(worst):.2f} for a name",
      max(most) + SPARES < 2 ** 20 and log2(worst) < -90.5)
sealed = max(sigma(b + [b[3]]) for b in every)
check(f"with a second stream of pieces (the sealed form): under 2^{log2(sealed):.2f}", log2(sealed) < -90.3)
alone = max(sigma(batch(p, 0, 0, 512, 128, 0)) for p in PROFILES)
check(f"one key, 2^65 attempts and 2^64 names: sigma under 2^{log2(2 ** 58 * worst + 2 ** 64 * alone):.1f}", log2(2 ** 58 * worst + 2 ** 64 * alone) < -30)
# key generation: 5,766 residues and 256 bits; 5,632 squares, Gamma, Y_2 and under 500 products of comparisons; masks of 26 bits
keygen = [5766 // 2 + 2, (5632 + 128 + 1 + 500) // 2 + 8 * 14 * 8 + 8, 2 * 8 * 25, 2816 // 4]
show("key generation, at most", keygen)
show("a move of the key, at most", [0, 0, 2 * 8 * 25, 320 + 64])
whitened = 33 * (128 * (576 + 26 * 25) + 512 * 321 + 128 * 154 + 26 * 25)
check(f"whitened: pieces lie at {whitened:,} numbers or fewer under any body, spares included, under 2^27; regions at 2^23 + 2^28, under 2^31",
      whitened < 2 ** 27 and 2 ** 23 + 8 * 2 ** 25 < 2 ** 31)
check(f"whitened: the coins of 512 kits and 128 attempts fit one slot of 17,408 blocks", 512 // 2 <= 272 and 272 + 128 * 128 <= 17408)
b = log2(4) + 64 + 31
print(f"whitened, 2^64 names: B = 2^{b:.0f}, eps_E = 2^{b + 1 - 384:.0f}, B^2 2^-383 = 2^{2 * b - 383:.0f}")
print(f"whitened, among 25: honest calls for known streams add 2^{log2(top[3]) + 64 + log2(sum(most) + 4 * SPARES) + b + 1 - 384:.1f}")
print(f"plain, ideal cipher, 2^64 names among 25: a call adds 2^{66 - 256}, and the keys of all other streams add 2^{66 + 66 + log2(top[3]) - 256:.0f}")

# adaptive corruption: all seeds count, and spares are counted as in proofs/seed-engine-cipher.md
P = 60392640 * 8380417 + 1
refused = 1 - P * ((2 ** 64 - 1) // P) / 2 ** 64
spares = (2 * 128 * 1280 * 8191 / 2 ** 23 + 480) + 8 * (2 * 512 * (2 + 12 * 25) * refused + 256) + 8 * (1 + 256)
check(f"adaptive: a stream has at most {spares:,.0f} spare blocks by that count, under 5,000", spares < 5000)
wide = lambda blocks: 1.01 * sum((x + 5000) ** 2 for x in blocks) / 2 ** 129
sets = log2(top[3]) + log2(25)
keys, cap, calls = 2 ** (66 + sets), 2 ** (97 + sets), 2.0 ** 128      # n_kappa, B = 2^31 n_kappa, Q_E = Q_h; n_E is read as B
luck = 1 + calls * 2.0 ** -249
plain = luck * (keys * 2.0 ** -450 + (calls + keys) * keys * 2.0 ** -256)
white = luck * (keys * 2.0 ** -450 + (calls + cap) * cap * 2.0 ** -383 + cap * cap * 2.0 ** -383)
check(f"adaptive: n_kappa = 2^{log2(keys):.1f}, under 2^100", keys < 2 ** 100)
usual, largest = (log2(max(wide(batch(top, two, *body)) for two in (0, 1))) + 64 + sets for body in ((36, 128, 20, 0), (128, 512, 128, 1)))
print(f"adaptive, 17 of 25, 2^64 names for each of 25 callers, 2^128 calls: sigma 2^{usual:.1f} ({2 ** usual / log(2):.3f} bit), or 2^{largest:.1f} ({2 ** largest / log(2):.3f} bit) on the largest batches; "
      f"eps_c 2^{log2(plain):.1f} on plain streams and 2^{log2(white):.1f} on whitened ones")
print(f"the guess of the corrupt set on the plain term of Theorem 1: 2^{128 + 66 - 256 + log2(sum(comb(25, j) for j in range(9))):.1f}")

print("\n2. Known errors. T of N, seeds n_0 | three rounds | two rounds. A cell gives the largest delta = 2^-k with eps_4 <= 2^-320, or log2 eps_4 at delta = 2^-124")
W0, W0_SUM, RATIO = 7450, 895, 2.0 ** -104
lchoose = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)


def eps4(n0, two, ldelta):
    """log2 of the bound of Lemma 2 for one name, or None if no error can pass the margin."""
    m0 = prod((31, 37, 41, 43, 47) if n0 < 2 ** 15 else (41, 43, 47, 53, 59))
    w, w1 = sqrt(2.0 ** -44 + two * W0 / m0 ** 2), 2.0 ** -22 + two * W0_SUM / m0
    n, t, terms = n0 - 1, 10.899 * sqrt(n0), []
    r = w1 / w
    if n * r <= t:
        return None
    for j in range(n + 1):
        left = t - j * r
        tail = 0.0 if left <= 0 else (-2 * left ** 2 / (n - j) / log(2) if j < n else None)
        if tail is not None and (n - j) * r >= left:
            terms.append(lchoose(n, j) + j * ldelta + tail)
        if left <= 0:                 # later terms fall by n delta / (j + 1) each
            step = n * 2.0 ** ldelta / (j + 1)
            if step >= 0.5:
                return 0.0
            terms[-1] += j < n
            break
    big = max(terms)
    total = big + log2(sum(2.0 ** (x - big) for x in terms))
    return total + 1 + log2(128 if two else 512) + n * RATIO / log(2)


def cell(n0, two):
    if eps4(n0, two, -1) is None:
        return "no error passes"
    need = [k for k in range(1, 125) if eps4(n0, two, -k) <= -320]
    return f"k = {need[0]}" if need else f"{eps4(n0, two, -124):.1f}"


for t, holders, d, n0, _, _, seeds in sorted(PROFILES, key=lambda p: p[3]):
    print(f"{t} of {holders} ({seeds}), {n0:,} | {cell(n0, 0)} | {cell(n0, 1)}")
check("an attempt with its kit reads 257 blocks and at most 8 spares for each of 258 strings, so sigma is under 2^-104",
      1.01 * (257 + 8 * 258) ** 2 / 2 ** 129 < RATIO)
under = lambda x, bound: x is None or x <= bound      # None: no error passes; 0: the bound is void
check("control: with delta = 0 each cell lies under 2^-330", all(under(eps4(p[3], two, -10 ** 6), -330) for p in PROFILES for two in (0, 1)))
check("control: with delta = 1/2 the bound is void at 17 of 25", all(x >= 0 and not under(x, -320) for x in (eps4(top[3], 0, -1), eps4(top[3], 1, -1))))
tests = 8 + 9 + log2(comb(256, 49)) + 49 + 1 + (22 + 28 + 28 + 19 + 49 - 15)   # profiles, indexes, challenges, signs, values of an error
check(f"a uniform cipher: 2^{tests:.0f} short tests, each past delta = 2^-124 with 2^{-2 * 2 ** (256 - 248) / log(2):.0f}", tests < 375 and tests - 512 / log(2) < -360)
three = max(k for n0 in range(121, 3000, 7) for k in [next(k for k in range(1, 129) if eps4(n0, 0, -k) <= -320)])
check(f"three rounds: no error passes up to 120 seeds, and k = {three} serves from 121 to 3,000", eps4(120, 0, -1) is None and three <= 24)
check("three rounds: k = 24 serves up to 5,200,300 seeds, at 2^19 items too",
      all(eps4(n0, 0, -24) + 10 <= -320 for n0 in list(range(121, 3000, 7)) + [3003, 24310, 293930, 1081575, 5200300]))
check("adaptive, whitened: eps_4 stays under 2^-320 at delta = 4 n_0 2^69 2^-256",
      all(under(eps4(p[3], two, log2(4 * p[3]) + 69 - 256), -320) for p in PROFILES for two in (0, 1)))
raise SystemExit(0 if ok else 1)
