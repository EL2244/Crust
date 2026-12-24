"""Hidden streams of robust Frazil on AES, their blocks, and three plays (proofs/frazil-robust-streams.md).

Run:  python3 frazil_robust_streams.py   (one to two minutes)

Section 1 counts the blocks that one seed reads, by sections 4 of specs/frazil.md, 2 to 4 of specs/exact-robust.md and 2 to 7 of
specs/frazil-robust.md. Section 2 sums keys and repeats at the caps of the callers, and section 3 bounds known errors.
Section 4 tests by linear algebra what the pads of a place show in each state of messages and disputes (Lemma 3).
Section 5 prices three searches. It plays their last step, and the search on veils with keys of 16 bits, on rings of full size.
All logarithms are to the base 2.
"""
import hashlib
import random
from itertools import combinations
from math import ceil, comb, lgamma, log, log2, sqrt

Q = 8380417
P = 60392640 * Q + 1
SPARES = 2 ** 11          # the cap on spare blocks of a stream with strings
ok = True


def check(text, good):
    global ok
    ok &= bool(good)
    print(("ok    " if good else "FAIL  ") + text)


def number(m):            # bytes of a piece modulo 2^m
    return 2 if m <= 16 else 4


def products(w):
    return 2 ** w - 1 - w


def planes(f):            # m, the degree of the field of points for N + f holders and slots
    return 4 if 4 * f + 1 <= 15 else 8


def nonce(short):
    """Bits of the streams source and mask for a nonce on row 3."""
    source = mask = 0
    for lanes, w, ring, t in ((1280, 4, 17, 48), (1536, 5, 16, 59)):
        source += lanes * (w + t - 1 + 8 * (sum(number(ring - i) for i in range(w)) + number(ring)))
        mask += lanes * ((products(w) if short else products(w - 1)) + t - 1)
    return source, mask


def kit():
    """Bytes of numbers, and wires of bits in the streams source and mask."""
    digits, cells, g, k0 = ((4, 27), (5, 32), (5, 37)), 128, 7, 4
    numbers = sum(number(m) for m in range(1, 23)) + sum(number(22 - i) for i in range(22 - g))
    bits = sum(w + t for w, t in digits) + g + 44
    gates = sum(products(w) + t for w, t in digits) + 2 * products(g) + 44 + cells - 1 - k0 + cells
    return numbers, bits, gates


def name(f, m, attempts, kits, coins, short):
    """Blocks under one seed: the seven streams of a name, and the eight streams of words that one holder may read alone."""
    n, t, slots, folds = 3 * f + 1, 2 * f + 1, m - 2 * f, m <= 3 * f
    source, mask = (attempts * x / 128 for x in nonce(short))
    numbers, bits, gates = kit()
    for s in range(slots):
        here = (kits + slots - 1 - s) // slots
        source += numbers * here / 16 + bits * ceil(here / 64) / 2 + 8
        mask += gates * ceil(here / 64) / 2 + 8
    mask += folds * (8 * 14 + slots) * 66          # up to eight levels of 14 values, in rings of 2 and 64 blocks
    blind = (slots + 1 if folds else 1) * 66
    pieces = attempts * (384 + t * (t + 1)) + kits * (1 + 10 * n) + coins * (4 + 6 * n)
    run = attempts > 0
    runmask, runblind = run * folds * (4 * 14 + slots) * 64, run * (slots + 1 if folds else 1) * 64
    rows, whole = 2 * f, planes(f) * ceil(256 / planes(f) / 64) / 2      # rows of a word; blocks of a row for an element of K
    first = run * rows * 4 * planes(f) * ceil(256 * ceil(attempts / slots) / planes(f)) / 16
    alone = [rows * whole, rows * (whole + 64)] + [run * folds * rows * 14 * 64] * 4 + [run * folds * rows * slots * 64, run * rows * 64]
    return [ceil(x) for x in (source, mask, blind, pieces, runmask, runblind, first)], [ceil(x) for x in alone]


def square(blocks):
    return 1.01 * sum(b * b for b in blocks) / 2 ** 129


def spared(common, spares=SPARES):                 # only the pieces hold strings
    return [b + spares * (i == 3) for i, b in enumerate(common)]


print("1. Blocks that one seed reads: source, mask, blind, pieces, runmask, runblind, words of round 1 | words of Join, last tally, levels, Open, commit")
show = lambda text, x: print(f"{text}: {', '.join(f'{b:,}' for b in x[0])} | {', '.join(f'{b:,}' for b in x[1])}")
show("25 prepare, 36 attempts, 128 kits, 20 coins", name(8, 25, 36, 128, 20, 0))
show("17 prepare, the same", name(8, 17, 36, 128, 20, 0))
every = [(f, m, name(f, m, 128, 512, 128, s)) for f in range(1, 9) for m in range(2 * f + 1, 3 * f + 2) for s in (0, 1)]
most = [max(x[2][0][i] for x in every) for i in range(7)], [max(x[2][1][i] for x in every) for i in range(8)]
show("the most over all rows, preparers and bodies", most)
check("each of these streams has under 2^19 blocks, spares included", max(spared(most[0])) < 2 ** 19)
strings = 128 * 1280 + 512 * (2 + 12 * 25)
refused_p = 1 - P * ((2 ** 64 - 1) // P) / 2 ** 64
check(f"pieces hold {strings:,} strings at most, under 2^19; refusals have the chances 2^{log2(8191 / 2 ** 23):.2f} and 2^{log2(refused_p):.2f}, under 2^-10",
      strings < 2 ** 19 and 8191 / 2 ** 23 < 2 ** -10 and refused_p < 2 ** -10)
VEIL = 2 + 3 + 64 + 64 + 3 + 8 * 17                # one element in each ring, and all spares of 17 strings
MASKS = (7 * 14 + 1 + 9) * 64                      # seven levels, x_0 and an input for each slot, in the widest ring
SKETCH = 5 * comb(25, 2)
KEY = [5766 // 2 + 2, (5632 + 128 + 1 + 500) // 2 + 8 * 14 * 8 + 8, 2 * 8 * 25, 2816 // 4]
check(f"a veil reads {VEIL} blocks at most, the masks of an account {MASKS:,} (8^7 > 2^18 products; case 1 needs under 200), masks of sketches {SKETCH:,}",
      8 ** 7 > 2 ** 18 and (2 * 14 + 1) * 5 < 200 and 8 ** 2 > 18)
s_name = max(square(spared(x[2][0])) for x in every)
s_join = max(square(x[2][1]) for x in every)
s_key = square([b + SPARES for b in KEY])
# by rule (K1) an answer tests strings of 128 attempts in one stream, or of 16 attempts and 16 kits in 32 streams and of one name of sketches
tested = 128 * 320 + 512 * (1 + 6 * 25) + SPARES
s_early = 1.01 * max(tested * (128 * 320 + SPARES), tested * (16 * 320 + 16 * 151 + 32 * SPARES) + (SKETCH + SPARES) ** 2) / 2 ** 129
s_part = s_early + max(square([VEIL] * 8), square([MASKS + SPARES, SKETCH + SPARES]))
check(f"sigma: 2^{log2(s_name):.2f} for a name, 2^{log2(s_join):.2f} for a join, 2^{log2(s_key):.2f} for a key generation, 2^{log2(s_part):.2f} for a part",
      log2(s_name) < -90.5 and log2(s_join) < -99 and log2(s_key) < -102 and log2(s_part) < -95.5)
s_name, s_join, s_key, s_part = 2 ** -90.5, 2.0 ** -99, 2.0 ** -102, 2 ** -95.5      # the constants of the theorem

print("\n2. One key. Static: log2 of hidden keys; the same if answers show no list; sigma; a call of an ideal cipher; keys of other streams")
NAMES = 50                # names of a case beside masks and veils: 33 of pieces, 16 of masks of verdict bits, one of sketches


def static(f, joins, parts, runs=2.0 ** 10):
    """Caps for each holder. Gives n_K, n_K with no lists in answers, sigma, and the keys of all streams."""
    n, out = 3 * f + 1, 2 * f + 1
    n_j, n_s = out * joins, out * parts
    n_b = n_j / (f + 1)
    base = 4 * runs + 7 * n_b + 8 * n_j
    sigma = runs * s_key + n_b * s_name + n_j * s_join + n_s * s_part
    return base + (f + 33) * n_s, base + max(f, 2) * n_s, sigma, comb(n, f) * (4 * runs + n * (15 * joins + (NAMES + 2 * (n - 1)) * parts))


for cap in (64, 40):
    for f in (1, 4, 8):
        k, quiet, sigma, keys = static(f, 2.0 ** cap, 2.0 ** cap)
        print(f"caps 2^{cap}, {2 * f + 1} of {3 * f + 1}: {log2(k):.1f}; {log2(quiet):.1f}; {log2(sigma):.1f}; {log2(k) - 256:.1f}; {log2(k * keys) - 256:.1f}")
k, quiet, sigma, keys = static(8, 2.0 ** 64, 2.0 ** 64)
check(f"17 of 25 at 2^64: n_K = {k / 2 ** 64:.0f} 2^64, or {quiet / 2 ** 64:.0f} 2^64, of which batches and runs {(quiet - 8 * 17 * 2.0 ** 64) / 2 ** 64:.0f} 2^64; sigma under 2^-25 on each row",
      all(log2(static(f, 2.0 ** 64, 2.0 ** 64)[2]) < -25 for f in range(1, 9)))
print(f"17 of 25 at 2^64 and 2^128 calls: the search costs 2^{log2(k) - 128:.1f}, or 2^{log2(quiet) - 128:.1f}")
print(f"with no list in answers n_K is lower by {log2(k / quiet):.2f} bits; the far end in beta costs 2^{log2(2 * 2.0 ** 65) - 160:.0f}")
check(f"without (K1) a case of 2^18 bytes holds 255 sources and 128 positions, and 256 for 33 gives n_K = 2^{log2(k + (256 - 33) * 17 * 2.0 ** 64):.1f}; "
      f"with no test on the order of provers, or without (K2), 3f + 33 for f + 33 gives {log2(1 + 16 * 17 * 2.0 ** 64 / k):.2f} bit more", 138 + 255 * 171 + 2 + 128 * 53 < 2 ** 18)
loose, many = 256 * 320 + 2 ** 16 * (1 + 6 * 25), 256 * 1280 + 2 ** 16 * (2 + 12 * 25)      # an attempt has one byte in a case, and a kit two
check(f"with no test on items one name has 2^{log2(loose):.1f} tested blocks and 2^{log2(many):.1f} strings, over 2^20 and 2^19, and sigma rises to "
      f"2^{log2(sigma + 17 * 2.0 ** 64 * 1.01 * (loose + SPARES) * (16 * 320 + 16 * 151 + 32 * SPARES) / 2 ** 129):.1f}", loose > 2 ** 20 and many > 2 ** 19)
print(f"a holder that takes a part each millisecond reaches 2^{log2(1000 * 86400 * 36525):.1f} in a century")
print(f"an honest coordinator, with no event: one part for 3 in 100 passes at the rate 0.591, two for a Pick that fails (7e-9): 2^{log2(0.03 * 0.591 * 2.0 ** 64 + 2 * 7e-9 * 2.0 ** 65):.1f}")

print("Adaptive: log2 of n_kappa; sigma; eps_c at 2^128 calls | the guess on the like term of the static bound")
spares = (2 * 128 * 1280 * 8191 / 2 ** 23 + 480) + 8 * (2 * 512 * (2 + 12 * 25) * refused_p + 256)
check(f"a stream of pieces has {spares:,.0f} spare blocks at most by the count of the file on a cipher, under 5,000", spares < 5000)
a_join = max(square(spared(x[2][0], 5000) + x[2][1]) for x in every)
lifts = 128 * (1280 * 14 + 1536 * 12) // 16        # the drawn numbers under 128 nonces
pieces = most[0][3] + 5000
small = 24 * ((MASKS + 5000) ** 2 + (VEIL + 5000) ** 2)
case5 = lifts * most[0][0] + (128 * 384 + 5000) * pieces + most[0][4] ** 2 + most[0][5] ** 2 + 2 * (most[0][6] ** 2 + sum(b * b for b in most[1][2:])) + small
case1 = (16 * 384 + 16 * 251 + 154 + 33 * 5000) * pieces + 16 * most[0][1] + (SKETCH + 5000) ** 2 + small
a_part = 1.01 * max(case1, case5) / 2 ** 129
a_key = square([b + 5000 for b in KEY])
check(f"sigma under one seed: 2^{log2(a_key):.2f} for a key generation, 2^{log2(a_join):.2f} for a join, 2^{log2(a_part):.2f} for a part",
      log2(a_key) < -101 and log2(a_join) < -90.7 and log2(a_part) < -91.5)
a_key, a_join, a_part = 2.0 ** -101, 2 ** -90.7, 2 ** -91.5


def adaptive(f, cap, calls=2.0 ** 128, runs=2.0 ** 10):
    n = 3 * f + 1
    keys = comb(n, f) * n * (4 * runs + (15 + NAMES + 2 * (n - 1)) * cap)
    sigma = comb(n, f) * n * (runs * a_key + cap * (a_join + a_part))
    plain = (1 + calls * 2.0 ** -249) * (keys * 2.0 ** -450 + (calls + keys) * keys * 2.0 ** -256)
    guess = sum(comb(n, j) for j in range(f + 1))
    k, _, _, other = static(f, cap, cap, runs)
    return keys, sigma, plain, guess, guess * k * (calls + other) * 2.0 ** -256


for cap in (64, 56, 40):
    for f in (1, 4, 8):
        keys, sigma, plain, guess, like = adaptive(f, 2.0 ** cap)
        print(f"caps 2^{cap}, {2 * f + 1} of {3 * f + 1}: {log2(keys):.1f}; {log2(sigma):.1f} ({sigma / log(2):.3f} bit); {log2(plain):.1f} | factor 2^{log2(guess):.1f}, term 2^{log2(like):.1f}")
print(f"17 of 25 at 2^64, with no call: eps_c = 2^{log2(adaptive(8, 2.0 ** 64, 0.0)[2]):.1f}, and 2^{log2(adaptive(8, 2.0 ** 64, 0.0)[4]):.1f} under the guess")
check("on each row the search is 0 to 2 bits dearer for the bound with no guess",
      all(0 < log2(adaptive(f, 2.0 ** 64)[2] / adaptive(f, 2.0 ** 64)[4]) < 2 for f in range(1, 9)))

print("\n3. Known errors. Seeds n_0 | the largest delta = 2^-k with eps_4 <= 2^-320 | log2 of eps_4^+ at delta = 2^-127")
lchoose = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)


def eps4(n0, ldelta, plus=0):
    """log2 of the bound for one name in units of W = W_1, or None if no error passes. plus = 1 sums all n_0 sets, one step short."""
    n, t, terms = n0 - 1 + plus, 10.899 * sqrt(n0) - plus, []
    if n <= t:
        return None
    for j in range(n + 1):
        left = t - j
        if left <= 0:                              # later terms fall by n delta / (j + 1) each
            if n * 2.0 ** ldelta / (j + 1) >= 0.5:
                return 0.0
            terms.append(lchoose(n, j) + j * ldelta + 1)
            break
        if n - j >= left:
            terms.append(lchoose(n, j) + j * ldelta - 2 * left ** 2 / (n - j) / log(2))
    big = max(terms)
    return big + log2(sum(2.0 ** (x - big) for x in terms)) + 1 + log2(512) + 2.0 ** -80


for f in range(1, 9):
    n0 = comb(3 * f + 1, f)
    a, b = eps4(n0, -1), eps4(n0, -127, 1)
    first = "no error passes" if a is None else f"k = {next(k for k in range(1, 125) if eps4(n0, -k) <= -320)}"
    print(f"{2 * f + 1} of {3 * f + 1}, {n0:,} | {first} | {'no error passes' if b is None else f'{b:.1f}'}")
under = lambda x, bound: x is None or x <= bound      # None: no error passes; 0: the bound is void
check("eps_4^+ stays under 2^-320 on each row", all(under(eps4(comb(3 * f + 1, f), -127, 1), -320) for f in range(1, 9)))
check("17 blocks beside 2^19 listed ones have at most e^(2^-104) times their mass in a table", 17 * (2 ** 19 + 17) * 1.01 / 2 ** 128 < 2.0 ** -104)
check("control: with delta = 1/2 the bound is void at 17 of 25", eps4(comb(25, 8), -1) >= 0 and not under(eps4(comb(25, 8), -1), -320))

print("\n4. What a place shows. H_0: signers outside C+, with hidden terms; H_+: honest signers in C+, with known terms")


def shown(h0, hp, sent, disputed, inside=False):
    """Rank of the forms in the hidden terms alone that messages and shown pads span, modulo 101, and whether the sum is among them."""
    members = list(range(h0 + hp))
    pairs = list(combinations(members, 2))
    width = len(pairs) + h0                        # pads first, so that elimination leaves forms in the terms
    rows = []
    for j in sent:
        row = [(1 if a == j else -1 if b == j else 0) % 101 for a, b in pairs] + [int(j == l) for l in range(h0)]
        rows.append(row)
    for i, (a, b) in enumerate(pairs):
        if (a in disputed or b in disputed) and (inside or b >= h0):
            rows.append([int(i == c) for c in range(width)])

    def reduce(rows):
        rows, out = [r[:] for r in rows], []
        for c in range(width):
            pivot = next((r for r in rows if r[c]), None)
            if pivot:
                rows.remove(pivot)
                inv = pow(pivot[c], -1, 101)
                rows = [[(x - r[c] * inv * y) % 101 for x, y in zip(r, pivot)] for r in rows]
                out.append(c)
        return out
    left = [c for c in reduce(rows) if c >= len(pairs)]
    total = [0] * len(pairs) + [1] * h0
    return len(left), len(reduce(rows + [total])) == len(reduce(rows))


states = wrong = more = 0
for h0, hp in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 2)):
    everyone = set(range(h0 + hp))
    for k in range(3 ** (h0 + hp)):                # 0: silent, 1: has sent, 2: has sent and answered a dispute
        state = [k // 3 ** i % 3 for i in range(h0 + hp)]
        sent, disputed = {i for i in everyone if state[i]}, {i for i in everyone if state[i] == 2}
        claim = set(range(h0)) <= sent and (sent == everyone or set(range(h0)) <= disputed)
        states += 1
        wrong += shown(h0, hp, sent, disputed) != ((1, True) if claim else (0, False))
        more += shown(h0, hp, sent, disputed, True)[0] > claim
check(f"{states:,} states: the sum shows exactly if all honest signers have sent, or all of H_0 have sent and answered a dispute, and else nothing shows", wrong == 0)
check(f"control: with known masks on pairs inside H_0 too, more shows in {more:,} states", more > 0)

print("\n5. Three searches")
spread = 62 ** 2 / 12 * 138100                     # 15^2 |s_1|^2 + 62^2 |s_2|^2 under the test |s_1|^2 + 12 |s_2|^2 < 138,100
check(f"the lift: one of 1,280 coefficients of u reaches 2^16 in size with chance under 2^{log2(2 * 1280) - 2 ** 32 / (2 * spread) / log(2):.1f}; "
      "516 x_1 and 43 x_2 do not wrap", 15 ** 2 < 62 ** 2 / 12 and 516 * 15 < 2 ** 16 and 43 * 31 < 2 ** 15)
p, n = 8191 / 2 ** 23, 19000
term = lambda k: lchoose(n, k) + k * log2(p) + (n - k) * log2(1 - p)
share = 1 - sum(2.0 ** term(k) for k in range(15))
entropy = -(p * log2(p) + (1 - p) * log2(1 - p))
check(f"lists: of {n:,} strings in {n // 4:,} blocks (2^{log2(n / 4):.1f} calls) a share of {share:.2f} has 15 refusals or more, each such list a chance under "
      f"2^{15 * log2(p) + (n - 15) * log2(1 - p):.1f}; the other {24 * 1280 - n:,} strings of 24 attempts hold {(24 * 1280 - n) * entropy:,.0f} bits, "
      f"against 2^{256 - 176} false hits in a whole search", share > 0.8 and (24 * 1280 - n) * entropy > 120)

RING, KEYS, HITS, ON = 2 ** 17, 2 ** 16, 256, (0, 0, 1, 2, 3, 4)      # ON: the audited attempt of each masked position
ROOTS = [pow(1753, 2 * j + 1, Q) for j in range(256)]                 # the roots of X^256 + 1 modulo q; root 255 - j is the inverse of root j


def solve(rows, n, m):
    """The solution modulo a prime m of rows (n factors, then the right side), or None if a column is free."""
    rows = [r[:] for r in rows]
    for c in range(n):
        i = next((i for i in range(c, len(rows)) if rows[i][c] % m), None)
        if i is None:
            return None
        rows[c], rows[i] = rows[i], rows[c]
        inv = pow(rows[c][c], -1, m)
        top = rows[c][c:] = [x * inv % m for x in rows[c][c:]]
        for r in rows[c + 1:]:
            y = r[c]
            if y:
                r[c:] = [(a - y * b) % m for a, b in zip(r[c:], top)]
    out = [0] * n
    for c in reversed(range(n)):
        out[c] = (rows[c][n] - sum(a * b for a, b in zip(rows[c][c + 1:n], out[c + 1:]))) % m
    return out


def values(poly):
    out = []
    for z in ROOTS:
        y = 0
        for a in reversed(poly):
            y = (y * z + a) % Q
        out.append(y)
    return out


def star(x, s):
    """Lane i is the sum of x_(b + i) s_b, with a minus where b + i passes 255."""
    wide = x + [-a for a in x]
    return [sum(a * b for a, b in zip(wide[i:i + 256], s)) for i in range(256)]


class Batch:
    """A key with A and t at the roots, and five audited attempts: X = (x_1, 2 x_2), the hidden piece r, and e_u = u - r modulo 2^17."""

    def __init__(self, rng):
        poly = lambda b, by=1: [by * rng.randint(-b, b) for _ in range(256)]
        s = [poly(4) for _ in range(11)]
        self.key = list(zip(*map(values, s)))
        self.a = [[[rng.randrange(Q) for _ in range(5)] for _ in range(6)] for _ in ROOTS]
        self.t = [[(sum(x * y for x, y in zip(row, k)) + k[5 + i]) % Q for i, row in enumerate(a)] for a, k in zip(self.a, self.key)]
        x = [[poly(15) for _ in range(5)] + [poly(31, 2) for _ in range(6)] for _ in range(5)]      # wider than the tables draw
        self.r = [[rng.randrange(RING) for _ in range(256)] for _ in range(5)]
        self.e = [[(sum(lane) - r) % RING for lane, r in zip(zip(*map(star, these, s)), rs)] for these, rs in zip(x, self.r)]
        self.x = [list(map(values, these)) for these in x]

    def opens(self, r):
        """Whether these five values of r give the key, by 256 systems of 11 equations."""
        u = [values([(a + b + RING // 2) % RING - RING // 2 for a, b in zip(e, rs)]) for e, rs in zip(self.e, r)]
        for j in range(256):
            rows = [[x[255 - j] for x in these] + [y[255 - j]] for these, y in zip(self.x, u)]
            rows += [row + [int(i == l) for l in range(6)] + [self.t[j][i]] for i, row in enumerate(self.a[j])]
            if solve(rows, 11, Q) != list(self.key[j]):
                return False
        return True


def block(key, i):
    """A toy cipher: a hash of key and block number."""
    return hashlib.shake_128(key.to_bytes(4, "little") + i.to_bytes(4, "little")).digest(16)


def veil(key):
    b = block(key, 7) + block(key, 8) + block(key, 9)
    return [int.from_bytes(b[8 * i:8 * i + 8], "little") % P for i in range(6)]


def factors(rng):
    """For a challenge c: its 256 factors on u-hat, 2 (c c*)_k on Gamma_1 to Gamma_127, and 1 on the constant."""
    c, own = [0] * 256, [0] * 256
    where = [(i, rng.choice((-1, 1))) for i in rng.sample(range(256), 49)]
    for i, a in where:
        c[i] = a
        for l, b in where:
            own[(i - l) % 256] += a * b if i >= l else -a * b
    return c + [2 * y for y in own[1:128]] + [1]


def play(rng, batch, answers, inside=True):
    """Answers on case 1, less their known parts. Gives the keys that were tried, and r of the five attempts."""
    phi, rest = rng.randrange(1, P), [rng.randrange(P) for _ in range(128)]
    hat = [[phi * ((P * x + RING // 2) // RING) % P for x in r] for r in batch.r]
    table = {}
    for key in rng.sample(range(KEYS), answers):
        key += KEYS * (not inside)
        forms, weights = [factors(rng) for _ in ON], [[rng.randrange(P) for _ in ON] for _ in range(6)]
        v = [sum(a * b for a, b in zip(form, hat[at] + rest) if a) % P for form, at in zip(forms, ON)]
        value = [(sum(a * b for a, b in zip(row, v)) + phi * w) % P for row, w in zip(weights, veil(key))]
        table[block(key, 0)] = (block(key, 1), forms, weights, value)
    rows, hits = [[] for _ in range(5)], 0
    for key in range(KEYS):
        hit = table.get(block(key, 0))
        if hit and hit[0] == block(key, 1):
            v = solve([row + [y - phi * w] for row, y, w in zip(hit[2], hit[3], veil(key))], 6, P)
            for form, at, y in zip(hit[1], ON, v):
                rows[at].append(form + [y])
            hits += 1
            if hits == HITS:
                break
    if hits < HITS:
        return hits, None
    first = solve(rows[0][:392], 384, P)
    found = [first[:256]] + [solve([r[:256] + [r[384] - sum(a * b for a, b in zip(r[256:384], first[256:]))] for r in rows[at]], 256, P) for at in range(1, 5)]
    inv = pow(phi, -1, P)
    return key + 1, [[(x * inv % P * RING + P // 2) // P % RING for x in h] for h in found]


rng = random.Random(1)
batches = [Batch(rng) for _ in range(2)]
check("the last step: r of five audited attempts gave the key in 2 of 2 plays", all(b.opens(b.r) for b in batches))
check("control: with one coefficient of r off by one it does not", not batches[0].opens([[batches[0].r[0][0] + 1] + batches[0].r[0][1:]] + batches[0].r[1:]))
print(f"veils: one call tests a key, and {HITS} hits take 2^{log2(HITS):.0f} 2^256/m calls for m answers")
for batch, answers in zip(batches, (512, 1024)):
    tried, r = play(rng, batch, answers)
    expected = HITS * (KEYS + 1) / (answers + 1)
    check(f"play, keys of 16 bits, {answers} answers: {HITS} hits after {tried:,} keys ({expected:,.0f} by the count) gave the key",
          r is not None and batch.opens(r) and 0.85 < tried / expected < 1.15)
check("control: with the keys of the veils outside the search no entry is hit", play(rng, batches[0], 64, False) == (0, None))
raise SystemExit(0 if ok else 1)
