"""Frazil for outside signers on streams from AES (proofs/outside-tables-streams.md): positions, blocks of a name, and the added terms.

Run: python3 outside_tables_streams.py   (a few seconds; it reads specs/outside-tables.md and code/outside-tables/runs/plans.txt)

Blocks follow sections 3 and 4 of specs/frazil.md in three rounds and sections 2 and 4 of specs/outside-tables.md.
The bound on known errors is that of proofs/frazil-streams.md. All logarithms are to the base 2.
"""
import re
from math import ceil, comb, e, expm1, floor, lgamma, log, log2, sqrt
from pathlib import Path

TOP = Path(__file__).resolve().parents[3]
P = 60392640 * 8380417 + 1
SPARES, LISTED, LEVELS, CALLS = 2 ** 11, 2600, 10, 128
KEY, SETUP = 57, 64                               # caps on batches: for a stored key, and for a set-up on AES
ok = True


def check(text, good):
    global ok
    ok &= bool(good)
    print(("ok    " if good else "FAIL  ") + text)


head = next(x for x in (TOP / "specs/outside-tables.md").read_text().split("\n") if "M; h" in x)
ROWS = [(int(m), int(h)) for m, h in re.findall(r"\| (\d+); (\d+) ", head)]
number = lambda m: 2 if m <= 16 else 4            # bytes of a piece modulo 2^m
products = lambda w: 2 ** w - 1 - w               # kept products of w index bits
PARTS = ((1280, 4, 17, 48), (1536, 5, 16, 59))    # lanes, bits of a magnitude, ring, fair bits
DIGITS, CELLS, K0 = ((4, 27), (5, 32), (5, 37)), 128, 4
kit_strings = lambda h: 6 + 8 * (h + 1)           # upsilon, r_0, the screen and the factors modulo P
kit_blocks = lambda h: kit_strings(h) // 2 + 2 * (1 + 2 * (h + 1))


def batch(m, h, attempts, kits, short, levels=LEVELS):
    """Blocks of source, mask, blind and pieces that one seed reads, with no spare."""
    slots = m - 2 * h
    source = mask = 0
    for lanes, w, ring, t in PARTS:
        source += attempts * lanes * (w + t - 1 + 8 * (sum(number(ring - i) for i in range(w)) + number(ring))) / 128
        mask += attempts * lanes * (products(w if short else w - 1) + t - 1) / 128
    numbers = sum(number(i) for i in range(1, 23)) + sum(number(22 - i) for i in range(15))
    bits = sum(w + t for w, t in DIGITS) + 7 + 44
    gates = sum(products(w) + t for w, t in DIGITS) + 2 * products(7) + 44 + CELLS - 1 - K0 + CELLS
    here = kits // slots
    source += slots * (numbers * here / 16 + bits * ceil(here / 64) / 2 + 8)     # a region starts at a new block
    mask += slots * (gates * ceil(here / 64) / 2 + 8)
    mask += (slots == 1) * (14 * levels + 1) * 66      # values of levels and x_0, in rings of 2 and 64 blocks
    return [ceil(source), ceil(mask), (2 if slots == 1 else 1) * 66 * m, 64 * attempts + kit_blocks(h) * kits]


def compared(nodes, levels):
    """Kept products in the first levels of a comparison: one for the lowest join of a level, two for each other."""
    return 0 if levels == 0 else 2 * (nodes // 2) - 1 + compared(ceil(nodes / 2), levels - 1)


COMPARED = 6 * compared(9, 3) + 4 * compared(49, 6)


def keygen(m):
    """The same for a key generation, with the stream of masks and M streams of lock keys."""
    return [5766 // 2 + 2, ceil((5632 + 128 + 1 + COMPARED) / 2) + (14 * LEVELS + 1) * 3 + 8, 11 * m + 8, 2816 // 4] + [4] * m


sigma = lambda blocks, spares=SPARES: 1.01 * sum((b + spares) ** 2 for b in blocks) / 2 ** 129
largest = lambda m, h: batch(m, h, 128, 512 // (m - 2 * h) * (m - 2 * h), True)
usual = lambda m, h: batch(m, h, 36, ceil(54 / (m - 2 * h)) * (m - 2 * h), False)

print("1. Positions and strings")
check(f"the specification has the rows {ROWS}", len(ROWS) == 10)
most = max(h for _, h in ROWS)
check(f"a kit takes at most {kit_blocks(most)} blocks of its 128, and its {kit_strings(most)} strings fill whole blocks",
      kit_blocks(most) <= 128 and all(kit_strings(h) % 2 == 0 for _, h in ROWS))
check("attempts end before block 2^13, kits before block 2^30 + 2^16, and numbers of strings lie under 2^33",
      64 * 128 <= 2 ** 13 and 128 * 512 <= 2 ** 16 and 4 * (2 ** 30 + 2 ** 16) < 2 ** 33)
refused = 1 - P * ((2 ** 64 - 1) // P) / 2 ** 64
strings = 512 * kit_strings(most)
check(f"a string is refused with 2^{log2(refused):.2f} modulo P and 2^{log2(8191 / 2 ** 23):.4f} modulo q; pieces hold {strings:,} strings at most, with {strings * refused:.2f} refusals in the mean",
      refused < 2 ** -15.5 and 8191 / 2 ** 23 < 2 ** -10 and strings < 2 ** 16 and strings * refused < 1)
check("2^11 refusals among 2^19 strings have a chance under 2^-1000", SPARES * log2(e * (2 ** 19 + SPARES) / (SPARES * 2 ** 10)) < -1000)
deep = max(products(w - 1) + t - 1 + w * (2 ** (w - 1) - 1) for _, w, _, t in PARTS)
alias = max(products(w) + 2 * (t - 1) + 16 + w for _, w, _, t in PARTS)
kit = CELLS * (CELLS - 1 - K0) + 2 * products(7) + 2 * 44 + 16 + CELLS + sum(products(w) + 2 * t + 16 + w for w, t in DIGITS)
entries = 128 * 2816 * max(deep, alias) + 512 * kit
after, count = 256 * ceil(ceil(entries / 256 / 8) / 8) + 2 ** 10, 2
while after > 1:
    after, count = ceil(after / 8), count + 1
check(f"a check that folds: at most {max(deep, alias)} products for a place and {kit:,} for a kit, 2^{log2(entries):.1f} entries, {count} levels",
      entries < 2 ** 27 and count <= LEVELS)

print("\n2. Blocks that one seed reads: source, mask, blind, pieces | log2 of what the name adds to sigma")
for m, h in ROWS:
    print(f"{m}; {h}: " + "; ".join(f"{text} {', '.join(f'{x:,}' for x in b)} | {log2(sigma(b)):.1f}" for text, b in
                                   (("largest", largest(m, h)), ("36 attempts", usual(m, h)), ("kits alone", batch(m, h, 0, 512 // (m - 2 * h) * (m - 2 * h), False)))))
every = [largest(m, h) for m, h in ROWS]
top = [max(b[i] for b in every) for i in range(4)]
worst, key = max(sigma(b, LISTED) for b in every), max(sigma(keygen(m), LISTED) for m, _ in ROWS)
check(f"all rows: at most {', '.join(f'{x:,}' for x in top)} blocks, under 2^19 with spares; at 2,600 spares a batch adds under 2^{log2(worst):.2f}",
      max(top) + LISTED < 2 ** 19 and log2(worst) < -91)
check(f"key generation among 25, with {COMPARED} kept products in comparisons: {', '.join(f'{x:,}' for x in keygen(25)[:5])} blocks; with 25 streams of lock keys it adds under 2^{log2(key):.2f}",
      log2(key) < -101 and 2 * max(keygen(25)) < 2 ** 14)
runs = re.findall(r"^(\d+); (\d+) \| \[(\d+), (\d+), \d+\](, short circuits)? \| \[(\d+), (\d+), (\d+), (\d+)\]",
                  (TOP / "code/outside-tables/runs/plans.txt").read_text(), re.M)
gaps = [[x - int(y) for x, y in zip(batch(int(r[0]), int(r[1]), int(r[2]), int(r[3]), bool(r[4])), r[5:])] for r in runs]
check(f"the {len(runs)} plans of batches that the crate lists, on {len({r[:2] for r in runs})} rows, lie under the count, by at most {max(g[0] for g in gaps)} blocks of source and {max(g[1] for g in gaps):,} of mask, and meet it on blind and pieces",
      len(runs) > 20 and all(g[0] >= 0 and g[1] >= 0 and g[2] == g[3] == 0 for g in gaps))
bare = [batch(int(r[0]), int(r[1]), int(r[2]), int(r[3]), bool(r[4]), 0)[1] - int(r[6]) for r in runs]
check("control: with no room for levels the count misses the plans on one slot", min(bare) < 0)

print("\n3. Known errors: seeds n_0 | the largest delta = 2^-k with eps_4 <= 2^-320")
lchoose = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)


def eps4(n0, ldelta, items=512):
    """log2 of eps_4 in three rounds, or None if no error can pass the margin."""
    n, t, terms = n0 - 1, 10.899 * sqrt(n0), []
    if n <= t:
        return None
    for j in range(n + 1):
        left = t - j
        if left <= 0:                 # later terms shrink by n delta / (j + 1) each
            if n * 2.0 ** ldelta / (j + 1) >= 0.5:
                return 0.0
            terms.append(lchoose(n, j) + j * ldelta + 1)
            break
        if n - j >= left:
            terms.append(lchoose(n, j) + j * ldelta - 2 * left ** 2 / (n - j) / log(2))
    big = max(terms)
    return big + log2(sum(2.0 ** (x - big) for x in terms)) + 1 + log2(items) + 2.0 ** -79


need = lambda n0: None if eps4(n0, -1) is None else next(k for k in range(1, 125) if eps4(n0, -k) <= -320)
for m, h in ROWS:
    print(f"{m}; {h}: {comb(m, h):,} | {'no error passes' if need(comb(m, h)) is None else 'k = ' + str(need(comb(m, h)))}")
check("k = 17 serves all rows, and k = 24 serves 25; 12 at 2^19 kits", all((need(comb(m, h)) or 0) <= 17 for m, h in ROWS) and eps4(comb(25, 12), -24, 2 ** 19) <= -320)
check(f"control: k = 17 does not serve 25; 12, where eps_4 is 2^{eps4(comb(25, 12), -17):.0f} at 512 kits", eps4(comb(25, 12), -17) > -320)
check("a kit reads one block and at most 16 spares for its two strings, under the 2,321 of a short test", 1 + 16 <= 2321)
check("control: with delta = 1/2 the bound is void at 25; 8", eps4(comb(25, 8), -1) >= 0)

print("\n4. Static corruption, among 25: hidden keys; sigma; a call of an ideal cipher; 2^128 calls; the keys of all streams among 13 and 25")
hidden = lambda m, names, keys: 4 * names + (m + 4) * keys
for text, names, keys in (("one key", 2 ** KEY, 1), ("one key after 2^30 key generations", 2 ** KEY, 2 ** 30), ("2^64 batches, 2^7 keys", 2 ** SETUP, 2 ** 7)):
    nk, s = hidden(25, names, keys), names * worst + keys * key
    print(f"{text}: 2^{log2(nk):.2f}; 2^{log2(s):.1f}; 2^{log2(nk) - 256:.1f}; 2^{log2(nk) - 256 + CALLS:.1f}; "
          + ", ".join(f"2^{log2(comb(m, h)) + 2 * log2(nk) - 256:.1f}" for m, h in ((13, 4), (25, 8))))
check("the factor is under 1 + 2^-34 at 2^57 batches and under 1 + 2^-27 at 2^64, also with 2^30 key generations",
      all(expm1(2 ** n * worst + 2 ** 30 * key) < 2.0 ** (n - 91) for n in (KEY, SETUP)))
print(f"2^30 key generations add 2^{log2(hidden(25, 0, 2 ** 30)):.1f} hidden keys and 2^{30 + log2(key):.1f} to sigma; the factor reaches 2 at 2^{log2(log(2) / worst):.1f} of the largest batches")

print("\n5. Adaptive corruption, the largest batches, 2^128 calls: n_kappa; sigma'; eps_c and its part with no call. Rounded up")
wide = max(8 * (2 * strings * refused + 256), 8 * (2 * 2 ** 14 * refused + 256) + 2 * 2 ** 14 * 2 ** -10 + 480)
check(f"a reader lists at most {wide:,.0f} spare blocks by the count on a cipher, under 2,600", wide < LISTED)
up = lambda x: f"2^{ceil(10 * x) / 10:.1f}"
cost = 0
for m, h in ROWS:
    n0, luck, cells = comb(m, h), 1 + 2.0 ** (CALLS - 249), []
    for names, keys in ((2 ** KEY, 1), (2 ** SETUP, 2 ** 7)):
        nk = n0 * hidden(m, names, keys)
        s = n0 * (names * sigma(largest(m, h), LISTED) + keys * sigma(keygen(m), LISTED))
        cipher, cost = log2(luck * (2.0 ** CALLS + nk) * nk) - 256, max(cost, s / log(2))
        cells.append(f"{up(log2(nk))}; {up(log2(s))} ({s / log(2):.4f} bit); {up(cipher)}, {up(2 * log2(nk) - 256)}")
    print(f"{m}; {h}: log2 n_0 = {log2(n0):.1f} | one key: {cells[0]} | 2^64 batches: {cells[1]} | the factor reaches 2 at "
          f"2^{floor(10 * log2(log(2) / (n0 * sigma(largest(m, h), LISTED)))) / 10:.1f} batches")
check(f"up to 2^64 batches the factor costs {cost:.4f} bit at most, so it reaches 2 at {1 / cost:.0f} set-ups at their cap", cost < 0.02 and 85 < 1 / cost < 95)
check("eps_4 stays under 2^-320 at delta = 2^-127", all(eps4(comb(m, h), -127) is None or eps4(comb(m, h), -127) <= -320 for m, h in ROWS))
raise SystemExit(0 if ok else 1)
