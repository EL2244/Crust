"""Constants of proofs/moulin-majority-channels.md. Chances are printed as powers of 2.

Run: python3 majority-channels.py
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 80
P, Q_MOD = 16476570255361, 8380417
two = lambda e: D(2) ** D(e)
log2 = lambda x: float(D(x).ln() / D(2).ln())
lg = lambda x: f"2^{log2(x):.2f}"
DELTA = two(-174)


def encoded(n):
    """Length of encode_string of SP 800-185 on n bytes."""
    return 1 + max(1, ((8 * n).bit_length() + 7) // 8) + n


def slots(n, runs_in, runs_out, generations=0):
    """Slots among committees of n: the caps on runs into and out of committees sum to these counts."""
    return n * ((n - 1) * generations + (2 * n - 1) * runs_in + n * runs_out)


def eps_ct(n_sl, n_ct, c_max, n_dec):
    """Lemma 1."""
    return n_sl * DELTA + (n_ct * n_ct / 2 + c_max * n_dec) * two(-256)


def key_term(y):
    """The term for one key in the first bound of section 4 of the static proof."""
    inner = D("1.04") * (y + two(-4900)) ** (D(511) / 512) + two(-134)
    return D("1.001") * (two(-1000) + D("1.02") * inner ** (D(4095) / 4096))


def terms(q, depth, h, messages):
    """X, and the additive terms of Theorem 1 beside x and Kem, without Col and with it."""
    qb = h + two(43) * messages
    root = 2 * (depth * q / two(255)).sqrt() + 4 * (depth * q / two(383)).sqrt()
    add = 4 * qb / two(256) + (2 * qb * qb + two(8) * messages * messages) / two(512) + 5 * qb / two(384)
    col = 4 * (2 * (2 * depth * q).sqrt() + qb.sqrt()) ** 2 * (q + qb) / two(512)
    return root, add, col


print("1. Lengths at which inputs meet")
label = encoded(len("moulin-m/1/title"))
print("titles whose hash has an input of 33 or 64 bytes:", [n for n in range(1, 256) if label + encoded(n) in (33, 64)], "bytes")
print("least input with a part of 64 bytes and a label of 14:", encoded(14) + encoded(64), "bytes")
print("M' for which tr || M' has the 1,600 bytes of J:", 32 + 1568 - 64, "bytes; mu || w1:", 64 + 6 * 256 * 4 // 8, "; pk:", 32 + 6 * 256 * 10 // 8)
print("lanes of 136 k bytes that have 33, 48, 832, 1,600 or 1,952 bytes:", [n for n in (33, 48, 832, 1600, 1952) if n % 136 == 0])
k = 4
gen, enc, dec = 1 + k * k + 2 * k + 1, 2 + k * k + 2 * k + 1, 2 + k * k + 2 * k + 1 + 1
print(f"calls of key generation {gen}, encapsulation {enc}, decapsulation with its check {dec}; in one step at most {255 * dec} < 2^13 = {2**13}")
print(f"decryption misses its message: {lg(two(D('-174.8')) + two(-256))}")

print("2. Slots")
R, M = two(23), two(73)
n_dec = 255 * M
rows = [("caps for each committee, 2^23 runs among 128", slots(128, R, R), slots(128, R, R), 383 * R),
        ("a cap on all runs, 2^20 keys", two(20) * 255 * R, slots(128, R, R), 255 * R),
        ("a cap of 2^39 on all ciphertexts, 2^20 keys", two(59), two(39), two(39))]
m25 = slots(25, two(15), two(15), 1)
rows += [("17 of 25, 2^15 resharings, each run once", m25, m25, D(74)),
         ("the same with a cap on all runs", 25 * (two(15) + 1) ** 2 * 49, m25, 49 * (two(15) + 1)),
         ("the same with 16 runs and 16 targets", 25 * (two(15) + 1) * (49 + 25 * 16) * 16, 25 * (two(15) + 1) * (49 + 25 * 16) * 16, D((49 + 25 * 16) * 16))]
for name, n_sl, n_ct, c in rows:
    print(f"{name}: slots {lg(n_sl)}, largest cap {lg(c)}, eps_ct {lg(eps_ct(n_sl, n_ct, c, n_dec))}"
          f" (failures {lg(n_sl * DELTA)}, equal {lg(n_ct * n_ct * two(-257))}, early {lg(c * n_dec * two(-256))})")
print(f"places drawn ahead: 2^39 give {lg(two(39) * DELTA + two(78 - 257))}, 2^51 give {lg(two(51) * DELTA + two(102 - 257))}")

print("3. The bound on bytes, advantages at 0, 2^23 keys, 2^64 runs, 2^73 messages, depth 2^32")
x = two(64 - 329) + R * key_term(D(0))
for e in (128, 160, 180):
    root, add, col = terms(two(e), two(32), two(e), M)
    out = [lg((root + (x + eps_ct(n_sl, n_ct, c, n_dec) + add + 2 * col).sqrt()) ** 2) for _, n_sl, n_ct, c in rows[:3]]
    qb = two(e) + two(116)
    print(f"2^{e} queries of each kind: quantum {', '.join(out)}; classical {lg(x + eps_ct(*rows[2][1:], n_dec) + add + qb * qb / two(513))}")
_, add, _ = terms(two(128), two(32), two(128), M)
qb = two(128) + two(116)
out = [lg(two(64 - 329) + key_term(D(0)) + eps_ct(n_sl, n_ct, c, n_dec) + add + qb * qb / two(513)) for _, n_sl, n_ct, c in rows[:3]]
print(f"one signing key, 2^128 classical queries, under the three caps of part 2: {', '.join(out)}")

print("The same for one signing key, with ML-KEM at the price of a generic search, 4 D Q / 2^256 for each target (an estimate)")
keys = [128 * (R + 1), two(20), two(20), 25 * (two(15) + 1), 25 * (two(15) + 1)]
for e in (128, 180):
    root, add, col = terms(two(e), two(32), two(e), M)
    one = 4 * two(32) * two(e) / two(256)
    for (name, n_sl, n_ct, c), n_ek in zip(rows, keys):
        rest = two(64 - 329) + key_term(D(0)) + eps_ct(n_sl, n_ct, c, n_dec) + add + 2 * col
        print(f"2^{e} queries, {name}: by slots {lg((root + (rest + n_sl * one).sqrt()) ** 2)}, with many keys {lg((root + (rest + max(c, n_ek) * one).sqrt()) ** 2)}")

print("4. Terms that no query raises, one key, 17 of 25, 2^15 resharings, 2^64 runs and attempts, 2^73 messages")
_, add, _ = terms(D(0), D(0), D(0), M)
base = key_term(D(0)) + two(64 - 329) + add + eps_ct(m25, m25, D(74), n_dec)
print(f"majority and packed {lg(base)}; helped {lg(base + two(64 - 169))}")
q8, p4 = D(Q_MOD) ** -8, D(P) ** -4
check = two(D("22.1")) / D(P) ** 8
print(f"per run: check {lg(check)}, with the tag test {lg(check + two(-338) + two(-349))}; four rounds, 32 attempts at T = 128 {lg(32 * (129 * q8 + p4))}")

print("5. The rows of the margins bound the sums of these terms: roots apart, and the others")
worst = D(0)
for e in range(64, 257, 8):
    h, own = two(e), two(43) * (M + 2)
    _, add, _ = terms(D(0), D(0), h, M)
    qb = h + own
    row = 10 * h / two(256) + 28 * h * (h + own) / two(512) + 5 * own / two(256) + 7 * own * own / two(512)
    worst = max(worst, (add + qb * qb / two(513)) / row)
    for d in (30, 32, 54, 64):
        root, add, col = terms(h, two(d), h, M)
        row_root = 4 * (two(d) * h / two(256)).sqrt() + (72 * two(d) * h * own / two(512)).sqrt()
        row_add = 10 * h / two(256) + 24 * h * (h + own) / two(512) + 5 * own / two(256) + 6 * own * own / two(512) \
            + 2 * (8 * (18 * two(d) * h).sqrt() + (6 * (2 * h + own)).sqrt()) ** 2 * (5 * h + own) / two(512)
        worst = max(worst, root / row_root, (add + 2 * col) / row_add)
print(f"largest ratio of a sum here to the sum in a row, 2^64 to 2^256 queries: {float(worst):.3f}")
assert worst < 1

print("6. Key generations that pass, beside clones of all honest parties, 2^73 messages")
for n, f in ((3, 1), (25, 8), (128, 42)):
    print(f"N = {n}, f = {f}: at most {lg(M / (22 * (n - f)))}")
