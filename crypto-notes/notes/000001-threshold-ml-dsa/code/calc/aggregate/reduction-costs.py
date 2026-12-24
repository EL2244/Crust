#!/usr/bin/env python3
"""What the classical reductions for flat and two-layer Moraine cost, and the part of each bound that honest work sets.

Run from code/calc:  python3 aggregate/reduction-costs.py

All sizes and chances are base-2 logarithms. proofs/aggregate-costs.md defines the machine, the caps and the unit prices.
Counts of calls follow the pinned parameters of the specifications. Times are rows of benchmarks/designs.
Part 10 serves the yardstick of security/recursion-inner-game.md."""
from math import comb, e, log2, pi, sqrt


def add(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


cdiv = lambda a, b: -(-a // b)
clog = lambda x: (x - 1).bit_length()
show = lambda text, *xs: print("  %-92s %s" % (text, "  ".join("%7.1f" % x for x in xs)))
good = True


def check(text, holds, must=True):
    global good
    good &= holds == must
    print("  %-92s %s" % (text, ("holds" if holds else "fails") + (", as it must" if holds == must else ", which is WRONG")))


SIGNS, CHECKS, LISTS, KEYS = 64, 64, 54, 28          # the caps; the count of aggregates is a parameter
PROOFS, EACH = 51, 5                                 # aggregates in Table 2; checks of inner proofs for each aggregate
KECCAK, INNER = 17.2, 16.2                           # gates of Keccak-f and of its 12 rounds
UF = {"gates": 203.8, "depth 2^40": 191.8, "depth 2^64": 189.9}
LWE = {"P": (310.8, 289.4), "p": (399.1, 367.8)}     # classical and quantum gates, at modulus P and at the 41-bit prime

print("1. Unit prices in gates")
binary = {1: 1}
for n in (2, 4, 8, 16, 32, 64, 128, 256):            # products of binary polynomials: schoolbook or refined Karatsuba
    binary[n] = min(n * n + (n - 1) ** 2, 3 * binary[n // 2] + 7 * (n // 2) - 3)
ADDER = 5                                            # gates of a full adder
times = lambda a, b: (1 + ADDER) * a * b
modadd = lambda n: (ADDER + ADDER + 3) * n           # add, subtract the modulus, select
Q_PRODUCT = log2(times(23, 23) + 3 * 2 * 36 * ADDER + modadd(23) + 2 * modadd(23))
P_PRODUCT = log2(times(41, 41) + times(41, 21) + times(21, 21) + 3 * 62 * ADDER + modadd(41) + 2 * modadd(41))
CYCLE = log2(2 * 8 * (times(53, 53) + 3000) + times(64, 64) + 3 * (512 + 64))
SECOND = CYCLE + log2(3.8e9)
sha = 80 * (7 * 64 * ADDER + 4 * 64 + 3 * 64 + 4 * 64) + 64 * (3 * 64 * ADDER + 4 * 64) + 8 * 64 * ADDER
show("a product in GF(2)[X] at 256 bits", log2(binary[256]))
show("a product modulo q or q' with two sums; modulo the 41-bit prime", Q_PRODUCT, P_PRODUCT)
show("one cycle of a core, at most; one second at 3.8 GHz", CYCLE, SECOND)
show("one compression of SHA-512, for comparison with the prices 17.2 and 18", log2(sha))

print("2. A call that a reduction answers and files")
MODULUS = 1 << 256 | 1 << 10 | 1 << 5 | 1 << 2 | 1


def square(a):
    r = sum(1 << 2 * i for i in range(256) if a >> i & 1)
    for i in range(510, 255, -1):
        if r >> i & 1:
            r ^= MODULUS << i - 256
    return r


def gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << a.bit_length() - b.bit_length()
        a, b = b, a
    return a


power = [2]
for _ in range(256):
    power.append(square(power[-1]))
check("X^256 + X^10 + X^5 + X^2 + 1 is irreducible", power[256] == 2 and gcd(MODULUS, power[128] ^ 2) == 1)
hashing = lambda products, sums: products * (binary[256] + 2 * 256 + 511) + sums * 5 * 256
cell = 1024 + 512 + 512 + 256                        # block, input, output, link to the next cell at this address
lookup = 256 + cell + 2 * (1024 + 512)               # address, data, comparison
chain = 512 + 256 + 256 + 64 + 32                    # address; the cell before, the first cell, head, count of blocks
last_pass = 2 * 512 + chain + 512 + 64 + 384 + 256   # list of cells, and an index of those under the key of the last proof
other = 4096                                         # tests of padding, reading a block again, handing it to a challenger
CIPHER = log2(hashing(4, 2) + 3 * lookup + 512 + 2 * (256 + cell) + 8 * 64 * ADDER + 2 * chain + last_pass + other)
AGAIN = log2(hashing(3, 1) + lookup + chain + 1024)  # a stored cell is read again, in a trial of an honest prover
RECORD = log2(hashing(3, 2) + 4 * (256 + 1024))
show("a new cell; a stored cell; a block of a string that is filed", CIPHER, AGAIN, RECORD)
print("  factor on 2^17.2 gates: a cell %.2f; a cell that a prover reads again %.2f" % (2 ** (CIPHER - KECCAK), (2 ** CIPHER + 2 ** AGAIN) / 2 ** KECCAK))
show("the least price of a call at which the factors 2 and 4 hold", CIPHER - 1, add(CIPHER, AGAIN) - 2)
check("with a failed attempt of 2^58 gates at chance e^-32 the second factor is under 2.1", (2 ** CIPHER + 2 ** AGAIN + 2 ** 58 * e ** -32) / 2 ** KECCAK < 2.1)
check("the first factor is under 2, and the second is under 4", CIPHER - KECCAK < 1 and add(CIPHER, AGAIN) - KECCAK < 2)
check("control: the first is under 2 at one gate for each bit of a block", 2 ** CIPHER / 1024 < 2, False)
ntt = lambda n: n // 2 * clog(n)
MODULE = add(log2(2 * (32 * ntt(256) + 64 * 256 + 4 * (ntt(256) + 256)) + 3 * 9216) + Q_PRODUCT, log2(8 * 57936 * 4 + 1024 * 12 * 6))
RING_P = add(log2(2 * (2 * ntt(4096) + 3 * 4096) + 3 * 8192) + Q_PRODUCT, log2(8 * 51600 * 4 + 4096 * 12 * 6))
RING_41 = add(log2(2 * ntt(4096) + 3 * 4096) + P_PRODUCT, log2(64 * 5474 * 4 + 4096 * 256 * 6))
show("a first read of an address: module, ring modulo P, ring at the 41-bit prime", MODULE, RING_P, RING_41)
full = cdiv(8 + 64 * 16128 + 17, 128)
show("a list of 16,128 hashes read out at a call of the salt hash, over 2^17.2", log2(full * (256 + cell)) - KECCAK)

print("3. Signing and verifying")
attempt = add(log2(29 * ntt(256) + 23 * 256 + 47 * 256) + Q_PRODUCT, log2(25 + 7 + 2) + KECCAK)
expand = add(log2(30 * 6) + KECCAK, log2(17 * ntt(256)) + Q_PRODUCT)
TEXT = log2(9) + add(KECCAK, RECORD)                 # a message of a kilobyte: SHAKE and the record
SIGN = add(log2(5.1) + attempt, log2(3) + KECCAK, TEXT, 16)
SLOW = add(log2(814) + attempt, log2(3) + KECCAK, TEXT, 16)
VERIFY = add(log2(12 * ntt(256) + 6 * 256 + 36 * 256) + Q_PRODUCT, log2(3 + 7 + 2) + KECCAK)
show("an attempt; a signature at 5.1 attempts; at 814; a verification; expanding a key", attempt, SIGN, SLOW, VERIFY, expand)

print("4. Calls of one party")
blocks = lambda words: cdiv(8 + 8 * words + 17, 128)             # after the first block, which a proof computes once
trials = lambda grinds: sum(2.0 ** (g % 64 + g // 64 / 8) for g in grinds)


def made(trees, grinds, digest):
    """Whole calls and blocks of a prover of the last proof; trees are (depth, words of a row)."""
    calls = sum(2.0 ** (d + 1) for d, w in trees) + trials(grinds)
    return log2(calls), log2(sum(2.0 ** d * (blocks(w) + blocks(2 * digest)) for d, w in trees) + trials(grinds))


def affine(mu, cut, levels, front):
    trees, grinds, n = [], list(front), mu
    for i, (k, rate, gq, t) in enumerate(levels):
        n -= k
        trees.append((n + rate, (2 ** mu - cut) >> n if i == 0 else 2 << k))
        grinds += [16] * k + [14] * (k - 1) + [gq]
    return made(trees, grinds + [15] * n, 4)


def outer_front(nb, na, m, gm):
    lf = clog(nb + na)
    fv = 7 + lf
    deg = [13 + fv] + [2] * 12 + [3] * (4 + lf) + [5] + ([3] * 9 + [2] * fv + [5]) * 5 + [2] * (6 + lf) + [m + 7] + [3] * (m - 5) + [4] * 5
    return [clog(d) + 14 for d in deg] + [gm]


F4 = [(6, 8, 87, 30), (4, 10, 86, 24)]
TWELVE = [((20, 136, 1, 19, 360448, 401), [[(6, 11, 411, 21), (5, 15, 86, 16)], [(6, 8, 342, 30), (5, 13, 402, 19)]]),
          ((20, 157, 1, 19, 262144, 401), [[(6, 11, 411, 21), (5, 15, 86, 16)], [(6, 8, 342, 30), (5, 13, 402, 19)]]),
          ((20, 187, 1, 19, 98304, 465), [[(6, 11, 214, 22), (5, 16, 86, 15)], [(6, 9, 213, 27), (5, 14, 87, 17)]]),
          ((22, 540, 2, 21, 1441792, 465), [[(6, 9, 218, 26), (4, 13, 89, 18), (4, 15, 150, 16)], F4 + [(4, 14, 151, 17)]]),
          ((22, 624, 2, 21, 1048576, 465), [[(6, 9, 218, 26), (4, 12, 86, 20), (4, 16, 150, 15)], F4 + [(4, 13, 402, 19)]]),
          ((22, 744, 2, 21, 393216, 18), [[(6, 9, 218, 26), (4, 13, 89, 18), (4, 16, 150, 15)], F4 + [(4, 14, 151, 17)]])]
both = lambda pairs: (max(x[0] for x in pairs), max(x[1] for x in pairs))
OUTER = both([affine(mu, cut, lv, outer_front(nb, na, m, gm)) for (mu, nb, na, m, cut, gm), sets in TWELVE for lv in sets])
SEVEN = {6: [[(6, 7, 20, 35), (4, 11, 85, 22)], [(6, 10, 470, 24), (4, 12, 86, 20)]],
         8: [[(6, 7, 148, 35), (4, 10, 145, 25), (3, 12, 272, 21)], [(6, 8, 470, 30), (4, 12, 86, 20), (4, 15, 214, 16)]],
         10: [[(6, 7, 88, 34), (5, 11, 85, 22), (4, 15, 150, 16)], [(6, 8, 279, 30), (4, 12, 86, 20), (5, 16, 150, 15)]]}
FLAT = both([affine(n + 13, 0, lv, [16] * 340 + [17, 18, 18, 19, 21]) for n in SEVEN for lv in SEVEN[n]])


def scalar(first, size, levels, pows, words, digest):
    trees = list(first)
    for fold, rate in levels:
        size -= fold
        trees.append((size + rate, words << fold))
    return made(trees, pows, digest)


WHOLE3 = scalar([(16 + 7, 128)], 16, [(4, 11), (4, 14)], [11, 12, 22, 22, 22], 4, 6)
REG1 = scalar([(20 + 6, 128), (18 + 7, 32)], 21, [(5, 9), (4, 12), (4, 15)], [26, 26, 26, 23, 24, 14], 3, 4)
REG3 = scalar([(21 + 5, 64), (18 + 7, 32)], 22, [(5, 8), (4, 11), (4, 15)], [24, 24, 24, 23, 24, 11, 12], 4, 6)
HIGH = both([scalar([(14 + r0, 64)], 14, [(5, r1)], [g0, g1] + outer_front(149, 1, 19, 0)[:-1], 4, 6) for r0, g0, r1, g1 in ((12, 406, 15, 404), (10, 86, 14, 281))])
for name, x in (("two layers", OUTER), ("near category 3", HIGH), ("flat, category 1", FLAT), ("whole, category 3", WHOLE3),
                ("registered, category 1", REG1), ("registered, category 3", REG3)):
    show("last proof, %s: whole calls; blocks" % name, *x)


def inner_proof(nu, g0rows, g1rows, cols, levels, pows, g0, gk):
    sponge = lambda words: cdiv(words, 16) + 1                   # a row, and one node for each row
    total, size = 2.0 ** (g0rows + 4) * sponge(63) + 2.0 ** (g1rows + 6) * (sponge(cols) + sponge(39)), g0rows
    for i, (fold, rate) in enumerate(levels):
        size += (i == 1) - fold
        total += 2.0 ** (size + rate) * sponge(4 << fold)
    search = trials(pows + [g0, gk, 18, 21, 16] + [13] * (2 * nu + 6))
    return log2(total + search), log2(search)


def shard(nu, rows, columns):
    """Calls of the inner hash, and gates, for one key table: 2^22 points in 512 cosets of 8,192."""
    words = rows + 14 + 2 * (2 ** (nu // 2) - 1)
    calls = log2(2.0 ** 22 * (cdiv(words, 16) + 2 / 3))
    products = columns * 512 * (64 * 2 ** nu + ntt(8192)) + 2 ** nu * 30 * (ntt(256) + 256)
    return calls, add(log2(products) + Q_PRODUCT, calls + INNER, nu + expand)


(IN12, NONCE12), (IN10, NONCE10) = inner_proof(12, 19, 15, 56, [(4, 7), (5, 9)], [20, 16, 16], 23, 19), inner_proof(10, 17, 13, 56, [(4, 6), (4, 8)], [16, 12, 14], 22, 17)
SH12, SH10 = shard(12, 218, 436), shard(10, 202, 404)
MD = log2(4 * cdiv(1 + 4032 * 27, 16))
DERIVE = add(log2(1023 * (2 ** 20 + ntt(8192))) + add(log2(148) + Q_PRODUCT, log2(128) + P_PRODUCT), 14 + expand)
HOLD = 10 + expand
show("inner hash: an inner proof at 4,096 and 1,024 slots; a key table; message digests of a check", IN12, IN10, SH12[0], MD)
show("gates: Register on four shards; on one of 1,024 keys; Derive on 16,384 keys; Hold", 2 + SH12[1], SH10[1], DERIVE, HOLD)

show("Register on four shards by its measured time, 20.9 s on 8 cores", log2(8 * 20.9) + SECOND)

print("5. Honest work at the caps")
# form: seconds of a check; core-seconds of the last proof and of the inner proofs; set-up of a list; last proof; calls and blocks of
# a check; of a set-up; first read; extractor; kappa; digest bits; lattice prices. Times are the most over the classes, times 1.5
# where two thirds of the class signed and the work grows with the signers.
FORMS = {
    "flat": (1.5 * 5.9e-3, (1.5 * 8 * 3.61, 0), HOLD, FLAT, (2141, 2 ** 13), (2, 16200), None, 95, 142, 256, None),
    "flat with a digest, small": (1.5 * 8.08e-3, (1.5 * 8 * 3.75, 0), HOLD, FLAT, (2141, 2 ** 13), (1026, 16200 + 1024 * 685), RING_41, 95, 142, 256, "p"),
    "flat with a digest, large": (1.5 * 10.3e-3, (1.5 * 8 * 2.03, 0), HOLD, WHOLE3, (2 ** 13, 2 ** 15), (1026, 16200 + 1024 * 685), RING_41, 102, 203, 384, "p"),
    "registered, small": (1.5 * 3.35e-3, (1.5 * 8 * 18.8, 0), DERIVE, REG1, (2 ** 13, 2 ** 15), (2 ** 24 + 2 ** 14, 10 * 2 ** 23 + 2 ** 14 * 686), RING_41, 106, 142, 256, "p"),
    "registered, large": (1.5 * 3.8e-3, (1.5 * 8 * 15.1, 0), DERIVE, REG3, (2 ** 13, 2 ** 15), (2 ** 24 + 2 ** 14, 10 * 2 ** 23 + 2 ** 14 * 686), RING_41, 106, 203, 384, "p"),
    "two layers": (1.5 * 1.45e-3, (8 * 4.63, 1.5 * 8 * 4 * 1.46), 2 + SH12[1], OUTER, (1693, 3800), (16130, 16128 * 907 + 1100), MODULE, 95, 142, 256, "P"),
    "near category 3": (1.5 * 1.43e-3, (8 * 4.59, 1.5 * 8 * 0.382), SH10[1], HIGH, (2 ** 13, 2 ** 14), (1026, 1024 * 808), RING_P, 98, 206, 384, "P"),
}
REQUEST = log2(16384 * (3309 + 1024) / 128) + RECORD             # filing the request of a prover
INNER_CHECK = log2(8 * 0.0117) + SECOND


def work(name, proofs, sign=SIGN):
    """F0, F, whole calls and cells of honest parties; whole calls of registrations and one check."""
    tv, tp, setup, proof, chk, sblocks, read, ext, kappa, digest, lwe = FORMS[name]
    calls = add(proofs + proof[0], CHECKS + log2(chk[0]), LISTS + log2(sblocks[0]))
    cells = add(proofs + proof[1], CHECKS + log2(chk[1]), LISTS + log2(sblocks[1]))
    f0 = add(SIGNS + sign, KEYS + 2 + expand, 14 + TEXT, ext, *([64 + read] if read else []))
    if setup != HOLD:                                            # the challenger registers
        f0 = add(f0, LISTS + add(setup, log2(sblocks[1]) + CIPHER))
    f = add(f0, LISTS + setup, CHECKS + log2(tv) + SECOND, proofs + add(log2(sum(tp)) + SECOND, REQUEST, 14 + VERIFY), cells + CIPHER)
    if lwe == "P":
        f = add(f, proofs + EACH + INNER_CHECK)
    return f0, f, calls, cells


WORK = {name: work(name, PROOFS) for name in FORMS}
print("  %-28s %8s %8s %8s %8s %8s %8s %8s %14s" % ("2^51 aggregates", "check", "provers", "set-up", "F0", "F", "calls", "cells", "at 814: F0, F"))
for name, x in FORMS.items():
    print("  %-28s %8.1f %8.1f %8.1f %8.1f %8.1f %8.1f %8.1f %8.1f %6.1f" % (name, log2(x[0]) + SECOND, log2(sum(x[1])) + SECOND, x[2], *WORK[name], *work(name, PROOFS, SLOW)[:2]))
check("814 attempts for each signature raise no F by 0.1 bit", all(work(n, PROOFS, SLOW)[1] - WORK[n][1] < 0.1 for n in FORMS))
inner_calls = lambda proofs: add(LISTS + 3 + SH12[0], proofs + 2 + add(IN12, 2 + 14), CHECKS + MD, proofs + EACH + add(MD, 14))
CH = inner_calls(PROOFS)
show("two layers: honest calls of the inner hash at 2^51 and 2^64 aggregates", CH, inner_calls(64))
LIST = {U: add(SIGNS + SIGN, CHECKS + U + VERIFY) for U in (10, log2(16128))}
show("a plain list: honest work at 1,024 and 16,128 keys", *LIST.values())
show("signing: at the mean; at 814 attempts; 2^64 signatures under each of 16,128 keys", SIGNS + SIGN, SIGNS + SLOW, SIGNS + log2(16128) + SIGN)

print("6. The part of each bound that honest work sets")


def layered(q, d, qc, kappa, digest, rounds=2 ** 10, positions=2 ** 30):
    """Lemma 9 of proofs/aggregate.md, at the best of a grid of pairs (a, b), each of which gives a valid bound."""
    e2 = 2.0 ** -digest
    l1, nu1 = 2 * e2 + 2.0 ** -512, positions + rounds + 1
    l2 = l1 + 2 * e2
    amp = lambda k: sqrt(2 * d * q * ((sqrt(k) + sqrt((q + qc) * 2.0 ** -512)) ** 2 + l2 * (q / 2 + qc))) + q * (sqrt(l2) + pi * sqrt(e2))
    y = sqrt(qc * (qc * l1 + nu1 * q * e2)) + sqrt(e2 * qc * q) + sqrt(e2) * qc / sqrt(2)
    k, best = 2.0 ** -kappa, None
    for u in range(-30, 31):
        for v in range(-30, 11):
            a, b = 2.0 ** (u / 2), 2.0 ** (v / 2)
            f = 1 + a + b
            psi = (f + b) * amp(k) + a * amp(0) + f * sqrt(e2 * qc * q) + sqrt(f * (1 + b) * qc * k / a + f * f * y * y / b)
            best = psi if best is None else min(best, psi)
    return 2 * log2(best)


def per_key(name, model, f, proofs):
    lwe, two = FORMS[name][10], name in ("two layers", "near category 3")
    terms = [f - UF[model]]
    if lwe:
        terms.append(1 + f - LWE[lwe][model != "gates"])
    if two:
        terms.append(log2(2 * e) + add(f, inner_calls(proofs)) - 218)   # one call of the inner hash for each gate
    return add(*terms)


def part(name, proofs, model="gates"):
    x, (f0, f, calls, cells) = FORMS[name], work(name, proofs)
    once = add(calls - x[8], 2 * calls - x[9] - 1, 2 * cells + log2(1.5) - 512) if model == "gates" else layered(0.0, 0.0, 2.0 ** calls, x[8], x[9])
    return once, per_key(name, model, f, proofs)


def room(name, proofs, model="gates"):
    once, each = part(name, proofs, model)
    return min(max(-50, U - 67) - add(once, U + each) for U in range(1, KEYS + 1))


def reach(name, model="gates"):
    """The most aggregates, in tenths of a bit, at which max(2^-50, U 2^-67) lies above the part for all U."""
    return max(a / 10 for a in range(400, 900) if room(name, a / 10, model) >= 0)


print("  %-28s %18s %18s %8s %8s %22s" % ("classical: once; each key", "2^51 aggregates", "2^64", "room", "reach", "F0, depths 2^40, 2^64"))
for name in FORMS:
    print("  %-28s %8.1f; %8.1f %8.1f; %8.1f %8.1f %8.1f %10.1f %10.1f" % (name, *part(name, PROOFS), *part(name, 64), room(name, PROOFS), reach(name),
          *[per_key(name, m, WORK[name][0], 0) for m in ("depth 2^40", "depth 2^64")]))
show("a plain list at 1,024 keys, for each key: gates; signing alone at the two depths", LIST[10] - UF["gates"], *[SIGNS + SIGN - UF[m] for m in ("depth 2^40", "depth 2^64")])
show("two layers: the first term for each aggregate; F at 2^64 aggregates", OUTER[0] - 142, work("two layers", 64)[1])
show("bits by which the mixed term lies under the term on rounds, least over the forms at 2^64 aggregates", min(x[9] - x[8] - work(n, 64)[2] for n, x in FORMS.items()))
show("bits by which the term of Lemma 1 lies under the forger's", 256 - 16 + KECCAK - (UF["gates"] - 2))
check("the allowance lies above the classical part at 2^51 aggregates, in each form", all(room(n, PROOFS) > 0 for n in FORMS))
check("control: it does so at 2^64 aggregates", all(room(n, 64) > 0 for n in FORMS), False)
print("  quantum attackers, provers counted apart, the record free against all problems")
for proofs in (PROOFS, 64):
    show("two layers, 2^%d aggregates: once; each key at depths 2^40 and 2^64" % proofs, part("two layers", proofs, "depth 2^64")[0], *[part("two layers", proofs, m)[1] for m in ("depth 2^40", "depth 2^64")])
check("the first term by Lemma 9 lies within 0.2 bit of the classical one, in each form", all(abs(part(n, a, "depth 2^64")[0] - part(n, a)[0]) < 0.2 for n in FORMS for a in (PROOFS, 64)))
show("least reach of the allowance over the forms: in gates; at depth 2^64", min(reach(n) for n in FORMS), min(max(a for a in range(40, 70) if room(n, a, "depth 2^64") >= 0) for n in FORMS))
print("  the same where the lattice term pays for the record (rates of Table 2 in proofs/aggregate-quantum.md), 2^26 calls on a first tree")
first = PROOFS + 26
show("no attacker: each key, at 2^32.2 gates a recorded call", add(WORK["two layers"][1], first + 32.2) - UF["depth 2^40"])
show("all layers used: each key, at 2^22.3 and 2^21.4 gates a stored call in 2^28.7 and 2^52.7 sub-layers", 22.3 + first + 28.7 - 191.8, 21.4 + first + 52.7 - 191.8)

print("7. The first term: gates at which it reaches 1 (as many classical calls as quantum ones, at 2^21 gates and depth 2^10)")
for cap in (40, 64):
    levels = []
    for qc in (log2(1692), WORK["two layers"][2], work("two layers", 64)[2]):
        low, high = 60.0, 200.0
        while high - low > 0.005:
            mid = (low + high) / 2
            q = 2.0 ** (mid - 21)
            low, high = (mid, high) if layered(q, min(q, 2.0 ** (cap - 10)), q + 2.0 ** qc, 142, 256, 241, 167772157) < 0 else (low, mid)
        levels.append(low)
    show("depth 2^%d: one check; honest calls at 2^51 aggregates; at 2^64" % cap, *levels)
    check("they differ by under 0.05 bit", max(levels) - min(levels) < 0.05)

print("8. Lean's count by bits, against an attacker that pays 2^18 gates for the last block: words; bits lost at the exact and the rounded count")
# Planted.steps in lean/Aggregate/Counted/Statement, where a draw costs the v bits of a value and the log 2^4 a bit. The rounded counts
# take 2^5 v for a call and 2^7 for a bit. A word has a code of 66 bits (lean/Cost/Statement/Machine.lean), and key, chaining value
# and tags take under 17 words. The words are those that a check hashes, and the attacker's own block is added.
steps = lambda bits, v: v + 16 * (v + 3) + 2 ** 8 + (4 * 16 + 8) * bits
for text, words, v in (("round 0 of the whole form at category 3, 1,024 signers", 1 + 16 + 1 + 8 + 8 * 1024 + 4096 * 82 // 64 + 4 + 6, 2 ** 14),
                       ("the same at 1,014 signers, with a rounded digest", 1 + 16 + 1 + 8 + 8 * 1014 + 4096 * 30 // 64 + 4 + 6, 2 ** 14),
                       ("round 0 near category 3", 8 + 1 + 31 + 4 * (20 + 19 + 6) + 4 + 16 + 27 + 2064 + 1 + 6, 2 ** 14),
                       ("the digest of 1,024 keys", 244 * 1024, 2 ** 14), ("the salt of 16,128 keys", 8 * 16128, 2 ** 13)):
    bits = 66 * (words + 17)
    show(text, words, log2(1 + steps(bits, v) / 2 ** 18), log2(1 + (32 * v + 128 * bits) / 2 ** 18))
check("it meets Lean's example: a call of 1,500 bits takes under 1.5 * 2^18 steps", steps(1500, 2 ** 14) < 3 * 2 ** 17)
check("control: so does a call of 1,700 bits", steps(1700, 2 ** 14) < 3 * 2 ** 17, False)

print("9. The inner player as a circuit, with oracles, record and planted streams served by its challenger")
pick = add(KEYS + log2(3 * 256), 1 + expand)                     # a seed among 2^28, and its key made again
rows = log2(3 * 64 * (63 * 2 ** 26 * 64 + 4 * (104 * 2 ** 23 * 63 + 50 * 2 ** 22 * 358 + 256 * 2 ** 22 * 128)))   # opened rows, by selection
parse = log2(9656 * 46 * 9 * 3)                                  # closing the gaps of one stream
show("all signatures, at 814 attempts with seed and key", SIGNS + add(SLOW, pick))
CIRCUIT = {}
for name, shards, nonces in (("two layers", 2, NONCE12), ("near category 3", 0, NONCE10)):
    tv, (outer, inner), setup, proof = FORMS[name][:4]
    one = add(log2(4 * (outer + inner)) + SECOND, setup, rows, 14 + add(VERIFY, parse), proof[0] + 2 + 6 + 9, shards + nonces + 2 + 8 + INNER, EACH + INNER_CHECK)
    CIRCUIT[name] = lambda proofs, one=one, tv=tv, setup=setup: add(SIGNS + add(SLOW, pick), LISTS + add(setup, 14 + parse), CHECKS + log2(tv) + SECOND, proofs + one, 102, LISTS + 30)
    show("%s: one aggregate; all fixed work at 2^50 aggregates" % name, one, CIRCUIT[name](50))
check("fixed work is under 2^109.3 and new calls of the inner hash are under 2^85", max(f(50) for f in CIRCUIT.values()) < 109.3 and CH < 85)
check("control: it is under 2^109.4 at 2^51 aggregates", CIRCUIT["two layers"](51) < 109.4, False)
show("chance that a loop passes its cap: signatures at 814 attempts; one search at 256 times its mean", SIGNS - 256, -256 * log2(e))
slow = add(WORK["two layers"][1], PROOFS + 2 + NONCE12 + 8 + INNER) - WORK["two layers"][1]
check("searches under the inner hash at 256 times their mean raise F of two layers by under 0.02 bit", slow < 0.02)
for name, draws, stream in (("module", 9656, 906), ("ring", 8600, 807)):
    lean = log2(2 * (draws * (2 * 46 + 10) + stream) + 12 * 46 * 12)   # compare at 2 gates a bit, count at 10 a draw, undo; select
    show("a read of a planted block by the player, %s: gates; over 2^18.0; half of it over 2^17.2" % name, lean, lean - 18.0, lean - 1 - KECCAK)

print("10. Two layers at the cap 2^96 on depth: the forger's fixed work, for each key, at 2^51 and 2^62 aggregates")
CHALLENGES = log2(comb(256, 49)) + 49
fixed = [work("two layers", a)[1] for a in (PROOFS, 62)]
search = lambda f, cap, gates, depth: 2 + (f - gates) + min(f - gates, cap - depth) - CHALLENGES   # 4 Q D over the challenges
show("as classical gates, at the price with a quantum sieve and with the record free against all problems", *[f - UF["depth 2^40"] for f in fixed])
show("as quantum calls in series, at 2^21 gates and depth 2^10 (the linear rule)", *[search(f, 96, 21, 10) for f in fixed])
show("the same at 2^18.0 gates and depth 126", *[search(f, 96, 18.02, log2(126)) for f in fixed])
show("the least cap at which these two pass 2^-67, at 2^51 aggregates",
     *[min(c for c in range(40, 97) if search(fixed[0], c, *p) > -67) for p in ((21, 10), (18.02, log2(126)))])
check("as classical gates it lies under 2^-67", max(fixed) - UF["depth 2^40"] < -67)
check("control: so it does as quantum calls", search(fixed[0], 96, 21, 10) < -67, False)
print("all checks hold" if good else "a check FAILED")
