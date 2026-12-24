#!/usr/bin/env python3
"""What other generators would cost Graupel (security/generator.md, Other generators: the bits of an attempt, Table 4, counter mode, renewed seeds).

Run: python3 code/calc/security/generator-others.py   (numpy; seconds)
Bits are counted in specs/moulin-signing.md, sections 4.1, 5.1 and 5.2, and the rate is that of Graupel's test. Published timings are
cited with their places, and come from different machines. Graupel's own figure is the measured share of its inner products and look-ups
times the benchmark's row for a block. AES-192 on Graupel's engine is a count on a circuit that is not specified, by the rules of
generator-forms.py and the model of _generator_work.py, on over twice the limbs that the model was tested on. It is a rough least figure:
primes are 1 modulo the conductor alone, where transforms of length 240 ask for more, and the few bits that feed comparisons cost no more
than the others. The renewal of seeds is rough too, since no protocol for it is specified.
"""
import re
from fractions import Fraction
from itertools import count, islice
from math import ceil, log, log2, prod

from _generator_work import *

print("== bits")
nonce, noise, mask = (14 + 7 + 1) * 2816, 12 * 46 + 4 * 31, 2 * 44
attempt = nonce + noise + mask
bits, residues = attempt / RATE, 8 * 15360 / (7 * RATE)
print("an attempt takes %d bits for the nonce, %d for the noise and %d for two masks, %d in all" % (nonce, noise, mask, attempt))
print("at the rate %.4f a signature takes %.0f bits, or %.0f AES blocks; Graupel's takes %.0f residues" % (RATE, bits, bits / 128, residues))

print("== Table 4, seconds a signature, and times Graupel's")
ours = SHARE * ROW / (7 * RATE)
print("Graupel's inner products and look-ups: %.3f of %.1f s a block, so %.1f" % (SHARE, ROW, ours))
form = lambda x: "%.2f" % x if x < 1 else "%.0f" % x
for name, times in (
        ("AES-128, leveled BGV (2012/099: 245.1 s for 120 blocks in Table 1, 252 s in section 4.4)", [bits / 128 * t / 120 for t in (245.1, 252)]),
        ("AES-128, CKKS on a CPU (2025/074, section 6: 14.4 ms a block on 64 threads, which gain 20 to 30 times)", [bits / 128 * 0.0144 * k for k in (20, 30)]),
        ("AES-128, CKKS on a GPU (abstracts of 2025/1865, 0.994 ms a block, and 2026/1209, 238 kB a second)", [bits / 128 * 0.000994, bits / 8 / 238e3]),
        ("AES-128, TFHE (abstract of 2025/075: 32 s a block)", [bits / 128 * 32]),
        ("LWR in TFHE (2024/665, Table 1: 1,070 and 829 bits a second)", [bits / 1070, bits / 829]),
        ("ring-LWR by bootstrapping (2025/1637, Table 3: 1,839 s for 32,768 values of 64 bits), all bits used; one residue a value", [bits / 64 * 1839 / 32768, residues * 1839 / 32768]),
        ("  the same at 128 bits a value (1,857 s), all bits used", [bits / 128 * 1857 / 32768]),
        ("Rasta in CKKS (2025/074, Table 4: 18.5 ms for 351 bits on 64 threads)", [bits / 351 * 0.0185 * k for k in (20, 30)]),
        ("Transistor; FRAST (2025/282, Table 5: 65.10 and 20.66 bits a second)", [bits / 65.10, bits / 20.66])):
    print("%s: %s s; %s times" % (name, ", ".join(map(form, times)), ", ".join(form(t / ours) for t in times)))

print("== AES-192 in leveled BGV on Graupel's engine, one byte a slot (2012/099, sections 4.1 and 4.2: four levels a round)")
print(control())
narrow, wide = LEVEL - POWER + 1, LEVEL - POWER + 44                  # levels at plaintexts modulo 2, and modulo 2^44 for the 44-bit prime of the test
compare, lift, below = ceil(log2(46)), ceil(log2(2 * 44)), 4          # comparisons of 46 bits; the lift of a bit, of degree 2 44 - 1; nonce (2), coefficients, key
limbs = ceil((lift + below) * wide / SPECIAL)                          # the wide levels, on primes under 2^30
prime = lambda q: all(pow(a, q - 1, q) == 1 for a in (2, 3, 5, 7, 11, 13))


def cipher(chain, starts, s):
    """Calls for the bits of the nonce, which start below the levels that the comparisons take."""
    calls, call = [], lambda op, l, drop, wire, **k: dict(k, op=op, lvl=l - drop, drop=drop, part="block", sp=special(chain, starts, s, l, drop), **{"in": wire})
    wire, top = iter(range(10**6)), len(chain) - compare

    def sums(l, terms, n):  # seven images of each byte share their digits, and each sum of images under public factors takes one division
        for _ in range(16):
            w = str(next(wire))
            calls.extend(dict(call("shift", l, 0, w, key="k"), sp=special(chain, starts, s, l, 1)) for _ in range(7))
        calls.extend(call("mixsum", l, 1, ",".join("0" * terms)) for _ in range(n))

    for r in range(12):
        l = top - 4 * r
        for _ in range(16):  # the inverse of a byte: three automorphisms and four products
            calls += [call("apply", l - k, 0, str(next(wire)), key="k") for k in range(3)] + [call("mulsum", l - k, 1, "0*0", key="k") for k in (0, 1, 1, 2)]
        sums(l - 3, 32, 16)  # the affine map and the mixing of columns
    sums(top - 48, 8, 128)  # the bits of each byte
    lifts = [call("mulsum", top - 49 - k // 2 * limbs // (lift + below), 2, "0*0", key="k") for k in range(2 * lift)] * 128  # two products a level
    return calls, lifts


order = lambda m: next(d for d in range(1, 25) if pow(2, d, m) == 1)
parts = [(9, 6), (3, 2), (5, 4), (7, 6), (13, 12), (17, 16), (241, 240)]  # factors of 2^24 - 1 and their degrees
found = []
for pick in range(1, 128):
    ring = [x for i, x in enumerate(parts) if pick >> i & 1]
    m, n = prod(a for a, _ in ring), prod(b for _, b in ring)
    if m % 27 and order(m) == 24:                                      # slots of degree 24 hold a byte
        small = islice((log2(q) for q in count(1, 2 * m) if q > 2**narrow and prime(q)), compare + 1 + 4 * 12)
        chain = BITS[:6] + [(lift + below) * wide / limbs] * limbs + sorted(small, reverse=True)
        room = int((n * MODULUS / DEGREE - sum(chain)) / SPECIAL)
        words = sum(b if b < 240 else 2 * (4 + 3 + 5) + 1 for _, b in ring) / (8 + 4 + 6 + 10)  # dense axes, and two transforms of length 16 3 5 for 241
        found += [(n, m, words, chain, room)] if room > 1 else []
shapes = [(digits(x[3], s * SPECIAL + narrow - 16), s, *x) for x in found if x[0] == min(found)[0] for s in range(2, x[4] + 1)]
starts, s, n, m, words, chain, _ = min(shapes, key=lambda x: seconds(cipher(x[5], *x[:2])[0], lambda k: x[:2], x[4]))
t = [seconds(c, lambda k: (starts, s), words) * 24 / DEGREE * bits / 128 for c in cipher(chain, starts, s)]  # seconds and the n / 24 slots grow alike
size = lambda level, special: n * (sum(map(ceil, chain[:level])) + 30 * special) / 8
key, rounds, same = len(starts) * size(len(chain), s), 16 * sum(size(len(chain) - 4 * r, 0) for r in range(13)), seconds(above(18), SHAPE) / (7 * RATE)
print("levels of %.1f bits or more modulo 2, as the primes allow, and of %.1f bits modulo 2^44" % (narrow, wide))
print("the least ring that bears them: conductor %d, degree %d, %d slots, transforms %.1f times as dear a word; %d primes and %d special primes, %.0f bits" % (m, n, n // 24, words, len(chain), s, sum(chain) + s * SPECIAL))
print("eight switching keys of %.0f MB each; 13 round keys as 16 ciphertexts each, with one AES key a slot: %s" %
      (key / 1e6, ", ".join("%.0f GB for 2^%d keys" % (ceil(2**k / (n // 24)) * rounds / 1e9, k) for k in (10, 14, 24))))
print("cipher and bits: %.0f s, or %.0f times the %.1f s of Graupel's generator in the same model; the lift of the bits adds %.0f s" % (t[0], t[0] / same, same, t[1]))

print("== AES in counter mode inside the forgery game")
ratio = lambda blocks, keys, width=128: 2**(2 * blocks - keys - width - 1) / log(2)  # bits of N^q / (N (N - 1) ... ) over all keys, for N = 2^width and q = blocks / keys
for keys in (0, 2):
    exact = 2**keys * log2(prod(Fraction(2**20, 2**20 - i) for i in range(2**(11 - keys))))
    assert abs(ratio(11, keys, 20) / exact - 1) < 0.01 and abs(ratio(11, keys, 19) / exact - 1) > 0.5
    print("2^11 blocks of 20 bits under 2^%d keys: %.3f bits exactly and %.3f by the rule; control, the rule at 19 bits: %.3f, which is off as it must be" % (keys, exact, ratio(11, keys, 20), ratio(11, keys, 19)))
for name, blocks in (("2^60 attempts", 60 + log2(attempt / 128)), ("2^60 attempts, each in a block of four nonces of its own", 60 + log2((4 * nonce + noise + mask) / 128)),
                     ("all seven attempts of 2^64 blocks", 64 + log2(7 * attempt / 128))):
    keys = next(k for k in range(64) if ratio(blocks, k) < 1)
    print("%s: 2^%.1f AES blocks; one key costs 2^%.1f bits, 2^%d keys cost %.2f and 2^%d keys %.2f" % (name, blocks, log2(ratio(blocks, 0)), keys - 1, ratio(blocks, keys - 1), keys, ratio(blocks, keys)))

print("== renewed seeds, at 17 of 25")
each, uploader = map(float, re.search(r"17 of 25: each party sends ([\d.]+) MB, an uploader ([\d.]+) MB", (CODE / "calc/graupel/keygen.out").read_text()).groups())
rows = 3 * DEGREE * sum(map(ceil, BITS[:29])) / 8e6
for name, mb in (("an uploader, three seed rows (%.1f MB) and what each party sends in a key generation" % rows, rows + each), ("another party", each), ("a whole key generation at an uploader", uploader)):
    print("%s: %.1f MB, so %.1f kB a signature at 2^10 blocks a seed" % (name, mb, mb * 1e3 / (1024 * 7 * RATE)))
