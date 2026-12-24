#!/usr/bin/env python3
# python3 calc/security/ladder-rows.py   (from code/)
# Core losses at an advantage of 2^-128 and residual terms at 2^128 hash queries, for rows of Table 2 in security/ladder.md.
# Each formula follows the theorem of the proof file that its line names. Terms too small to move a digit may be dropped or rounded up. Some lines give one part of a bound, or leave out what their name or Table 2 says is not counted.
# ladder-rows-stock.py, ladder-rows-hidden.py and ladder-rows-local.py print the other cells.
from math import exp, log, log2, pi

q, Q = 8380417, 2.0**128
two = lambda x: 2.0**x
loss = lambda f, bits=128: bits + log2(f(two(-bits)))
show = lambda name, *xs: print(name + ": " + ", ".join("%.2f" % x for x in xs))

def graupel(core=0, rows=0, seed=0, small=1):
    y = small * two(-199) + two(0.0001) / 0.9924 * core
    z = rows + 60 * seed + small * (Q * (two(-256) + two(-316)) + Q * Q * two(-513)) + two(0.115) * y ** (449 / 450) + small * two(-136.7)
    return small * (two(-130.9) + Q * Q * two(-511)) + (exp(two(-5.42)) * z) ** (1 - 1 / 4096)
show("control, graupel.md prints 0.48, 1.68, 5.97 and -127.7", loss(lambda a: graupel(a, small=0)), loss(lambda a: graupel(two(1.21) * a, small=0)), loss(lambda a: graupel(seed=a, small=0)), log2(graupel()))

rime = lambda a, s: exp(s) * (two(0.58) * a ** (1 - 1 / 4080)) ** (1 - two(-14))
show("control, rime.md: 0.63 and 2.1", loss(lambda a: rime(a, 0.01)), loss(lambda a: rime(2.69 * a, 0.01)))
show("gyre-helped.md at 25 parties: encapsulations per key, residual term, the same on the specification's inputs", log2(2 * 25 ** 2), log2(Q / q ** 11 + 4 * Q * two(-256) + 25 * two(128 - 257)), log2(Q / q ** 11 + 28 * Q * two(-256) + 25 * two(128 - 257)))
ripple = lambda bits: 0.274 / log(2) + min(0.51 * two(64 - 81) * a / log(2) + bits / a for a in range(2, 20000)) + 0.016 / log(2) + bits * two(-14)
show("glaze.md: loss at 2^-192 (control: 0.5) and 2^-128; residual with proofs at 191.9 and at 228 bits", ripple(192), ripple(128), log2(Q * two(-191.9) + two(64 - 129.7)), log2(Q * two(-228) + two(64 - 129.7)))

def on_bytes(keys, cts, msgs):
    bar = 2 * Q + two(43) * two(msgs)
    return log2(two(keys - 133) + two(cts + 20) * (two(-174) + two(cts + 20 - 255)) + 5 * bar * two(-256) + 8 * bar * bar * two(-512))
show("moulin-majority.md, plain form on bytes: one key, 2^23 keys", on_bytes(0, 39, 73), on_bytes(23, 39, 73))

# A sum of cosines of 2 pi b over n samples whose real errors have the deviation s, against uniform real values.
fractions = lambda s, n: log2((n / pi) ** 0.5 * exp(-2 * pi * pi * s * s))
show("rime-wider.md, section 5.4, a test on fractions at deviations 1.40, 1.475, 1.64, 1.748 (1,536 values) and 0.663, 0.9, 2.03 (2,048 values)", *(fractions(s, 1536) for s in (1.40, 1.475, 1.64, 1.748)), *(fractions(s, 2048) for s in (0.663, 0.9, 2.03)))
