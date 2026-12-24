"""The terms of proofs/lasting-transfers.md, and the count of paths on a small case.

Run: python3 lasting_transfers_terms.py   (seconds)
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, log2

Q = 8380417
lg = lambda *bits: log2(sum(2.0 ** b for b in bits))


def check(text, ok):
    print("ok  " if ok else "FAIL", text)


paths = 32 + 32 + 1
per_link = lg(-250, log2(paths) - 256, -254)
check("for each link and call: 2^-250 + 65 2^-256 + samplers 2^-254 = 2^%.2f, printed 2^-248.9" % per_link, per_link <= -248.9)
noise = 256 * 11 * 256 + 512 * 12 * 256
check("samplers of a base run: %d values at 2^-276 = 2^%.1f, under 2^-254" % (noise, log2(noise) - 276), log2(noise) - 276 < -254)
check("triples of columns: 2^%.2f, printed 2^12.3" % log2(comb(32, 3)), log2(comb(32, 3)) <= 12.3)
check("two values fit: the largest C(g,2) 2^-(g-2) is 1.5", max(Fraction(comb(g, 2), 2 ** (g - 2)) for g in range(2, 33)) == Fraction(3, 2))
check("for each call: 2^-254 in each layer = 2^%.0f" % lg(-254, -254), lg(-254, -254) <= -253)
check("squares of calls: 2^-384 + 2^-508 under 2^-383.9", lg(-384, -508) <= -383.9)
check("nine rows hold %d bits" % (9 * 31), 9 * 31 >= 256)


def total(L, C, h, s): return lg(L + 8 - 220, L - 125, L + h - 248.9, C + log2(1.5) - s, C + 12.3 - 2 * s, h - 253, 2 * h - 383.9, 2 * L - 256)


for s in (128, 192, 256):
    print("sigma %d: 2^40 links, 2^60 calls, 2^128 hashes give 2^%.1f; a call sends %d bytes more than at 128" % (s, total(40, 60, 128, s), (s - 128) * (31 + 257) // 8))
print("control: one outcome for each check gives 2^%.1f for the keys, against 2^%.1f; in all 2^%.1f and 2^%.1f at sigma 128 and 192" % (60 + 128 - 256, 40 + log2(paths) + 128 - 256, lg(total(40, 60, 128, 128), -68), lg(total(40, 60, 128, 192), -68)))
print("terms of MLWE at 2^40 links: %.0f bits" % (40 + log2(512)))
for n in (6, 9):
    print("a key of %d coordinates: a guess holds with 2^-%.2f; its root 2^-%.2f; largest coordinate %d, below q: %s" % (n, n * log2(256 * 256 * 127), n * log2(256 * 256 * 127) / 2, 255 + 255 * 256 + 126 * 65536, 255 + 255 * 256 + 126 * 65536 < Q))
print("check with s = 7: m q^-7 = 2^%.1f at 18 trees, 2^%.1f at 45; C(27 n, 2) q^-7 = 2^%.1f at n = 24" % (log2(18) - 7 * log2(Q), log2(45) - 7 * log2(Q), log2(comb(27 * 24, 2)) - 7 * log2(Q)))


base = 2680874 + 48 * 910 + 1228896
call = lambda l, s: (31 * (l + s + 128) + 257 * s) // 8
print("set-up: base %d bytes (control: the specification's counts), trees %d, turning call %d, in all %.2f MB; leaves at an end %.2f MB" % (base, 2 * 32 * 640, call(256, 128) + 32, (base + 2 * 32 * 640 + call(256, 128) + 32 + 64) / 1e6, (256 + 255) * 32 * 32 / 1e6))
print("by role: a sends %.2f MB, b %.2f MB; rounds: values 1, base 8, seed, answer and trees 3, in all %d; fixed part of a call %d bytes; leaves of a tree %d bytes" % ((2680874 + 48 * 910 + 32 * 640 + 64) / 1e6, (1228896 + 32 * 640 + call(256, 128) + 32) / 1e6, 1 + 8 + 3, call(0, 128) + 32, 256 * 32))
check("control: the answer at sigma 128 has the specification's 4112 bytes", 257 * 128 // 8 == 4112)


def best(m, v, n):
    """The most keys that one final guess wins over all paths: m digits of v values, n tests on any set of one digit, then tests that fix a digit. It gives the count of winning keys, so the factor on v^-m."""
    @lru_cache(None)
    def go(sizes, left):
        out = 1
        for i, k in enumerate(sizes):
            if k > 1:
                cut = lambda j: tuple(sorted(sizes[:i] + (j,) + sizes[i + 1:]))
                out = max(out, 1 + go(cut(1), left))
                if left:
                    out = max(out, max(1 + go(cut(j), left - 1) for j in range(1, k)))
        return out
    return go((v,) * m, n)


for m, v, n in ((2, 4, 2), (3, 4, 3), (3, 8, 3), (3, 8, 6)):
    check("paths: %d digits of %d values, %d tests on sets: best factor %d, bound %d" % (m, v, n, best(m, v, n), n + m + 1), best(m, v, n) <= n + m + 1)
check("control: the bound without the tests on sets fails", best(3, 8, 3) > 3 + 1)
