"""The figures of proofs/counted-premises.md, sections 2 to 4: look-ups, second copies, classical reads, reading on, false digests.

Run: python3 counted-premises.py
"""
from math import ceil, log2

print("# Lemma 1: factor 2a + 12 on own steps t, with a = log2 t + 2")
for t in (104, 110, 124, 129, 142, 155, 163):
    print("t = 2^%d: factor %d, %.2f bits" % (t, 2 * (t + 2) + 12, log2(2 * (t + 2) + 12)))
print("largest log2 t with a factor of at most 2^9:", max(t for t in range(1, 400) if 2 * (t + 2) + 12 <= 512))

print("# Lemma 3: g // 1088 + 6 less the work for one changed cell over its count 2k + w")
def second(g, k, w, pad):
    return 2 * (2 * k + w) + g * ((k - 1) // 1088 + 1 + pad) + k + 2 * 640 + w
def slack(g, w, pads):
    return min(g // 1088 + 6 - second(g, k, w, 1 if pads and k >= 1083 else 0) / (2 * k + w) for k in list(range(1, 2300)) + [4352, 8704, 32768])
worst = lambda top: [1088 * j + 1087 for j in range(0, top // 1088)] + [top]
print("least slack, slots of 1,089 bits, g <= 2^20: %.3f" % min(slack(g, 1089, False) for g in worst(2**20)))
print("with one more permutation from 1,083 bits on, g <= 2^18: %.3f" % min(slack(g, 1089, True) for g in worst(2**18)))
print("control, slots of 64 bits (must be negative): %.1f" % slack(2**13, 64, False))

print("# Lemma 4: the end of a query of G in majority and helped Moulin (Counted/Kept, ends at kind 3), g = 148,000, one block read")
g, key, cell = 148000, 25504, 1091
def end(a, k):
    by_digest = (1731 + 2 * a) * a + g   # the read and the one permutation that the statement sets apart for the digest
    rest = 19290 + 7 * key.bit_length() + (525 + 3 * a) * a + 2 * g + g * ((k + 899) // 1088)
    return rest + by_digest, rest + 18 * (2 * key + cell)
print("a = 116: one pass %d units, with a walk on the whole key %d" % end(116, 2))
print("least a at which the walk fits two passes:", min(a for a in range(1, 200) if all(end(b, 2)[1] <= 2 * end(b, 2)[0] for b in range(a, 200))))
print("least a at which two steps of 72 gates fit 4a gates:", ceil(2 * 72 / 4))

print("# Lemma 5: log2(19) = %.2f" % log2(19))

print("# Lemma 6: needs 1, 2, 4, ... over the permutations paid, forward only and with the steps back")
top = lambda p: 2**ceil(log2(p))
print("largest ratios up to 2^20 blocks: %.5f and %.5f" % (max((2 * top(p) - 1) / p for p in range(1, 2**20 + 1)), max((3 * top(p) - 1) / (2 * p) for p in range(1, 2**20 + 1))))

print("# Lemma 8: a false digest of 640 bits, an upkeep under 2^125 bits, 1,089 bits or more for each write")
keys = 125 - log2(1089)
for lq, ld in ((180, 180), (180, 32), (128, 128)):
    e = keys - 640
    print("Q = n = 2^%d, D = 2^%d: 2^%.1f" % (lq, ld, 2 * log2(2 * 2.0**((ld + lq + e + 600) / 2) + 2.0**((lq + e + 600) / 2)) - 600))
print("control, digests of 448 bits at Q = D = 2^180 (must be positive): 2^%.1f" % (2 + 360 + keys - 448))
