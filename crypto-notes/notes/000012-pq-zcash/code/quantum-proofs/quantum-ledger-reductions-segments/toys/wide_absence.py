#!/usr/bin/env python3
# The absence proof of the wide format (Section S9), at full width: the leaves of an epoch tree, and the constraints
# that pick two neighbors and compare them with a nullifier. Words are integers, and + between bit strings is XOR.
import random
from itertools import product

HEAD, TAIL, LESS = 256, 16, 320
TOP = 2**(HEAD + TAIL) - 1
ones = lambda n: 2**n - 1

def nullifier(rng):
    return rng.getrandbits(HEAD + TAIL) & ~(1 << 271) | 1

def leaves(filed):
    "Leaf i holds n_2i, n_2i+1, n_2i+2, up to the first leaf that reaches the padding"
    n = [0] + sorted(filed) + [TOP, TOP]
    return [n[i:i + 3] for i in range(0, len(n) - 2, 2)] + ([[n[-2], TOP, TOP]] if len(n) % 2 == 0 else [])

def prefix_xor(z, width):
    "Bit i is the XOR of the bits of z below i"
    out = acc = 0
    for i in range(width):
        out |= acc << i
        acc ^= z >> i & 1
    return out

def less_holds(u, v, z):
    "The gadget Less: x = not (u + pre z), y = v + pre z, x y = z, and the bits of z have XOR 1"
    pre = prefix_xor(z, LESS)
    return (u ^ pre ^ ones(LESS)) & (v ^ pre) == z and bin(z).count('1') % 2 == 1

def less_product(u, v):
    "The only z that meets the product, found bit by bit"
    z = borrow = 0
    for i in range(LESS):
        bit = (u >> i & 1 ^ borrow ^ 1) & (v >> i & 1 ^ borrow)
        z |= bit << i
        borrow ^= bit
    return z

def accepts(leaf, nf, s, g):
    "The constraints of change 3, with selector s and the Gate's bit g; every product is computed"
    head = [x & ones(HEAD) for x in leaf]
    tail = [x >> HEAD for x in leaf]
    heads = [head[j] ^ (head[j] ^ head[j + 1]) * s for j in (0, 1)]
    y = tail[0] ^ tail[1] | (tail[1] ^ tail[2]) << TAIL
    z = y & ones(64) * g
    tails = [tail[0] ^ z & ones(TAIL), tail[1] ^ z >> TAIL & ones(TAIL)]
    lo, hi = (h | t << HEAD for h, t in zip(heads, tails))
    return less_holds(lo, nf, less_product(lo, nf)) and less_holds(nf, hi, less_product(nf, hi))

def provable(tree, nf, tied=True):
    return any(accepts(leaf, nf, s, g) for leaf in tree for s, g in product((0, 1), repeat=2) if s == g or not tied)

rng = random.Random(1)
pairs = [(rng.getrandbits(272), rng.getrandbits(272)) for _ in range(300)]
pairs += [(u, u ^ rng.getrandbits(rng.randrange(272))) for u, _ in pairs] + [(0, 0), (0, TOP), (TOP, 0), (TOP, TOP)]
print('Less agrees with <:', sum(less_holds(u, v, less_product(u, v)) == (u < v) for u, v in pairs), 'of', len(pairs))
print('Less with one bit of z flipped holds:',
      sum(less_holds(u, v, less_product(u, v) ^ 1 << rng.randrange(LESS)) for u, v in pairs), 'of', len(pairs))

absent = filed_ok = filed = forged = 0
for trial in range(120):
    F = {nullifier(rng) for _ in range(trial % 12)}
    if trial % 3 == 0:   # equal tails or equal heads, so that both parts decide comparisons
        F = {x & ones(HEAD) | 7 << HEAD for x in F}
    elif trial % 3 == 1:
        F = {x >> HEAD << HEAD | 5 for x in F}
    tree = leaves(F)
    near = [x + d for x in F for d in (-2, 2, -2**HEAD, 2**HEAD) if 0 < x + d < 2**271]
    fresh = [x for x in near + [1, 2**271 - 1, nullifier(rng)] if x not in F]
    assert all(provable(tree, x) for x in fresh)
    absent += len(fresh)
    filed += len(F)
    filed_ok += sum(provable(tree, x) for x in F)
    forged += sum(provable(tree, x, tied=False) for x in F)
print('absent nullifiers with an absence proof:', absent, 'of', absent)
print('recorded nullifiers with an absence proof:', filed_ok, 'of', filed)
print('control, without g = s: recorded nullifiers with an absence proof:', forged, 'of', filed, 'FAILS (wanted)' if forged else '')
