#!/usr/bin/env python3
# A toy of the OT extension's trees and hashes, with and without tweaks: 32 trees of depth 8 on seeds of 32 bytes.
# Run: python3 tree_tweaks.py   (standard library, about a minute)
import hashlib, math, random

DEPTH, LEAVES, TREES = 8, 256, 32
rnd = random.Random(1)
seed = lambda n=32: rnd.randbytes(n)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
name = lambda tweak, n=32: hashlib.shake_256(b'name' + repr(tweak).encode()).digest(n)

def H(mode, use, tweak, x, n):
    """plain: no tweak; added: the tweak is XORed into the value; keyed: the tweak is hashed with the value"""
    if mode == 'added': x = xor(x, name(tweak, len(x)))
    return hashlib.shake_256(use + (repr(tweak).encode() if mode == 'keyed' else b'') + x).digest(n)

def children(mode, tree, level, index, node):
    out = H(mode, b'node', (tree, level, index), node, 2 * len(node))
    return out[:len(node)], out[len(node):]

def grow(mode, tree, pairs):
    """level 1 is the first transfer's pair; each later level sends its two sums under a transfer's pair"""
    level, words = list(pairs[0]), []
    for l in range(1, DEPTH):
        level = [c for i, s in enumerate(level) for c in children(mode, tree, l, i, s)]
        sums = []
        for side in (0, 1):
            acc = int.from_bytes(pairs[l][side], 'little')
            for s in level[side::2]: acc ^= int.from_bytes(s, 'little')
            sums.append(acc.to_bytes(len(level[0]), 'little'))
        words.append(sums)
    return level, words

def puncture(mode, tree, words, hole, got):
    """got[l] is the transfer's seed on the side that the path does not take; it gives every level, None on the path"""
    bit = lambda l: (hole >> (DEPTH - 1 - l)) & 1
    level = [None, None]; level[1 - bit(0)] = got[0]; levels = [level]
    for l in range(1, DEPTH):
        nxt = [c for i, s in enumerate(level) for c in (children(mode, tree, l, i, s) if s else (None, None))]
        side = 1 - bit(l); acc = xor(words[l - 1][side], got[l])
        for s in nxt[side::2]:
            if s: acc = xor(acc, s)
        nxt[2 * (hole >> (DEPTH - l)) + side] = acc
        level = nxt; levels.append(level)
    return levels

def stretch(mode, tree, x, leaf, bits):
    return int.from_bytes(H(mode, b'leaf', (tree, x), leaf, bits // 8), 'little')

def rows(mode, tree, leaves, bits, delta=0):
    """the sum of all known leaves' streams, and the eight sums over x with bit i of x XOR delta set"""
    u, v = 0, [0] * 8
    for x, leaf in enumerate(leaves):
        if leaf is None: continue
        g = stretch(mode, tree, x, leaf, bits); u ^= g
        for i in range(8):
            if ((x ^ delta) >> i) & 1: v[i] ^= g
    return u, v

def column(v, j):
    return bytes(sum(((v[b][i] >> j) & 1) << i for i in range(8)) for b in range(TREES))

def extension(node, leaf, base, bits):
    """the partner grows the trees on the seeds base; the honest party punctures them at its key"""
    delta = seed(); V, W, us = [], [], []
    for b in range(TREES):
        leaves, words = grow(node, b, base[b])
        got = [base[b][l][1 - ((delta[b] >> (DEPTH - 1 - l)) & 1)] for l in range(DEPTH)]
        u, v = rows(leaf, b, leaves, bits); us.append(u); V.append(v)
        W.append(rows(leaf, b, puncture(node, b, words, delta[b], got)[-1], bits, delta[b])[1])
    r = us[0]
    for b in range(TREES):
        for i in range(8):
            if (delta[b] >> i) & 1: W[b][i] ^= us[b] ^ r
            assert W[b][i] == V[b][i] ^ (r if (delta[b] >> i) & 1 else 0)  # every row is true, so any check passes
    return delta, r, [column(V, j) for j in range(bits)], [column(W, j) for j in range(bits)]

def mul(a, b):
    p = 0
    for t in range(17):
        if (b >> t) & 1: p ^= a << t
    for t in range(32, 16, -1):
        if (p >> t) & 1: p ^= ((1 << 17) | (1 << 3) | 1) << (t - 17)
    return p

def inv(a):
    r, e = 1, (1 << 17) - 2
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r

pad = lambda mode, j, s: int.from_bytes(H(mode, b'out', j, s, 3), 'little') & 0x1ffff

def products(mode, delta, t, q, n):
    """the honest sender's corrections for n symbols, then what the partner reads from them: the count of true symbols"""
    b = [rnd.randrange(1, 1 << 17) for _ in range(n)]
    corr = [pad(mode, j, q[j]) ^ pad(mode, j, xor(q[j], delta)) ^ mul(b[j // 17], 1 << (j % 17)) for j in range(17 * n)]
    point = lambda j: xor(t[j], name(j)) if mode == 'added' else t[j]
    rest = [corr[j] ^ pad(mode, j, t[j]) for j in range(17 * n)]  # the hidden pad plus the symbol times x^(j mod 17)
    read, pads = {}, {}
    for _ in range(4):
        for e in range(n):
            js = range(17 * e, 17 * e + 17); seen = {}
            for j in js:
                if e in read: break
                if point(j) in pads: read[e] = mul(rest[j] ^ pads[point(j)], inv(1 << (j % 17)))
                elif point(j) in seen:
                    k = seen[point(j)]; read[e] = mul(rest[j] ^ rest[k], inv((1 << (j % 17)) ^ (1 << (k % 17))))
                seen[point(j)] = j
            if e in read:
                for j in js: pads[point(j)] = rest[j] ^ mul(read[e], 1 << (j % 17))
    return sum(read.get(e) == b[e] for e in range(n))

print('1. One root for all 32 trees, products on 300 symbols')
one = [(seed(), seed()) for _ in range(DEPTH)]
for node, leaf, out in [('plain', 'plain', 'plain'), ('plain', 'plain', 'keyed'), ('plain', 'keyed', 'plain'), ('keyed', 'keyed', 'keyed')]:
    delta, r, t, q = extension(node, leaf, [one] * TREES, 5120)
    print(f'   nodes {node}, leaves {leaf}, outputs {out}: {len(set(t))} distinct strings, {products(out, delta, t, q, 300)} symbols read')

def search(diff, j, k):
    """seeds for each tree, with keyed nodes and leaves, such that strings j and k differ by diff"""
    base, calls = [], 0
    for b in range(TREES):
        pairs = [(seed(), seed()) for _ in range(DEPTH)]
        while True:
            pairs[0] = (seed(), seed()); calls += LEAVES - 2 + LEAVES
            v = rows('keyed', b, grow('keyed', b, pairs)[0], 24)[1]
            if sum((((v[i] >> j) ^ (v[i] >> k)) & 1) << i for i in range(8)) == diff[b]: break
        base.append(list(pairs))
    return base, calls

print('2. A search for seeds that bring transfers 0 and 8 to one point')
J, K = 0, 8
equal, calls = search(bytes(32), J, K)
moved, calls2 = search(xor(name(J), name(K)), J, K)
print(f'   hash calls: 2^{math.log2(calls):.1f} and 2^{math.log2(calls2):.1f}')
for out, base in [('plain', equal), ('added', moved), ('keyed', equal)]:
    wins = 0
    for _ in range(20):
        delta, r, t, q = extension('keyed', 'keyed', base, 24)
        wins += products(out, delta, t, q, 1)
    print(f'   a product, outputs {out}: the symbol read in {wins} of 20 runs')

def two_trees(out, node, base):
    """the honest party grows two trees on transfers 0 to 15; the partner punctures both and seeks the first one's missing leaf"""
    delta, r, t, q = extension('keyed', 'keyed', base, 24)
    o = lambda j, s: H(out, b'out', j, s, 32)
    holes = (0b00110101, 0b01011010)  # one side at level 1, then left in the first tree and right in the second
    views, truth = [], None
    for tree, hole in enumerate(holes):
        pairs, got = [], []
        for l in range(DEPTH):
            j = DEPTH * tree + l; pair = [o(j, q[j]), o(j, xor(q[j], delta))]
            want = 1 - ((hole >> (DEPTH - 1 - l)) & 1)
            if ((r >> j) & 1) != want: pair.reverse()  # the partner's flip turns its random choice
            assert pair[want] == o(j, t[j])
            pairs.append(pair); got.append(o(j, t[j]))
        leaves, words = grow(node, tree, pairs)
        views.append(puncture(node, tree, words, hole, got))
        if tree == 0: truth = leaves[hole]
    s = views[1][1][0]  # the left child at level 2, which the second tree shows
    for l in range(2, DEPTH):
        s = children(node, 0, l, holes[0] >> (DEPTH - l), s)[(holes[0] >> (DEPTH - 1 - l)) & 1]
    return s == truth

for out, node, base in [('plain', 'plain', equal), ('added', 'plain', moved), ('keyed', 'plain', equal), ('plain', 'keyed', equal)]:
    print(f'   two trees on these transfers, outputs {out}, nodes {node}: the missing leaf found in {sum(two_trees(out, node, base) for _ in range(20))} of 20 runs')

print('3. One query against many trees: nodes of 3 bytes, 600 trees, 2^16 queries')
for mode in ('plain', 'keyed'):
    known, places = {}, []
    for tree in range(600):
        pairs = [(seed(3), seed(3)) for _ in range(DEPTH)]; hole = rnd.randrange(LEAVES)
        leaves, words = grow(mode, tree, pairs)
        levels = puncture(mode, tree, words, hole, [pairs[l][1 - ((hole >> (DEPTH - 1 - l)) & 1)] for l in range(DEPTH)])
        for l in range(1, DEPTH):
            side = 1 - ((hole >> (DEPTH - 1 - l)) & 1); i = hole >> (DEPTH - l)
            known.setdefault((side, levels[l][2 * i + side]), []).append((tree, l, i, hole, leaves[hole])); places.append((tree, l, i))
    found = set()
    for _ in range(1 << 16):
        guess = seed(3); kids = children(mode, *rnd.choice(places), guess)
        for side in (0, 1):
            for tree, l, i, hole, leaf in known.get((side, kids[side]), []):
                s = guess
                for m in range(l, DEPTH): s = children(mode, tree, m, hole >> (DEPTH - m), s)[(hole >> (DEPTH - 1 - m)) & 1]
                if s == leaf: found.add(tree)
    mean = (1 << 16) * (len(places) if mode == 'plain' else 1) / 2 ** 24
    print(f'   nodes {mode}: {len(found)} missing leaves found, {mean:.3f} expected')

print('4. Hidden inner nodes that one query meets with no tweak on nodes')
nodes = (32 + 45) * (DEPTH - 1)
print(f'   for each ordered pair and session: {nodes}')
for T in (2, 3, 17):
    print(f'   2^64 sessions, one honest signer of {T}: {256 - 64 - math.log2(nodes * (T - 1)):.1f} bits left of 256')
