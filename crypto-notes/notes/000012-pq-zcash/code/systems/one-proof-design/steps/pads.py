#!/usr/bin/env python3
"""pads.py DIR: the side conditions under which the block proof's masks hide, on the registry's files. They are mzOK, rpOK,
runOK and the test of leaves in lean/shared/recursive-ledger/TowerZeroKnowledge/NodeSideConditions.lean, and cenB in
PadCensusTest.lean. Mutants of the program show that each part of cenB can fail."""
import os, re, subprocess, sys
from array import array
from program import Program
from registry import HERE
lg = lambda n: (n - 1).bit_length()


def graph(path):
    d = array('I', open(path, 'rb').read())
    p, nodes = 5 + 2 * d[3], []
    for _ in range(2):
        p += 1 + 5 * d[p]
    for _ in range(d[4]):
        nodes.append(tuple(d[p:p + 4]))
        n, p = d[p + 4], p + 5
        for _ in range(n):
            p += 2 + 5 * d[p + 1]
    return d[:5], list(zip(d[5:5 + 2 * d[3]:2], d[6:6 + 2 * d[3]:2])), nodes


def census(P, head, nodes):
    """cenB; the advice (mask words, roles, products) is read off the file"""
    s0, nx = P.pad[3], P.pad[1]
    word = lambda f: P.form(f)[0][0]
    slot = {i: nx + x for t, i, j, x in nodes if t == 0}
    role = {word(P.X[s]): 3 + i for i, s in slot.items()}
    prod = {word(P.X[nx + x]): (word(P.X[slot[i]]), word(P.X[slot[j]])) for t, i, j, x in nodes if t == 2}
    role[word(P.A[s0])], role[word(P.B[s0])] = 1, 2
    prod[word(P.Cf[s0])] = word(P.A[s0]), word(P.B[s0])
    hint = lambda l: 20 <= l % 4096 < 52 and P.C <= l >> 21 and 2 * (l >> 21) + (l % 4096 - 20) // 16 < 2 * P.C + P.H
    mask = set(role) | set(prod)
    if not all(hint(P.loc[w]) for w in mask) or len({P.loc[w] for w in mask}) < len(mask):
        return 'a mask word lies in a call or shares its place'
    if len(role) != head[0] + 2 or P.form(0):
        return 'pads are not distinct'
    reads = {}
    for f in range(P.nform):
        t = P.form(f)
        m = [x for x in t if x[0] in mask]
        if m:
            reads[f] = m[0][0] if len(t) == 1 and t[0][1:] == (0, 1) else None
    for s in range(max(P.ns, P.nx)):
        r = [T[s] if s < len(T) else 0 for T in (P.A, P.B, P.Cf, P.X)]
        if any(f in reads and reads[f] is None for f in r):
            return 'a form reads a mask word with something else'
        a, b, c, x = (reads.get(f) for f in r)
        if (a, b, c) == (None,) * 3:
            if s == s0:
                return 'the free product is missing'
        elif None in (a, b, c) or a in prod or b in prod or prod.get(c) != (a, b) or not P.cls[0] <= s < P.ns \
                or (s != s0 and {role[a], role[b]} & {1, 2}):
            return 'a constraint on mask words is not a product'
        if s < nx and x is not None:
            return 'a claim reads a mask word'


os.chdir(sys.argv[1])
P, V = Program('block.pg'), Program('block.check')
head, repads, nodes = graph('block.pads')
level = re.search(r'level 0 R \d+ k (\d+) n 2\^([\d.]+).* pins (\d+).* q (\d+)', subprocess.run(
    [HERE + '/bin/step', 'f', 'block.fm'], capture_output=True, text=True, env={**os.environ, 'BITS': '1'}).stdout)
k, nU, kinds = int(level[1]), 4 * P.C + P.H + 5, [sum(n[0] == t for n in nodes) for t in range(6)]
print(f'calls {P.ncall}, sp {P.sp}, units {nU}, k {k}, n 2^{level[2]}, pins {level[3]}, queries {level[4]}')
print(f'pads {head[0]}, powers of pads {kinds[1]}, products of pads {kinds[2]}, re-pads {head[3]}, pads in the uniform row {head[1]}')
row = 68 + 3 * P.sp + 2 * lg(P.nu)
print(f'mzOK: mask block inside the code {256 * nU <= k}; 68 + 3 sp + 2 lg nu = {row} <= 192 {row <= 192}, equal to the pads used {row == head[1]}; '
      f'free product at slot {P.pad[3]} < 2^sp {P.pad[3] < 1 << P.sp}; residuals 12 + {head[3]} <= 2^{lg(12 + head[3])}')
first = head[0] - head[3] - P.nfac - 2   # the pad of the first value of a factor
print('rpOK: each re-pad is a product of earlier words', all(first <= a < head[0] - head[3] + i and first <= b < head[0] - head[3] + i for i, (a, b) in enumerate(repads)))
pairs = {(i, j) for t, i, j, x in nodes if t == 2}
print('leaves: each re-pad has its product of pads', all(p in pairs for p in repads))
nx = P.pad[1]
print('runOK', nx <= 1 << P.sp and P.voff + (1 << lg(P.nclm)) <= nx and all(P.fac[i + 1] + (1 << lg(P.fac[i + 2])) <= nx for i in range(0, 3 * P.nfac, 3)))
print('cenB: fault', census(P, head, nodes))
s0, free = P.pad[3], P.ns - 1
pad = P.X[nx]
for name, T, i, v in (('a pad in an empty slot', P.A, free, pad), ('a pad in a claim', P.X, P.voff, pad), ('another constraint reads ra', P.B, P.cls[0], P.A[s0]),
                      ('a product of other pads', P.A, P.A.index(P.X[nx + next(x for t, i, j, x in nodes if (t, i) == (0, repads[0][0]))]), P.X[nx + 1]),
                      ('one pad used twice', P.X, nx + 1, pad), ('a pad under a view', P.atom, 3 * P.ent[2 * P.fo[pad]] + 1, next(i for i in range(P.nphi) if P.phi[2 * i + 1])),
                      ('a pad in a call', P.loc, P.form(pad)[0][0], 2)):
    old, T[i] = T[i], v
    print(f'mutant, {name}: {census(P, head, nodes)}')
    T[i] = old
