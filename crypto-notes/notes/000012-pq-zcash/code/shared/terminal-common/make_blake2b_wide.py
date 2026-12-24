#!/usr/bin/env python3
"""Writes the assembly and the masks hm of blake2b_wide.h, for AVX-512 BLAKE2b compressions of sixteen blocks in parallel.

A function hashes two sets of eight blocks, one block per 64-bit lane. The states of the sets are in zmm0-15 and
zmm16-31. The eight functions cover eight block shapes. In each shape some message words differ from lane to lane,
some are equal in all lanes and the rest are zero; only some output words are wanted.

A round consists of four half steps, the first and second half of G on the columns (macro gC) and then on the
diagonals (gD). A half step has 28 operations, seven kinds on four columns; a 28-bit mask selects those that are
assembled. Additions of zero words, operations that no wanted output depends on, and operations at the start that
give the same result in all lanes are left out. The GX constructor computes that last group once, in scalar code,
under the masks hm.

Arguments: rdi and rsi the words by lane of the two sets (word m at 64 m), rdx a GX (state at 0, equal words at 128,
chaining value at 256), rcx and r8 the outputs. The including file defines h2_ (the first state), GI (the four state
indices of each G), SG2 (the message schedule) and r64 (rotation to the right).
"""

import os, re

SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]
COLUMNS = [(i, 4 + i, 8 + i, 12 + i) for i in range(4)]
DIAGONALS = [(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4) for i in range(4)]
span = lambda a, b: list(range(a, b + 1))
# name: words by lane, words equal in all lanes, output words
SHAPES = {
    'l': (span(0, 15), [], span(0, 3)),
    'n': ([0] + span(5, 12), [], span(0, 3)),
    's': ([9], span(0, 4) + [10, 11], [4]),
    't': ([9], span(0, 8) + span(10, 15), [4]),
    'g': ([0], span(5, 12), [3]),
    'm': ([5], span(0, 4), span(0, 7)),
    'x': ([0], span(1, 4) + span(9, 11), span(0, 7)),
    'k': ([0] + span(5, 12), span(1, 4), [4]),
}


def half_step(s):
    """The message words of half step s and its operations as (register written, register read or None)."""
    diagonal, second = s // 2 % 2, s % 2
    words = [SIGMA[s // 4 % 10][8 * diagonal + 2 * i + second] for i in range(4)]
    g = DIAGONALS if diagonal else COLUMNS
    a, b, c, d = range(4)
    # a += m, a += b, d ^= a, rotate d, c += d, b ^= c, rotate b
    kinds = [(a, None), (a, b), (d, a), (d, None), (c, d), (b, c), (b, None)]
    return words, [(q[to], None if source is None else q[source]) for to, source in kinds for q in g]


def masks(by_lane, equal, outputs):
    """For every half step, the mask of the operations to assemble and the mask of those done beforehand."""
    steps = [half_step(s) for s in range(48)]
    # backwards: an operation is live if a wanted output depends on the register that it writes
    needed, live = {r for o in outputs for r in (o, o + 8)}, set()
    for s in reversed(range(48)):
        words, operations = steps[s]
        for i in reversed(range(28)):
            to, source = operations[i]
            if to in needed and (i >= 4 or words[i] in by_lane + equal):
                live.add((s, i))
                needed.add(source)
    # forwards: an operation is done beforehand if its source and its target are still equal in all lanes and no
    # assembled operation has read the target. In the first half step, a += b also moves ahead of an assembled a += m.
    written, read, vector, scalar = set(), set(), [0] * 48, [0] * 48
    for s, (words, operations) in enumerate(steps):
        for i, (to, source) in enumerate(operations):
            if (s, i) not in live:
                continue
            same = words[i] in equal if i < 4 else source not in written
            if same and to not in read and (to not in written or s == 0 and i < 8):
                scalar[s] |= 1 << i
            else:
                vector[s] |= 1 << i
                written.add(to)
                read.add(source)
    assert not any(scalar[6:])
    return vector, scalar[:6]


def step_macro(name, g):
    """A half step: k the mask, p to s the message words, u and v the rotations."""
    pair = lambda i, op, x, y: f'gO \\k,{i},{op},{x},{y},{x + 16},{y + 16}'
    o = [f'.macro {name} k,p,q,r,s,u,v']
    o += [f'gA \\k,{i},\\{"pqrs"[i]},{a},{a + 16}' for i, (a, b, c, d) in enumerate(g)]
    o += [pair(4 + i, 'vpaddq', b, a) for i, (a, b, c, d) in enumerate(g)]
    o += [pair(8 + i, 'vpxorq', a, d) for i, (a, b, c, d) in enumerate(g)]
    o += [f'gR \\k,{12 + i},\\u,{d},{d + 16}' for i, (a, b, c, d) in enumerate(g)]
    o += [pair(16 + i, 'vpaddq', d, c) for i, (a, b, c, d) in enumerate(g)]
    o += [pair(20 + i, 'vpxorq', c, b) for i, (a, b, c, d) in enumerate(g)]
    o += [f'gR \\k,{24 + i},\\v,{b},{b + 16}' for i, (a, b, c, d) in enumerate(g)]
    return o + ['.endm']


# One operation on both sets, if bit i of k is set. gA adds word m, from memory by lane if bit m of VM is set, and
# otherwise broadcast from the GX. gO applies o, and gR rotates by n.
ADD = r'''.macro gA k,i,m,b,d
.if (\k>>\i)&1
.if (VM>>\m)&1
vpaddq 64*\m(%rdi),%zmm\b,%zmm\b
vpaddq 64*\m(%rsi),%zmm\d,%zmm\d
.else
vpaddq 128+8*\m(%rdx){1to8},%zmm\b,%zmm\b
vpaddq 128+8*\m(%rdx){1to8},%zmm\d,%zmm\d
.endif
.endif
.endm'''
OPERATE = r'''.macro gO k,i,o,a,b,c,d
.if (\k>>\i)&1
\o %zmm\a,%zmm\b,%zmm\b
\o %zmm\c,%zmm\d,%zmm\d
.endif
.endm'''
ROTATE = r'''.macro gR k,i,n,b,d
.if (\k>>\i)&1
vprorq $\n,%zmm\b,%zmm\b
vprorq $\n,%zmm\d,%zmm\d
.endif
.endm'''


def function(name, by_lane, outputs, vector):
    """Broadcasts the prepared state, runs the half steps, and stores h[w] ^ v[w] ^ v[w + 8] for each output word w."""
    o = ['.p2align 6', f'gx_{name}:endbr64', f'VM={sum(1 << w for w in by_lane)}']
    o += ['.irp i,' + ','.join(map(str, range(32))), 'vpbroadcastq 8*(\\i&15)(%rdx),%zmm\\i', '.endr']
    for s, mask in enumerate(vector):
        if mask:
            words = ','.join(map(str, half_step(s)[0]))
            o.append(f'{"gD" if s // 2 % 2 else "gC"} {mask},{words},{"16,63" if s % 2 else "32,24"}')
    for n, w in enumerate(outputs):
        for base, pointer in ((0, 'rcx'), (16, 'r8')):
            o.append(f'vpternlogq $0x96,{256 + 8 * w}(%rdx){{1to8}},%zmm{base + w + 8},%zmm{base + w}')
            o.append(f'vmovdqu64 %zmm{base + w},{64 * n}(%{pointer})')
    return o + ['ret']


M = {name: masks(*shape) for name, shape in SHAPES.items()}
parts = [m.split('\n') for m in (ADD, OPERATE, ROTATE)] + [step_macro('gC', COLUMNS), step_macro('gD', DIAGONALS)]
parts.append(['.pushsection .text'])
parts += [function(name, by_lane, outputs, M[name][0]) for name, (by_lane, _, outputs) in SHAPES.items()]
parts.append(['.popsection'])
table = ','.join('{%s}' % ','.join(map(str, scalar)) for _, scalar in M.values())
path = os.path.dirname(os.path.abspath(__file__)) + '/blake2b_wide.h'
head, n = re.subn(r'hm\[\]\[6\]=.*?}};', 'hm[][6]={%s};' % table, open(path).read().split('\nasm(\n')[0])
assert n == 1
strings = ''.join('"%s"\n' % ''.join(l.replace('\\', '\\\\') + '\\n' for l in part) for part in parts)
open(path, 'w').write(head + '\nasm(\n' + strings + ');\n')
