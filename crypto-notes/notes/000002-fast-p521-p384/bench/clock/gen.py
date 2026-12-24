#!/usr/bin/env python3
"""Writes streams.S and streams.h: loops of independent instructions at a set density.

A stream is a loop body of 32 core cycles' worth of issue slots (5 a cycle on Ice Lake,
4 on Cascade Lake).  The named instructions are spread evenly over it at the given rate
per cycle; the other slots hold four-byte nops.  A "dense" stream has no nops."""
import os
WIDE = int(os.environ.get('SLOTS', 5))  # issue width for the groups named ..5 (6 on Golden Cove and Zen 4)
REG = {'x': 'xmm', 'y': 'ymm', 'z': 'zmm'}
BYTES = {'x': 16, 'y': 32, 'z': 64}

def ins(kind, i):
    w, op = kind[0], kind[1:]
    if w == 's':  # general-purpose instructions
        return {'add': 'add %%rdx, %%r%d' % (8 + i % 4), 'nop': '.byte 0x0f, 0x1f, 0x40, 0x00', 'mulx': 'mulx %rcx, %r8, %r9',
                'load': 'mov %d(%%rsi), %%r10' % (8 * (i % 32)),
                'store': 'mov %%rdx, %d(%%rsi)' % (2048 + 8 * (i % 32))}[op]
    r, a = REG[w], i % 12
    v = 'vmovdqu64' if w == 'z' else 'vmovdqu'
    return {'add': 'vpaddq %%%s12, %%%s13, %%%s%d' % (r, r, r, a),
            'mul': 'vpmuludq %%%s12, %%%s13, %%%s%d' % (r, r, r, a),
            'madd': 'vpmadd52luq %%%s12, %%%s13, %%%s%d' % (r, r, r, a),
            'fma': 'vfmadd231pd %%%s12, %%%s13, %%%s%d' % (r, r, r, a),
            'shuf': 'vpshufd $0x1b, %%%s12, %%%s14' % (r, r),
            'shift': 'vpsrlq $7, %%%s13, %%%s14' % (r, r),
            'perm': 'vpermq $0x4e, %%%s12, %%%s14' % (r, r),
            'align': 'valignq $1, %%%s12, %%%s13, %%%s14' % (r, r, r),
            'permt': 'vpermt2q %%%s12, %%%s13, %%%s%d' % (r, r, r, 16 + i % 8),
            'tern': 'vpternlogq $0x96, %%%s12, %%%s13, %%%s%d' % (r, r, r, 16 + i % 8),
            'mov': '%s %%%s12, %%%s14' % ('vmovdqa64' if w == 'z' else 'vmovdqa', r, r),
            'addk': 'vpaddq %%%s12, %%%s13, %%%s%d{%%k1}' % (r, r, r, 16 + i % 8),
            'addm': 'vpaddq %d(%%rsi), %%%s13, %%%s14' % (BYTES[w] * (i % 16), r, r),
            'maddk': 'vpmadd52luq %%%s12, %%%s13, %%%s%d{%%k1}' % (r, r, r, a),
            'maddm': 'vpmadd52luq %d(%%rsi), %%%s13, %%%s%d' % (BYTES[w] * (i % 16), r, r, a),
            'maddb': 'vpmadd52luq %d(%%rsi){1to%d}, %%%s13, %%%s%d' % (8 * (i % 32), BYTES[w] // 8, r, r, a),
            'load': '%s %d(%%rsi), %%%s15' % (v, BYTES[w] * (i % 16), r),
            'bcast': 'vpbroadcastq %d(%%rsi), %%%s15' % (8 * (i % 32), r),
            'store': '%s %%%s12, %d(%%rsi)' % (v, r, 2048 + BYTES[w] * (i % 16))}[op]

out, table = ['.text'], []
def stream(group, mix, slots):
    """mix: {kind: rate per cycle}; slots: issue width, or 0 for a dense stream of 96 instructions."""
    name = 's%d' % len(table)
    mix = {k: r for k, r in mix.items() if r}
    if slots:
        todo = sorted(((j + 0.5) / n, k) for k, r in mix.items() for n in [round(32 * r)] for j in range(n))
        total = 32 * slots - 1 if slots > 0 else len(todo)  # the loop's own fused dec/jnz takes one; slots < 0: no filling
        assert len(todo) <= total, mix
        body = ['nopl 0(%rax)'] * total
        at = -1
        for n, (pos, k) in enumerate(todo):
            at = min(max(at + 1, int(pos * total)), total - (len(todo) - n))
            body[at] = k
        counts = {k: round(32 * r) for k, r in mix.items()}
    else:
        (k,), body = mix, []
        share = mix[k]
        body = [k if int((j + 1) * share) > int(j * share) else 'sadd' for j in range(96)]
        counts = {k: body.count(k)}
    widths = {k[0] for k in mix if k != 'ydirty'} - {'s'}
    w = 'z' if 'z' in widths else 'y' if 'y' in widths else 'x' if widths else ''
    fp = any(k[1:] == 'fma' for k in mix)
    # the fence keeps a mispredicted call from running wide instructions of another stream
    out.extend(['.p2align 6', name + ':', 'lfence', 'nop', 'nop', 'nop', 'nop'])
    if w:  # operands: random words, or double-precision values near 1
        v = 'vmovdqu64' if w == 'z' else 'vmovdqu'
        for r in range(14):
            out.append('%s %d(%%rsi), %%%s%d' % (v, (1024 if fp else 0) + 64 * (r % 8), REG[w], r))
    if any(k[-1] == 'k' for k in mix):
        out.append('kxnorw %k1, %k1, %k1')
    if 'ydirty' in mix:  # no 256-bit instruction in the loop, only a non-zero upper half
        out.append('vpcmpeqd %ymm14, %ymm14, %ymm14')
        body = ['nop' if k == 'ydirty' else k for k in body]
    out.extend(['mov 8(%rsi), %rdx', 'mov 16(%rsi), %rcx', '.p2align 6', '1:'])
    seen = {}
    for k in body:
        if k.startswith('nop'):
            out.append('.byte 0x0f, 0x1f, 0x40, 0x00')
        else:
            seen[k] = seen.get(k, 0) + 1
            out.append(ins(k, seen[k]))
    out.extend(['dec %rdi', 'jnz 1b', 'vzeroupper', 'ret'])
    label = '+'.join('%g %s' % (r, k) for k, r in mix.items())
    table.append((name, group, label, ' '.join('%s=%d' % kv for kv in counts.items()), sum(counts.values()),
                  int(any('madd' in k for k in mix)), BYTES.get(w, 8) * 8))

# group "level": one kind of instruction, alone or among scalar additions
for k in ('sadd', 'smulx'):
    stream('level', {k: 1}, 0)
for op in ('add', 'shuf', 'load', 'mul', 'fma', 'madd'):
    for w in 'xyz':
        for share in (1, 0.25, 0.05):
            stream('level', {w + op: share}, 0)
# group "rule5": Ice Lake, 256-bit mixtures near two multiplications a cycle
E = [i / 8 for i in range(17)]
mix5 = [{'ymadd': m} for m in (1, 1.5, 1.75, 2)] + [{'ymul': 2}, {'yfma': 2}]
mix5 += [{'ymadd': 2, 'yload': r} for r in E[1:11]] + [{'ymadd': 1.75, 'yload': r} for r in E[4:17:2]]
mix5 += [{'ymadd': 1.5, 'yload': r} for r in E[8:17:2]] + [{'ymadd': 1.25, 'yload': 2}, {'ymadd': 1, 'yload': 2}]
mix5 += [{'ymadd': 2, 'xload': r} for r in E[2:13:2]]
mix5 += [{'ymadd': 2, 'ystore': r / 2} for r in E[1:11]] + [{'ymadd': 1.75, 'ystore': r} for r in E[2:9]]
mix5 += [{'ymadd': 1.5, 'ystore': r} for r in E[4:9]] + [{'ymadd': 1.25, 'ystore': 1}]
mix5 += [{'ymadd': 2, 'xstore': r} for r in E[1:7]]
mix5 += [{'ymadd': 2, 'sstore': r} for r in E[2:17:2]]
mix5 += [{'ymadd': 2, k: r} for k in ('sload', 'ybcast') for r in (1, 2)]
mix5 += [{'ymadd': 2, k: 1} for k in ('yadd', 'yshuf', 'smulx', 'sadd')]
mix5 += [{'ymadd': 1, 'xmadd': 1, 'yload': r} for r in E[6:17:2]]
mix5 += [{'xmadd': 2, 'yload': 2}, {'xmadd': 2, 'ystore': 1}, {'xmadd': 2, 'yload': 1, 'ystore': 1},
         {'xmadd': 2, 'yload': 1.5, 'ystore': 1}, {'xmadd': 2, 'xload': 2}, {'xmadd': 2, 'xload': 1.5, 'xstore': 1}]
mix5 += [{'ymadd': 1.5, 'yload': l, 'ystore': s} for l in (0.5, 1) for s in (0.125, 0.25, 0.375, 0.5, 0.75)]
mix5 += [{k: 2, 'yload': r} for k in ('ymul', 'yfma') for r in (0.25, 0.5, 0.75, 1)]
for m in mix5:
    stream('rule5', m, WIDE)
# group "rule4": Cascade Lake, near 0.7 multiplications a cycle
S = [i / 32 for i in range(65)]
mix4 = [{'ymul': r} for r in S[14:29]] + [{'yfma': r} for r in S[18:27:2]]
mix4 += [{'xmul': r} for r in S[28:50:2]] + [{'xmul': 2}]
for other, rates in (('yload', (0.5, 1, 1.5, 2)), ('ystore', (0.25, 0.5, 1)), ('xload', (1, 2))):
    mix4 += [{'ymul': m, other: r} for r in rates for m in S[10:24:2]]
mix4 += [{'ymul': m, k: 1} for k in ('yadd', 'yshuf', 'sstore', 'sload', 'smulx') for m in S[18:25:2]]
mix4 += [{'yload': 2}, {'yload': 2, 'ystore': 1}, {'yadd': 3}]
for m in mix4:
    stream('rule4', m, 4)

# finer steps around the lines found above; 512-bit mixtures; 128-bit code with a dirty upper half
T = lambda a, b, step=1: [i / 32 for i in range(round(32 * a), round(32 * b) + 1, step)]
for base, k, a, b in (({'ymadd': 2}, 'yload', .5, .65), ({'ymadd': 1.75}, 'yload', 1.25, 1.5), ({'ymadd': 2}, 'ystore', .22, .32),
                      ({'ymadd': 1.75}, 'ystore', .56, .75), ({'ymadd': 1.5}, 'ystore', .85, 1), ({'ymadd': 2}, 'sstore', .94, 1.25),
                      ({'ymadd': 2}, 'xload', .5, .75), ({'ymadd': 2}, 'xstore', .25, .38), ({'ymadd': 1, 'xmadd': 1}, 'yload', 1.5, 1.75),
                      ({'yload': 2}, 'ymadd', 1.5, 1.7), ({'xmadd': 2, 'ystore': 1}, 'yload', .25, 1), ({'xmadd': 2, 'xstore': 1}, 'xload', 1.5, 1.94)):
    for r in T(a, b, 2 if b - a > .3 else 1):
        stream('fine5', dict(base, **{k: r}), WIDE)
for m in T(.875, 2, 2): stream('deep5', {'zmadd': m}, WIDE)
for k, r in (('zload', .5), ('zload', 1), ('zstore', .25), ('zstore', .5), ('zadd', .5), ('sstore', 1)):
    for m in T(.625, 1.5, 2): stream('deep5', {'zmadd': m, k: r}, WIDE)
for m in T(.44, 1): stream('deep4', {'zmul': m}, 4)
for k, r in (('zload', .5), ('zload', 1), ('zstore', .25), ('zstore', .5), ('zadd', .5)):
    for m in T(.25, .85, 2): stream('deep4', {'zmul': m, k: r}, 4)
for m in T(.75, 2, 4):
    stream('dirty', {'xmul': m}, 4), stream('dirty', {'xmul': m, 'ydirty': 1 / 32}, 4)
# groups "mixx6", "mixy6", "mixz6": random mixtures for six-wide cores, within what the ports of Golden Cove can take
import random
draw = random.Random(6)
for w, n in (('x', 110), ('y', 150), ('z', 110)):
    made = set()
    while len(made) < n:
        r = lambda top: draw.choice([0, 1, 1]) * draw.randint(1, round(8 * top)) / 8
        mul = w + draw.choice(['mul', 'fma', 'madd'])
        m = {mul: r(2), w + 'add': r(2 if w == 'z' else 3), w + 'shift': r(1), w + 'load': r(2 if w == 'z' else 3), w + 'store': r(1 if w == 'z' else 1.5),
             'sadd': r(3), 'smulx': r(1), 'sload': r(3), 'sstore': r(1.5)}
        m = {k: v for k, v in m.items() if v and draw.random() < (0.75 if k[0] == w or w == 'x' else 0.4)}
        get = lambda *ks: sum(m.get(k, 0) for k in ks)
        vector = get(mul, w + 'add', w + 'shift')
        if (3 <= sum(m.values()) <= 5.9 and vector <= (2 if w == 'z' else 3) and get(mul, w + 'shift') <= 2 and get(w + 'load', 'sload') <= (2 if w == 'z' else 3)
                and get(w + 'store', 'sstore') <= 1.5 and vector + get('sadd', 'smulx') <= 4.5 and (w == 'z' or vector + get('smulx') <= 3) and (w == 'x' or get(mul))
                and tuple(m.items()) not in made):
            made.add(tuple(m.items())), stream('mix%s6' % w, m, 6)
# group "nearx6": dense scalar and 128-bit mixtures, where the long step of Granite Rapids begins
made = set()
while len(made) < 100:
    r = lambda top: draw.randint(0, round(8 * top)) / 8
    mul = 'x' + draw.choice(['mul', 'fma', 'madd'])
    m = {mul: r(2), 'xadd': r(2), 'xshift': r(1), 'xload': r(3), 'xstore': r(1.5), 'sadd': r(3), 'smulx': r(1), 'sload': r(3), 'sstore': r(1.5)}
    m = {k: v for k, v in m.items() if v and draw.random() < 0.6}
    get = lambda *ks: sum(m.get(k, 0) for k in ks)
    vector = get(mul, 'xadd', 'xshift')
    if (4.75 <= sum(m.values()) <= 5.9 and vector + get('smulx') <= 3 and get(mul, 'xshift') + get('smulx') <= 2 and get('xload', 'sload') <= 3 and get('xstore', 'sstore') <= 1.5
            and vector + get('sadd', 'smulx') <= 4.25 and tuple(m.items()) not in made):
        made.add(tuple(m.items())), stream('nearx6', m, 6)
# groups "kindy6", "kindz6": one more kind of instruction, by steps, on top of a mixture just under the first line
up = lambda top, n=8: [round(32 * top * (j + 1) / n) / 32 for j in range(n)]
for k, top in (('load', 1), ('add', 1), ('perm', 1), ('align', 1), ('permt', 1), ('tern', 1), ('addk', 1), ('addm', .75), ('bcast', 1.5), ('mov', 3), ('nop', 3.5)):
    for r in up(top): stream('kindy6', {'ymadd': 2, 'yload' if k != 'load' else 'ystore': .5, ('s' if k == 'nop' else 'y') + k: r}, -1)
for k in ('maddm', 'maddb', 'maddk'):
    for r in up(2 if k == 'maddk' else 1.5): stream('kindy6', {'ymadd': 2 - r, 'y' + k: r, 'yload': .5}, -1)
for k, top in (('mov', 3), ('nop', 3), ('bcast', 1), ('maddk', 2)):
    for r in up(top, 5): stream('kindy6', dict({'ymadd': 2 - r, 'ymaddk': r} if k == 'maddk' else {'ymadd': 2, ('s' if k == 'nop' else 'y') + k: r}, yload=.875), -1)
for r in up(1.5, 16): stream('kindy6', {'ymadd': 2, 'yload': r}, -1)
for k, top in (('add', .75), ('perm', .75), ('align', .75), ('permt', .75), ('tern', .75), ('addk', .75), ('addm', .5), ('bcast', 1.25), ('mov', 2), ('store', .75)):
    for r in up(top): stream('kindz6', {'zmadd': 1.25, 'zload': .5, 'z' + k: r}, 6)
for k in ('maddm', 'maddb', 'maddk'):
    for r in up(1.25): stream('kindz6', {'zmadd': 1.25 - r, 'z' + k: r, 'zload': .5 if k != 'maddk' else .875}, 6)
for r in up(1.5, 16): stream('kindz6', {'zmadd': 1.25, 'zload': r}, 6)
for r in up(1.5, 12): stream('kindz6', {'zmadd': 2, 'zload': r}, -1)
out.append('.section .note.GNU-stack,"",@progbits')
hdr = ['/* generated by gen.py */']
for t in table:
    out.insert(1, '.globl ' + t[0])
    hdr.append('void %s(uint64_t n, void *buf);' % t[0])
hdr.append('static const struct stream { void (*run)(uint64_t, void *); const char *group, *label, *counts; int per_loop, ifma, bits; } streams[] = {')
hdr += ['    {%s, "%s", "%s", "%s", %d, %d, %d},' % t for t in table] + ['};']
open('streams.S', 'w').write('\n'.join(out) + '\n')
open('streams.h', 'w').write('\n'.join(hdr) + '\n')
