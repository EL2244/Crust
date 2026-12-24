#!/usr/bin/env python3
"""forms.py WORK CODE [ROUNDS]: follows secrets through calls of the six binaries (Taint.lean). Writes WORK/forms.tsv, with the column on
timing taken from forms.tsv, and prints the counts on loads and products. Fails if the tables differ, a secret shows, AArch64 loads a short secret into a general register, or a control passes."""
import collections, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W, CODE = sys.argv[1:3]; ROUNDS = (sys.argv[3:] or ['3'])[0]; HERE = os.path.dirname(os.path.abspath(__file__))
RAN, SECRET, LOAD, RELOAD, ADDRESS, JUMP, SHOWN, HIGH, SHORT = (1 << k for k in range(9))
run = lambda *a, **k: subprocess.run(a, text=True, capture_output=True, check=True, **k).stdout.split('\n')[:-1]
def texts(arch, H):
    arm = arch == 'a64'; o = ['-triple=aarch64', '-mattr=+bti'] if arm else ['-triple=x86_64', '--output-asm-variant=1']
    out = run('llvm-mc', '--disassemble', *o, input=''.join('[' + ' '.join('0x' + h[i:i+2] for i in range(0, len(h), 2)) + ']\n' for h in H))
    out = [l for l in out if l.strip() != '.text']; assert len(out) == len(H)
    return dict(zip(H, out))
def operand(o):
    if m := re.fullmatch(r'(?:(\w+) ptr )?\[(.*)\]', o):
        return {'byte': 'm8', 'word': 'm16', 'dword': 'm32', 'qword': 'm64', 'xmmword': 'm128', None: ''}[m[1]] + (
            '[rip]' if 'rip' in o else '[r+r]' if len(re.findall(r'r(?!iz)\w+', m[2])) > 1 else '[r]')
    for a, b in (r'xmm\d+', 'x'), (r'-?\d+', 'i'), (r'r\d+d|e..', 'r32'), (r'r\d+w|[a-d]x|[sd]i|[sb]p', 'r16'), (r'r\d+b|\w+l', 'r8'), (r'r..?', 'r64'):
        if re.fullmatch(a, o): return b
def form(arch, t):
    t = re.sub(r'\s*(//|# ).*', '', t).strip().replace('\t', ' '); name, _, t = t.partition(' ')
    if arch == 'a64':
        t = re.sub(r'#-?\w+', 'i', t); t = re.sub(r'\b([xwqdvbhs])(\d+|zr)\b', r'\1', t); t = re.sub(r', (eq|ne|hs|lo|hi|ls)$', ', c', t)
        t = re.sub(r'\[(x|sp)(, i)?\]$', r'[\1, i]', t); t = re.sub(r'\[x, x(, lsl i)?\]', '[x, x]', t); name = re.sub(r'b\.\w+', 'b.c', name)
    else:
        t = ', '.join(map(operand, t.split(', '))) if t else ''; name = re.sub(r'^(cmov|set|j(?!mp))\w+', r'\1c', name)
    return (name + ' ' + t).strip()
def one(x, image=None, *more):
    a, l = x; f = [image or f'{CODE}/{l}/{a}/image.bin', f'{CODE}/{l}/{a}/image.spec']
    b = open(f[0], 'rb').read(); walk = {int(o): b[int(o):int(o) + int(n)].hex() for o, n in map(str.split, run(W + '/taint', a, *f, 'walk'))}
    out = [s.split() for s in run(W + '/taint', a, *f, *more or [ROUNDS])]
    return a, l, walk, {int(s[1]): int(s[2]) for s in out if s[0] == 'at'}, [(s[1], [int(v) for v in s[2:]]) for s in out if s[0] == 'call']
old = [l.rstrip('\n').split('\t') for l in open(HERE + '/forms.tsv')]; timing = {(r[0], r[1]): r[5:] for r in old if len(r) > 5}
rows = collections.defaultdict(lambda: [0, 0, 0]); bad = 0
with ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as P: R = list(P.map(one, [(a, l) for a in ('x64', 'a64') for l in ('44', '65', '87')]))
for a, l, walk, marks, calls in R:
    T = texts(a, sorted(set(walk.values()))); n = lambda b: sum(1 for v in marks.values() if v & b)
    for o, h in walk.items():
        r = rows[a, form(a, T[h])]; v = marks.get(o, 0); r[0] += 1; r[1] += v & RAN; r[2] += v // SECRET % 2
    s = [c for e, c in calls if e == 'sign' and c[1]]; m = lambda k: f'{100 * sum(c[k] for c in s) / sum(c[0] for c in s):.1f}%'
    print(f'{a} {l}: {len(calls)} calls, {sum(c[0] for _, c in calls)} steps; of {len(walk)} instructions ({len(T)} distinct) {n(RAN)} ran, {n(SECRET)} on secrets; '
          f'a secret shows at {n(SHOWN)}, a secret factor has over 32 bits at {n(HIGH)}; vector products of secrets {sum(c[9] for _, c in calls)}')
    if a == 'x64': print(f'{a} {l}, loads: plain loads of secrets {n(LOAD)} ({m(2)} of the steps of signing), soon after a store {n(RELOAD)} ({m(3)}); '
          f'loaded words reach {n(ADDRESS)} addresses ({m(4)}) and {n(JUMP)} jumps ({m(5)})')
    if a == 'a64': print(f'{a} {l}, loads: secrets of less than 8 bytes loaded into general registers {n(SHORT)}')
    if a == 'x64':
        at = [(int(m[2]), m[1]) for m in re.finditer(r'^(?:m_)?(\w+):\n(?:[.\t][L#].*\n)*\t.*# (\d+)', open(f'{CODE}/{l}/{a}/listing.s').read(), re.M)]
        print(f'{a} {l}, loads soon after a store:', dict(collections.Counter(max(x for x in at if x[0] <= o)[1] for o, v in marks.items() if v & RELOAD)))
    bad |= n(SHOWN | HIGH) or a == 'a64' and n(SHORT)
# Controls: nothing counts as revealed; a rotation in Keccak-f becomes a squaring.
o, h = next(x for x in sorted(R[1][2].items()) if re.fullmatch('48c1c0..', x[1])); b = bytearray(open(f'{CODE}/65/x64/image.bin', 'rb').read())
b[o:o + 4] = bytes.fromhex('480fafc0'); open(W + '/planted.bin', 'wb').write(b)
c = [sum(1 for v in one(*x)[3].values() if v & k) for k, *x in ((SHOWN, ('x64', '65'), None, '1', 'control'), (SHOWN, ('a64', '65'), None, '1', 'control'), (HIGH, ('x64', '65'), W + '/planted.bin', '1'), (SHORT, ('a64', '65'), None, '1', 'control'))]
print('controls: a secret shows at %d and %d, a long secret factor at %d, a short load of a secret at %d' % tuple(c)); bad |= not all(c)
new = [r for r in old if len(r) < 6 or r[0] == 'arch'] + [[*k, *map(str, v), *timing.get(k, ['?'])] for k, v in sorted(rows.items(), key=lambda x: (x[0][0] != 'x64', x[0]))]
open(W + '/forms.tsv', 'w').write(''.join('\t'.join(r) + '\n' for r in new))
for a in 'x64', 'a64':
    F = [r for r in new if r[0] == a]; S = [r for r in F if r[4] != '0']
    print(f"{a} forms: {len(F)} forms, {len(S)} on secrets; of these {'; '.join(r[1] + ' (' + r[5] + ')' for r in S if r[5] != 'listed') or 'all listed'}")
sys.exit('forms.tsv differs' if new != old else bool(bad))
