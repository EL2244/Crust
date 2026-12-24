#!/usr/bin/env python3
"""calls.py WORK NAME CODE: whole calls of the three binaries for this processor, on it (call.c) and on the model (Calls.lean);
short programs that keep or break the rules of a call (probes.txt); with PLANTS set, errors planted in copies of the text of a call (plants.txt). Fails on any difference.
calls.py WORK NAME: the same calls from a pack, against digests of the output that was compared with the model. NAME is the name of the processor."""
import hashlib, os, platform, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W, NAME, CODE = (sys.argv + [''])[1:4]; HERE = os.path.dirname(os.path.abspath(__file__))
ARM = platform.machine() == 'aarch64'; A = 'a64' if ARM else 'x64'; PACK = f'{W}/calls-{A}'; TOP = W; W += '/calls'; N = 32 if ARM else 16; P = ThreadPoolExecutor(int(os.environ.get('JOBS', 4)))
def run(*a, **k): p = subprocess.run(a, text=True, stdout=subprocess.PIPE, **k); assert not p.returncode, (a, k.get('cwd'), p.stdout[-900:]); return p.stdout
read = lambda f: open(f).read()
def write(f, t): os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(t)
def model(name, *change):
    """WORK/calls/NAME, from the sources with one change"""
    from native import native
    os.makedirs(W, exist_ok=True); return native(TOP, f'{W}/{name}', 'Calls', *change)
def stepper(l):
    """WORK/calls/SET/call, with the calls as mldsa.h declares them, and the specification with the sizes of the arrays"""
    d, src = f'{W}/{l}', f'{CODE}/{l}/{A}'; spec = [s.split() for s in read(src + '/image.spec').split('\n') if s]; E = [s for s in spec if s[0] == 'entry']; calls = ''
    for k, e in enumerate(E):
        sizes = [m[1] or '-' for m in re.finditer(r'uint8_t (?:\*\w+|\w+\[(\d+)\])', re.search(rf'mldsa_{e[1]}\((.*)\)', read(src + '/mldsa.h'))[1])]; e += sizes
        calls += f'  case {k}: ((__typeof__(mldsa_{e[1]}) *)(C->code + {e[2]}))(C->io, C->work' + ''.join(f', C->a[{j}].p' + f', C->a[{j}].n' * (s == '-') for j, s in enumerate(sizes)) + '); break; \\\n'
    write(d + '/entries.h', 'static const struct { const char *name; u64 at, work; } entry[] = {' + ''.join('{"%s", %s, %s}, ' % tuple(e[1:4]) for e in E) + '};\n#define enter() switch (C->which) { \\\n' + calls + '}\n')
    write(d + '/spec', ''.join(' '.join(s) + '\n' for s in spec)); shutil.copy(src + '/image.bin', d); os.makedirs(f'{PACK}/{l}', exist_ok=True)
    run(os.environ.get('CC', 'cc'), '-O1', '-static', '-fno-stack-protector', '-I' + d, '-I' + src, '-o', d + '/call', HERE + '/call.c', *(['-mbranch-protection=none', '-fno-omit-frame-pointer', '-mno-omit-leaf-frame-pointer'] if ARM else ['-fomit-frame-pointer']))
    for f in 'call', 'image.bin': shutil.copy(f'{d}/{f}', f'{PACK}/{l}')
def lines(t, mode):
    """The lines that are compared. PF and AF are open after other instructions than comparisons, and x18 and the upper halves of v8 to v15 do not show. Oracles leave junk in the workspace,
    and short programs leave it on the stack."""
    out = []
    for l in t.split('\n')[:-1]:
        f = l.split(' ')
        if f[0] == 'start': f = f[:2]
        if not ARM and mode == 'short' and f[0] in ('out', 'last') and f[k := 1 + (f[0] == 'out')] != '?': f[k] = '%x' % (int(f[k], 16) & 0xcc1)
        if ARM and f[0] in ('out', 'leave', 'last'):
            k = 3 if f[0] == 'out' else 2; f[k + 18] = ''
            for i in range(k + 40, k + 48): f[i] = f[i][-16:].lstrip('0')
        if mode == 'short' and (f[0] == 'last' or f[0] == 'mem' and len(f) == 3): f.pop()
        if not (mode == 'ideal' and (f[0] == 'steps' or f[0] == 'mem' and out[-1][0] == 'out')): out.append(f)
    return out
def compare(tool, job):
    """None, or the first line that differs"""
    l, t, mode, *image = job; a, b = (lines(x, mode) for x in (run(tool, A, *image or [f'{W}/{l}/image.bin'], f'{W}/{l}/spec', mode, input=t), t))
    return next((f'{l} {t[:30]} {mode}: {x[0]} {y[0]} {[(i, p[:20], q[:20]) for i, (p, q) in enumerate(zip(x, y)) if p != q][:3]}' for x, y in zip(a + [['end']], b + [['end']]) if x != y), None)
def kept(t):
    """The registers that every callback gave back, and those in which it left its junk"""
    same, junk = set(range(2 * N)), set(range(2 * N))
    for l in t.split('\n'):
        f = l.split(' ')
        if f[0] == 'start': j = l.split(' | ')[4].split()
        if f[0] == 'out': o = f[3:]
        if f[0] == 'leave': same &= {i for i in range(2 * N) if f[2 + i] == o[i]}; junk &= {i for i in range(2 * N) if f[2 + i] == j[i]}
    return same, junk
def probes(t):
    """name: (bytes, verdict). A write to a register is allowed where compiled C takes the same liberty."""
    same, junk = kept(t); spec = read(W + '/65/spec').split(); v = dict(stack=int(spec[1]), work=int(spec[spec.index('verify') + 2]), hook=int(re.search(r'hook (\d+) shake256 1', ' '.join(spec))[1]) - int(spec[spec.index('verify') + 1])); L = []
    own = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30] if ARM else ['rbx', 'r12', 'r13', 'r14', 'r15']; save, load = ('str x%d, [sp, -16]!', 'ldr x%d, [sp], 16') if ARM else ('push %s', 'pop %s')
    names = [f'x{i}' for i in range(31)] + ['sp'] + [f'v{i}.16b' for i in range(32)] if ARM else 'rax rcx rdx rbx rsp rbp rsi rdi'.split() + [f'r{i}' for i in range(8, 16)] + [f'xmm{i}' for i in range(16)]
    same -= {30, 31} if ARM else set()
    for i in sorted(same | junk):
        r = names[i]; code = (f'mov {r}, 1' if i < N else f'eor {r}, {r}, {r}') if ARM else f'xor {r}, 1' if i < N else f'pxor {r}, {r}'
        L.append(('write-' + r, 'ends' if i in junk else 'fault', code + '; END'))
    L += [tuple(l.split('|')[1:]) for l in read(HERE + '/probes.txt').split('\n') if l.startswith(A + '|')]
    out = {}
    for name, verdict, code in L:
        code = re.sub(r'\{(.*?)\}', lambda m: str(eval(m[1], v)), code.replace('SAVE', '; '.join(save % r for r in own)).replace('LOAD', '; '.join(load % r for r in own[::-1])).replace('END', 'cmp x0, 0; ret' if ARM else 'cmp rax, 0; ret')).replace('; ', '\n')
        run('llvm-mc', '-filetype=obj', '-o', W + '/p.o', input=('' if ARM else '.intel_syntax noprefix\n') + code + '\n'); run('objcopy', '-O', 'binary', '-j', '.text', W + '/p.o', W + '/p.bin')
        out[name] = '.' + open(W + '/p.bin', 'rb').read().hex(), verdict
    return out, ' '.join(names[i].split('.')[0] for i in sorted(same))
def probe(tool):
    got = run(tool, A, W + '/65/image.bin', W + '/65/spec', 'probe', input=START + ''.join(f'{n} {b}\n' for n, (b, _) in PROBES.items())).split('\n')[:-1]
    return next((f'probe {g}' for g, (n, (_, v)) in zip(got + ['lost'], PROBES.items()) if g != f'{n} {v}'), None)

if CODE:
    shutil.rmtree(PACK, ignore_errors=True); sys.excepthook = lambda *e: (print(f'{A} calls, errors: not finished'), sys.__excepthook__(*e))
    base = P.submit(model, 'model'); list(P.map(stepper, ['44', '65', '87']))
def trace(x): l, *a = x; return [(l, c) for c in re.split(r'(?m)^(?=start)', run(f'{PACK}/{l}/call', f'{PACK}/{l}/image.bin', *map(str, a)))[1:]]
C = sum(P.map(trace, [(l, 99, 1, 'step') for l in ('44', '65', '87')] + [(l, 0, 1) for l in ('44', '65', '87')]), [])
T = ''.join(c for _, c in C); n = lambda k, t=T: len(re.findall(rf'(?m)^{k}\b', t)); sums = [hashlib.sha256(c.encode()).hexdigest() for _, c in C]
if CODE:
    tool = base.result(); D = [d for d in P.map(lambda j: compare(tool, j), [(l, c, m) for l, c in C for m in ('step' if '\nsteps' in c else 'real', 'ideal')]) if d]
    write(PACK + '/sums', '' if D else ' '.join(sums))
else: D = [c[:40] for (_, c), a, b in zip(C, sums, read(PACK + '/sums').split() + [''] * len(C)) if a != b]
print(*D, sep='\n', file=sys.stderr)
S = re.findall(r'(?m)^steps (\d+) (\d+)', T)
print(f'{A} calls, {NAME}: {n("start")} calls, {n("last")} returns, {n("reveal")} reveals, {n("reply")} replies, {n("fault")} faults; {len(S)} calls followed through {sum(int(s) for s, _ in S)} instructions, '
      f'at most {max(int(d) for _, d in S)} bytes of stack; {len(D)} differ')
if not CODE: sys.exit(bool(D or n('fault') or len(C) != len(read(PACK + '/sums').split())))
short = sorted((x for x in C if x[0] == '65' and '\nsteps' not in x[1]), key=lambda x: n('out', x[1])); verify = next(x for x in short[::-1] if x[1].startswith('start verify'))
START = trace(('65', 1, -1))[0][1].split('\n')[0] + '\n'; PROBES, same = probes(T); spec = read(W + '/65/spec').split(); at = int(spec[spec.index('verify') + 1])
def real(p):
    b = bytearray(open(W + '/65/image.bin', 'rb').read()); c = bytes.fromhex(PROBES[p][0][1:]); b[at:at + len(c)] = c; f = f'{W}/65/{p}.bin'; open(f, 'wb').write(b)
    return '65', run(W + '/65/call', f, '1', '-1'), 'short', f
ends = [real(p) for p, (_, v) in PROBES.items() if v == 'ends' and p[:4] != 'hash']; e = probe(tool) or next(filter(None, P.map(lambda j: compare(tool, j), ends)), None)
print(f'{A} calls, probes: {len(PROBES)} programs, {sum(v == "fault" for _, v in PROBES.values())} must fault, {len(ends)} also run on the processor; {e or "all as expected"}; compiled C keeps {same}')
if not os.environ.get('PLANTS'): sys.exit(bool(D or e or n('fault')))
short = [x for x in ends if n('out', x[1])] + [(*x, m) for x in short if n('out', x[1]) == 1 or x == verify or x[1].startswith('start keygen') for m in ('ideal', 'real')]
def plant(x):
    i, (f, old, new) = x
    try: t = model(f'plant{i}', f, old, new)
    except AssertionError as e: print(e, file=sys.stderr); return None if i else 'not built'
    r = probe(t) or next(filter(None, (compare(t, j) for j in short)), None); os.remove(t); return r
L = [l.split('|')[1:] for l in read(HERE + '/plants.txt').split('\n') if l.split('|')[0] in ('call', A + '-call')]; R = list(P.map(plant, enumerate([('Call', 'namespace', 'namespace')] + L)))
print(f'{A} calls, errors: {len(L)} planted errors, {sum(map(bool, R[1:]))} found; without an error: {R[0] or "no difference"}')
print(*(f'{"found" if r else "missed"}: {l[1]} -> {l[2]}: {(r or "")[:90]!r}' for l, r in zip(L, R[1:])), sep='\n', file=sys.stderr)
sys.exit(bool(D or e or R[0] or not L or not all(R[1:]) or n('fault')))
