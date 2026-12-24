#!/usr/bin/env python3
"""python3 run.py MACHINE WORK [PART ...]: tests on the instructions of the binaries (README.md). MACHINE is the folder above this one,
WORK a folder outside it. Parts: read steps, and on x86-64 branch. JOBS: processes (4)."""
import sys, os, re, glob, shutil, platform, subprocess as sp
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); J = int(os.environ.get('JOBS', 4))
B = (os.environ.get('LEANROOT') or sp.run(['lean', '--print-prefix'], cwd=here, capture_output=True, text=True).stdout.strip() or sys.exit('no lean')) + '/bin/'
os.environ.update(PATH=B + ':' + os.environ['PATH'], PYTHONDONTWRITEBYTECODE='1', JOBS=str(J))
M, W = map(os.path.realpath, sys.argv[1:3]); os.makedirs(W, exist_ok=True)
A = {'x86_64': 'x64', 'aarch64': 'a64'}[platform.machine()]; parts = sys.argv[3:] or ['read', 'steps'] + ['branch'] * (A == 'x64')
def out(*c, **k): return sp.run(c, capture_output=True, text=True, **k).stdout
def say(*a): print(*a, flush=True)
def many(f, xs):
    with ThreadPoolExecutor(J) as p: return list(p.map(f, xs))
failed = []
def judge(part, *c, bad='$^', **k):
    r = sp.run(c, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, **k); left = r.stdout.count('  not seen:')
    say(re.sub(r'(?m)^  not seen:.*\n', '', r.stdout).strip()[-3000:] + f'\n{left} changes not seen' * bool(left))
    if r.returncode or re.search(bad, r.stdout): failed.append(part)
def model():
    """a copy of note 000015, built"""
    if not os.path.exists(W + '/model'): shutil.copytree(glob.glob(M + '/../../*15-processor-model')[0], W + '/model', ignore=shutil.ignore_patterns('.lake', 'sail'))
    sp.run(['lake', 'build', 'Isa.Text', 'Isa.Link'], cwd=W + '/model/lean', check=True, stdout=sys.stderr); return W + '/model'
def used(t):
    """the distinct instructions of the binaries: bytes, text by LLVM with T and D for addresses, and the distance of these"""
    found, images, total = {}, sorted(glob.glob(f'{M}/*/moulin/binary/gen*/{t}')), 0
    for d in images:
        image, code = open(d + '/image.bin', 'rb').read(), [(int(a), int(e)) for a, e in re.findall(r'(?m)^code\t(\d+)\t(\d+)', open(d + '/image.map').read())]
        row = (lambda b: '.inst ' + ','.join(str(int.from_bytes(b[i:i + 4], 'little')) for i in range(0, len(b), 4))) if t == 'a64' else lambda b: '.byte ' + ','.join(map(str, b))
        open(W + '/i.s', 'w').write(''.join(f'f{a}: {row(image[a:e])}\n' for a, e in code))
        sp.run(['llvm-mc', '-filetype=obj', '-triple=' + {'x64': 'x86_64', 'a64': 'aarch64'}[t] + '-linux-gnu', W + '/i.s', '-o', W + '/i.o'], check=True)
        text, flat = out('llvm-objdump', '-d', '-z', '--no-print-imm-hex', '--no-show-raw-insn', *['--mattr=+bti'] * (t == 'a64'), W + '/i.o'), b''.join(image[a:e] for a, e in code)
        rows = [(int(a, 16), re.sub(r'\s+', ' ', x)) for a, x in re.findall(r'(?m)^ *([0-9a-f]+):\s+(.*)$', text)]; total += len(rows)
        for (a, x), e in zip(rows, [r[0] for r in rows[1:]] + [len(flat)]):
            far = 0
            if m := re.fullmatch(r'(.*?)(-?\d*)\(%rip\)(.*?) # .*', x): x, far = m[1] + 'D(%rip)' + m[3], int(m[2] or 0)
            elif m := re.fullmatch(r'(.* )0x(\w+)( <.*)?', x): x, far = m[1] + 'T', (int(m[2], 16) - e + 2 ** 63) % 2 ** 64 - 2 ** 63
            found[flat[a:e]] = re.sub(r'^adr (.*)T', r'FASTP_ADR \1D', re.sub(' (//|#) .*', '', x)), far  # the parser has adr under this name
    say(f'{t}: {len(images)} binaries, {total} instructions, {len(found)} distinct'); return found
def read():
    for t in 'x64', 'a64':
        rows, lean = sorted(used(t).items()), ['lake', 'env', 'lean', '--run', here + '/Read.lean', t, W + '/read.txt']
        put = lambda xs: open(W + '/read.txt', 'w').write(''.join('%s\t%s\t%d\n' % (','.join(map(str, b)), *x) for (b, _), (_, x) in zip(rows, xs)))
        put(rows); judge('read', *lean, cwd=model() + '/lean')
        put(rows[1:] + rows[:1]); n = out(*lean, cwd=W + '/model/lean').count('differs: '); say(f'control: {n} differ from the text of the next string')
        if 100 * n < 99 * len(rows): failed.append('read')
def steps():
    near = lambda x: x if x[:3] == 'lea' else re.sub(r'(?<![-\d])\d+(?=\(|\]$)', lambda m: str(int(m[0]) % 256), x)  # the test has a buffer of 1,024 bytes
    open(W + '/used.txt', 'w').write(''.join(x + '\n' for x in sorted({near(x) for x, _ in used(A).values()})))
    judge('steps', 'bash', model() + '/test/run.sh', {'x64': 'x86'}.get(A, A), 'used', 'control', env=dict(os.environ, USED=W + '/used.txt', N='8'), bad=r'(?ms)^  (absent|no state compared):.*^control')
def branch():
    flag = ['-C', 'llvm-args=-x86-cmov-converter=false']
    jobs = [(n, f, fn, x) for n, f, fn in (('sample', 'quorum-87/moulin/tests/ct/cmov.rs', 'sample'), ('quorum-87', 'quorum-87/moulin/gen/rust/src/lib.rs', 'j_key4'),
            ('chained-44', 'chained-44/moulin/gen/rust/src/lib.rs', 'j_key4')) for x in (0, 1)]
    def one(j):
        s = f'{W}/{j[0]}-{j[3]}.s'
        sp.run(['rustc', '--edition', '2021', '--crate-type', 'rlib', '--crate-name', 'prog', '-C', 'opt-level=2', '-C', 'codegen-units=1', '-C', 'llvm-args=-x86-asm-syntax=intel',
                '--emit', 'asm', '-o', s, f'{M}/{j[1]}'] + flag * j[3], cwd=here, check=True, stderr=sp.DEVNULL)
        t = re.search(r'^\w*%s:\n(.*?)^\.Lfunc_end' % j[2], open(s).read(), re.M | re.S)[1]
        return [l for l in t.split('\n') if l and not re.match(r'\s+[.#]', l)]
    for j, t in zip(jobs, many(one, jobs)):
        at = [i for i, l in enumerate(t) if re.match(r'\tjn?s\t', l)]
        say(f'{j[0]}, function {j[2]}, level 2,', 'with' if j[3] else 'without', f'the flag: jumps on a sign {len(at)}, conditional moves', sum(l.startswith('\tcmov') for l in t))
        if j[0] == 'quorum-87':
            for i in at: say('\n'.join('    ' + l.strip().replace('\t', ' ') for l in t[i - 3:i + 6]))
    g = M + '/quorum-87/moulin/binary/gen/x64'; L = open(g + '/image.map').read()
    a, e = map(int, re.search(r'^code\t(\d+)\t(\d+)\n.*\tj_keyTrip\(', L, re.M).groups())
    t = [l.split('\t')[1:] for l in out('objdump', '-D', '-b', 'binary', '-m', 'i386:x86-64', '-M', 'intel', '--insn-width=10', f'--start-address={a}', f'--stop-address={e}', g + '/image.bin').split('\n') if l.count('\t') == 2]
    say(f'proved binary of quorum-87, j_keyTrip: {len(t)} instructions, jumps:', ', '.join(x[1].split()[0] for x in t if x[1][0] == 'j'))
    i = next(k for k, x in enumerate(t) if re.match(r'shr .*0x3f', x[1]))
    say('\n'.join('    ' + x[0].replace(' ', '').ljust(14) + re.sub(' +', ' ', x[1]) for x in t[i - 3:i + 6]))
v = lambda *a: out(*a, cwd=here).strip().split('\n')
say('processor:', re.search(r'(?m)^(?:model name|CPU part)\s*:\s*(.*)', open('/proc/cpuinfo').read())[1])
say('tools:', v('objdump', '--version')[0] + ';', [l.strip() for l in v('llvm-mc', '--version') if 'version' in l][0] + ';', v(B + 'lean', '--version')[0][:20] + ')' +
    ('; ' + v('rustc', '--version')[0] + ' (' + [l for l in v('rustc', '-vV') if l.startswith('LLVM')][0] + ')' if 'branch' in parts else ''))
for p in parts: say(f'\n== {A} {p}'); globals()[p]()
say('\nFAILED ' + ' '.join(sorted(set(failed))) if failed else '\nPASSED'); sys.exit(bool(failed))
