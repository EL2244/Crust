"""plant.py SOURCE JOBS, from "run.sh plant": plants one fault at a time and prints what notices it.

In the assembly of this machine a fault drops a carry, fixes a selection or deletes an arithmetic instruction, at lines drawn from the handlers and routines;
in C and Rust the faults are those of faults.py. diff gets 60 seconds with each, and 300 more with those it has not seen; the rest go to the tests of SOURCE.
FAULTS is a pattern for the names of the faults to take (a for assembly, c, r); FIRST and SECOND set the times."""
import os, platform, random, re, shutil, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor
from faults import FAULTS

source, jobs, arch = sys.argv[1], int(sys.argv[2]), platform.machine()
run = lambda c, **k: subprocess.run(c, shell=True, capture_output=True, text=True, **k).returncode
asm = f'asm/machine_{arch}.S'
text = open(f'{source}/{asm}').read().split('\n')
random.seed(11)
carry, other, unit = {}, {}, ''
for i, l in enumerate(text):
    m = re.match(r'(L[a-z0-9]+)\w*:', l)
    if m and not m[1].startswith('Lcalls'):
        unit = re.sub(r'(lanes|loop|wide|words)\d+$', r'\1', m[1])
    op, new = (l.split() or [''])[0], None
    if re.match('Lenter|Lleave|Lclear|Lreturn|Lconst|Lwide$|Ltable|Lprobe|Lask|Lahead|Ldoubles', unit) or 'clear' in unit or not l.startswith('\t'):
        continue
    if arch == 'x86_64':
        if op in ('adcq', 'sbbq') and len(set(re.findall(r'%\w+', l))) == len(re.findall(r'%\w+', l)):
            new = l.replace(op, {'adcq': 'addq', 'sbbq': 'subq'}[op])
        elif op.startswith('cmov'):
            new = '\tnop'
        elif re.match(r'adcxq|adoxq|vpadd|vpsub|vpmadd|vpmul|vpand|vpsr|vpsl|\{vex3\}|vpblend|vperm|vfm|vfn|vadd|vsub|vmulp|vpternlog|vpsh|vpxor|vpcmp|valign', op):
            other.setdefault(unit, []).append(i)
    elif op in ('adcs', 'adc', 'sbcs', 'sbc'):
        new = l.replace(op, {'adcs': 'adds', 'adc': 'add', 'sbcs': 'subs', 'sbc': 'sub'}[op], 1)
    elif op == 'csel':
        a = [x.strip() for x in l.split('/*')[0].strip()[4:].split(',')]
        new = f'\tmov {a[0]}, {a[random.choice([1, 2])]}'
    elif re.match(r'ssra|usra|smlal|umlal|mla|sqrdm|sshr|ushr|shl|smulh|umulh|madd|asr|sbfx|and|ubfx|bif|bit|bic|extr|eor|sel', op):
        other.setdefault(unit, []).append(i)
    if new:
        carry.setdefault(unit, []).append((i, new))
lines = [(i, new, u) for u, x in carry.items() for i, new in random.sample(x, min(len(x), 3 + len(x) // 60))]
lines += [(i, '\tnop', u) for u, x in other.items() for i in random.sample(x, min(len(x), 1 + len(x) // 300))]

faults = {}  # name: file, its new text, description
for k, f, old, new, why in FAULTS:
    old, nth = old if isinstance(old, tuple) else (old, 0)
    parts = open(f'{source}/{f}').read().split(old)
    assert len(parts) > nth + 1, (f, why)
    faults[f[0] + str(k)] = f, lambda p=parts, o=old, n=new, j=nth: o.join(p[:j + 1]) + n + o.join(p[j + 1:]), f'{f}: {why}'
for i, new, u in lines:
    faults[f'a{i + 1}'] = asm, lambda i=i, n=new: '\n'.join(text[:i] + [n] + text[i + 1:]), f"{u}: {' '.join(text[i].split('/*')[0].split())} -> {' '.join(new.split('/*')[0].split())}"
faults['a0'] = asm, lambda: '\n'.join(text), 'the control, without a fault'
faults = {n: f for n, f in faults.items() if n == 'a0' or re.fullmatch(os.environ.get('FAULTS', '.*'), n)}


def tree(n):
    """A copy of the source with the fault."""
    d = os.path.abspath(f'planted/{n}')
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(source, d, ignore=shutil.ignore_patterns('build', 'target'))
    open(f'{d}/{faults[n][0]}', 'w').write(faults[n][1]())
    return d


CC = 'gcc -O2 -std=c99 -D_DEFAULT_SOURCE -fPIC'


def build(n):
    if n[0] == 'a':  # beside the objects of the C
        open(f'planted/{n}.S', 'w').write(faults[n][1]())
        bad = run(f'{CC} -shared -Wl,-Bsymbolic -I{source}/asm -I{source}/c -o {n}.so {n}.S c/*.o; s=$?; rm {n}.S; exit $s', cwd='planted')
        return not bad
    d = tree(n)
    if n[0] == 'r':
        os.makedirs(d + '/shim')
        open(d + '/shim/Cargo.toml', 'w').write(open('shim-asm/Cargo.toml').read().replace(source, d).replace('../../shim.rs', os.path.abspath('../shim.rs')))
        bad = run(f'cargo build -q --release --target-dir target && cp target/release/libshim.so ../../{n}.so', cwd=d + '/shim')
    else:
        bad = run(f'{CC} -shared -Wl,-Bsymbolic -Ic -o ../{n}.so c/*.c {asm}', cwd=d)
    shutil.rmtree(d)
    return not bad


def seen(n, seed, seconds):
    return run(f'EXTRAS=20 HUNT=1 ./diff {seed + zlib.crc32(n.encode()) % 100000} {seconds} planted/{n}.out ./planted/{n}.so') != 0


TESTS = ['run-' + t + '_test' for t in 'field number carry rare compare formula refusal public guard residue routine'.split() if t != 'carry' or arch == 'x86_64']
TESTS += ['check-vectors', 'run-program_test']


# The tests of gen/ that run or follow the AArch64 text, built to read the file in place of the generator's output.
GEN = r"""sed -i 's|return f.String()$|b, _ := os.ReadFile("asm/machine_aarch64.S"); return string(b)|; s|^import (|import ("os";|' gen/a64ranges_test.go && go test -c -o ../gen_test ./gen"""
ON_TEXT = "sed -i '/^.nop$/d' asm/machine_aarch64.S; ../gen_test -test.run 'Text$|Whole$|InvertA64|RoutinesA64|Woven384|Words384|^Test(Ranges|Twice|Steps)$'"


def tested(n):
    """The first test that fails."""
    d = tree(n)
    tests = {'check-rust': 'make -s check-rust'} if n[0] == 'r' else {t: 'timeout 900 make -s JOBS=1 ' + t for t in TESTS}
    if (n[0], arch) == ('a', 'aarch64'):
        tests['check-gen'] = ON_TEXT
    found = next((name for name, command in tests.items() if run(command, cwd=d)), 'nothing')
    shutil.rmtree(d)
    return found


os.makedirs('planted/c', exist_ok=True)
assert not run(f'{CC} -I{source}/c -c {source}/c/*.c', cwd='planted/c')
assert arch != 'aarch64' or not run(GEN, cwd=tree('a0'))
with ThreadPoolExecutor(jobs) as pool:
    keep = lambda names, f: [n for n, x in zip(names, pool.map(f, names)) if x]
    built = keep(list(faults), build)
    left = keep(built, lambda n: not seen(n, 5000000, os.environ.get('FIRST', 60)))
    left = keep(left, lambda n: not seen(n, 6000000, os.environ.get('SECOND', 300)))
    verdict = dict(zip(left, pool.map(tested, left)))
assert verdict.get('a0') == 'nothing', 'the control fails'
for n in built:
    print(n, verdict.get(n, 'diff'), faults[n][2], sep=' | ')
