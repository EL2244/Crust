#!/usr/bin/env python3
"""mutants.py: injects one fault at a time into a copy of an image, rebuilds it and the module that checks the piece with the fault, and prints whether Lean refuses.
"limit" marks a check that ran out of time or depth.  Needs a build (or its folders in BUILT); JOBS sets the number of processes, ONLY a regular expression on the lines to run."""
import glob, os, re, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__))
path = (os.environ.get('BUILT') or subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=here, check=True, capture_output=True, text=True).stdout.strip()).split(':')


def run(fault):
    what, image, change = fault
    arch, name = image.split('.'); text = open(f'{here}/Transfer/{arch}/Image{name}.lean').read(); j, new = change(text)
    if new == text: return f'not applied  {what}'
    link = next(f for f in glob.glob(f'{here}/Transfer/{arch}/Link{name}[0-9]*.lean') if f'theorem open{j} ' in open(f).read())
    if 'endbr64' in what: link, j = here + '/Transfer/X86/Landings.lean', '_entries'
    with tempfile.TemporaryDirectory() as d:
        built = next(p for p in path if os.path.isdir(p + '/Transfer'))
        for f in glob.glob(built + '/Transfer/**/*.olean', recursive=True):
            os.makedirs(os.path.dirname(out := d + f[len(built):]), exist_ok=True); os.symlink(f, out)
        cut = [(f'{d}/Transfer/{arch}/Cut{name}.lean', open(f).read()) for f in glob.glob(f'{here}/Transfer/{arch}/Cut{name}.lean')]
        for file, t in (f'{d}/Transfer/{arch}/Image{name}.lean', new), *cut, (f'{d}/Transfer/{arch}/{os.path.basename(link)}', re.sub(rf'theorem (open|shut)(?!{j} ).*\n|theorem part.*\n', '', open(link).read())):
            open(file, 'w').write(t); os.remove(out := file[:-5] + '.olean')
            try: r = subprocess.run(['lean', '--tstack=4000000', '-DmaxErrors=1', '-R', d, '-o', out, file], env=dict(os.environ, LEAN_PATH=':'.join([d, *path])), capture_output=True, text=True, timeout=3600)
            except subprocess.TimeoutExpired: return f'limit  {what}'
            if r.returncode:
                error = re.search(r':(\d+):\d+: error.*', r.stdout)      # only the check of the piece may refuse
                if not error or not re.match('theorem (open|shut)', t.split('\n')[int(error[1]) - 1]): return f'broken  {what}'
                return f'{"limit" if re.search("timeout|deep recursion|maximum recursion", error[0]) else "refused"}  {what}'
    return f'passed  {what}'


def edit(change, only=None, start=0):      # change takes the bytes of a piece and returns others; the first piece that it alters
    def go(t):
        for m in re.finditer(r'def piece(\d+) .*?unpack \[(.*?)\] \[(.*?)\]', t):
            if only not in (None, int(m[1])) or int(m[1]) < start: continue
            b = b''.join(int(x, 16).to_bytes(16, 'little') for x in m[2].split(', ')); c = change(b)
            if c != b: return int(m[1]), t[:m.start(2)] + ', '.join(hex(int.from_bytes(c[k:k + 16], 'little')) for k in range(0, len(c), 16)) + t[m.end(2):]
        return 0, t
    return go
flip = lambda j, k, bit: edit(lambda b: b[:k] + bytes([b[k] ^ 1 << bit]) + b[k + 1:], j)
swap = lambda old, new, start=0: edit(lambda b: re.sub(old, lambda m: m.expand(new), b, count=1, flags=re.S), start=start)
def more(j, pattern, by):      # the second number of a list
    return lambda t: (j, re.sub(pattern + r'\[(\w+), (\w+)', lambda m: m[0][:-len(m[m.lastindex])] + str(int(m[m.lastindex], 0) + by), t, count=1))
place = lambda j: more(j, rf'def labels{j} .*?', 1)
hole = lambda j: more(j, rf'def piece{j} .*?\], ', 1)
addend = lambda j: more(j, r'def holes .*?:= \[' + r'\[[^\]]*\], ' * j, 8)

faults = []
for n, bits, j in ('GoAvx', ((0, 1, 3), (1, 200, 0), (2, 17, 5), (3, 300, 2), (4, 5, 7), (5, 444, 4), (6, 99, 1)), 1), ('GoIfma', ((0, 11, 2), (1, 250, 6), (2, 33, 0), (3, 500, 3), (5, 1000, 4), (7, 2000, 7), (8, 60, 1)), 1), \
        ('Small', ((0, 9, 1), (7, 1200, 0), (19, 64, 6), (33, 700, 3), (52, 1500, 2), (71, 333, 5), (90, 2048, 4), (111, 77, 7), (135, 900, 1), (160, 1234, 0), (188, 41, 3), (205, 600, 6), (212, 128, 2)), 25):
    faults += [(f'X86.{n}: bit {b} of byte {k} in piece {i}', 'X86.' + n, flip(i, k, b)) for i, k, b in bits]
    faults += [(f'X86.{n}: {what}', 'X86.' + n, f(j)) for what, f in (('a place', place), ('a hole', hole), ('an addend', addend), ('no fault', lambda j: lambda t: (j, t + '\n')))]
faults += [(f'X86.Small: {what}', 'X86.Small', swap(old, new)) for what, old, new in (
    ('a no-op for lfence', b'\x0f\xae\xe8', b'\x0f\x1f\\0'), ('vfmsub231pd for vfmadd231pd', b'(\xc4[\x62\xe2\xc2\x42][\x85-\xfd])\xb8', b'\\1\xba'), ('vpmadd52huq for vpmadd52luq', b'(\x62[\x02-\xf2][\x85-\xfd].)\xb4', b'\\1\xb5'),
    ('adox for adcx', b'\x66(.\x0f\x38\xf6)', b'\xf3\\1'), ('a no-op for vzeroupper', b'\xc5\xf8\x77', b'\x0f\x1f\\0'), ('je for jne', b'\x75\xf0', b'\x74\xf0'),
    ('another register in a prefetch', b'\x0f\x18\x10', b'\x0f\x18\x13'), ('a no-op for a prefetch', b'\x0f\x18\x10', b'\x0f\x1f\0'), ('a no-op for endbr64', b'\xf3\x0f\x1e\xfa', b'\x0f\x1f\x40\0'), ('a no-op for int3', b'\xcc\xcc', b'\x90\xcc'))]
linked = lambda f: lambda t: f(int(re.search(r'def piece(\d+) .*\], \[\d+, ', t)[1]))(t)      # in the first piece with holes
for n, bits in ('Go', ((0, 0, 0), (1, 402, 0), (2, 801, 2), (4, 1200, 5), (7, 42, 7), (10, 1601, 5), (13, 303, 6), (16, 1003, 5), (19, 64, 3))), \
        ('Small', ((0, 4, 1), (3, 402, 0), (11, 801, 2), (29, 1200, 5), (47, 42, 7), (66, 1601, 5), (88, 303, 6), (101, 1003, 5), (113, 64, 3), (127, 1998, 4), (140, 505, 1), (152, 770, 6), (165, 1403, 4))):
    faults += [(f'Arm.{n}: bit {b} of byte {k} in piece {i}', 'Arm.' + n, flip(i, k, b)) for i, k, b in bits]
    faults += [(f'Arm.{n}: {what}', 'Arm.' + n, linked(f)) for what, f in (('a place', place), ('a hole', hole), ('another register behind adrp', addend),
        ('an addend', lambda j: more(j, r'def holes .*?:= \[' + r'\[[^\]]*\], ' * j, 8 << 10)))]
    faults += [(f'Arm.{n}: no fault', 'Arm.' + n, lambda t: (1, t + '\n'))]
word = dict(nop=0xd503201f, sb=0xd50330ff, dsb=0xd503379f, isb=0xd5033fdf, bti=0xd503245f, btij=0xd503249f, paciasp=0xd503233f, autiasp=0xd50323bf, pacibsp=0xd503237f, ret=0xd65f03c0, retaa=0xd65f0bff)
for new, old, start in [x + (0,) for x in (('nop', 'sb'), ('isb', 'dsb'), ('nop', 'isb'), ('nop', 'bti'), ('btij', 'bti'))] + \
        [x + (s,) for s in (0, 100) for x in (('nop', 'paciasp'), ('autiasp', 'paciasp'), ('pacibsp', 'paciasp'), ('nop', 'autiasp'), ('paciasp', 'autiasp'), ('retaa', 'ret'))]:
    faults += [(f'Arm.Small: {new} for {old} from piece {start}', 'Arm.Small', swap(re.escape(word[old].to_bytes(4, 'little')), word[new].to_bytes(4, 'little'), start))]
faults += [(f'Arm.Small: {new} in padding that runs', 'Arm.Small', swap(b'([\xf9\xaa\x3d])\x1f\x20\x03\xd5', b'\\1' + word[new].to_bytes(4, 'little'))) for new in ('paciasp', 'autiasp', 'sb')]
faults += [(f'Arm.Small: prfm with another {what}', 'Arm.Small', swap(b'\x22\x01\x80\xf9', new)) for what, new in (('register', b'\x42\x01\x80\xf9'), ('offset', b'\x22\x05\x80\xf9'), ('level', b'\x20\x01\x80\xf9'), ('word: nop', b'\x1f\x20\x03\xd5'))]
with ThreadPoolExecutor(int(os.environ.get('JOBS', os.cpu_count() // 4 or 1))) as pool:
    for line in pool.map(run, [f for f in faults if re.search(os.environ.get('ONLY', ''), f[0])]): print(line, flush=True)
