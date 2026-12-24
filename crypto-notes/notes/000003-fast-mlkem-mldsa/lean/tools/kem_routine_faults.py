#!/usr/bin/env python3
"""Seeds faults in ML-KEM routines; each must be refused. Run in lean/ after building Proof.Kem.Claims and Proof.Lanes.Command."""
import concurrent.futures, glob, os, re, subprocess, sys

# name, file, module, pattern, replacement; the first match in the routine, or after a data label (label:)
FAULTS = [
    ('q', 'avx2', 'pack12', r'Lkem_avx2_table:0x1, 0xd, 0x1, 0xd', '0x3, 0xd, 0x1, 0xd'),
    ('shift of the quotient', 'avx2', 'pack12', r'vpsraw \$10', 'vpsraw $9'),
    ('reduction left out', 'avx2', 'pack12', r'vpsubw (%ymm\d+), (%ymm\d+), (%ymm\d+)', r'vmovdqa \2, \3'),
    ('sum for difference', 'avx2', 'forward', r'vpsubw', 'vpaddw'),
    ('one term less', 'avx2', 'key_row3', r'vpaddd (%ymm\d+), (%ymm\d+), (%ymm\d+)', r'vmovdqa \2, \3'),
    ('test not strict', 'avx512', 'unpack12', r'vpcmpuw \$6', 'vpcmpuw $5'),
    ('a block left out', 'avx512', 'select3', r'  vpternlogd [^\n]*\n', ''),
    ('rounding left out', 'avx512y', 'compress10', r'vpmulhrsw', 'vpmulhw'),
    ('root', 'neon', 'to_order', r'Lkem_neon_to_order_factors:0x426', '0x427'),
    ('companion of a root', 'neon', 'to_order', r'Lkem_neon_to_order_factors:0x28d5', '0x18d5'),
    ('reduction left out', 'neon', 'middle', r'  mls [^\n]*\n', ''),
    ('inverse of q', 'neon', 'row4', r'Lkem_neon_row4:0xff, 0xc', '0xfd, 0xc'),
    ('shift of the quotient', 'neon', 'finish_u10', r'(ssra [^\n]*)#11', r'\1#10'),
    ('table of noise', 'neon', 'finish_v4', r'Lkem_neon_finish_v4:0x10, 0x20', '0x10, 0x10'),
    ('store too far', 'neon', 'pack12', r'#96', '#112'),
]


def seed(text, routine, pattern, new):
    where, colon, rest = pattern.partition(':')
    if colon and where.startswith('L'):
        start, end, pattern = text.index('\n' + where + ':'), len(text), rest
    else:
        start, end = text.index(f'FASTP_LOCAL {routine}\n'), text.index(f'FASTP_END {routine}\n')
    part, n = re.subn(pattern, new, text[start:end], count=1)
    return text[:start] + part + text[end:] if n else None


def run(job):
    i, (name, file, module, pattern, new) = job
    line = lambda suffix, word: re.search(rf'^{word} .*$', open(f'Proof/Kem/Run/{file}/{module}{suffix}.lean').read(), re.M)[0]
    good = glob.glob(f'../code/asm/*/kem_{file}.S')[0]
    text = open(good).read()
    bad = text if pattern is None else seed(text, line('', 'routine').split('"')[1], pattern, new)
    if bad is None:
        return f'{file} {module}, {name}: NOT SEEDED'
    path, test = good[:-2] + f'_fault{i}.S', f'.lake/kemfault{i}.lean'
    open(path, 'w').write(bad)
    open(test, 'w').write('import TCB.Observer\nimport Proof.Routine.Extract\nimport Proof.Kem.Claims\nimport Proof.Lanes.Command\nnamespace PQ.Kem\n'
                          f'{"a64" if file == "neon" else "x86"}_program bad "../{path}" seen_by PQ.observer\nready bad\n' +
                          line('', 'routine').replace(f'Code.kem_{file}', 'bad') + '\n' + line('Lanes', 'lanes') + '\nend PQ.Kem\n')
    try:
        r = subprocess.run(['lake', 'lean', test], capture_output=True, text=True)
    finally:
        os.remove(path), os.remove(test)
    first = re.search(r':(\d+):\d+: error: (.*)', r.stdout)
    said = 'ACCEPTED' if r.returncode == 0 else {'8': 'refused (run): ', '9': 'refused (claim): '}.get(first and 'timeout' not in first[2] and first[1], 'ERROR ') + \
        (first[2] if first else r.stderr)[:90]
    return f'{file} {module}, {name}: {said}'


jobs = [('control', f, m, None, None) for f, m in sorted({f[1:3] for f in FAULTS})] + FAULTS
with concurrent.futures.ThreadPoolExecutor(14) as pool:
    out = list(pool.map(run, enumerate(jobs)))
print('\n'.join(out))
faults, controls = [': refused' in o for o in out if ', control:' not in o], [o.endswith(': ACCEPTED') for o in out if ', control:' in o]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
