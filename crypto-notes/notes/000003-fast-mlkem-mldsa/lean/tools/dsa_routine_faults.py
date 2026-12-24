#!/usr/bin/env python3
"""Seeds faults in ML-DSA routines; each must be refused. Run in lean/ after tools/dsa_modules.py and lake build Proof.Dsa.Claims.Terms."""
import concurrent.futures, glob, os, re, subprocess, sys

# name, target, module, pattern, replacement; the first match in the routine
FAULTS = [
    ('eta', 'neon', 'pack_eta4', r'#4\n', '#5\n'),
    ('bound of the test', 'neon', 'windows4', r'#8\n', '#9\n'),
    ('complement', 'neon', 'windows4', r'#136', '#137'),
    ('step', 'neon', 'aim44', r'(ushll2 [^\n]*)#0', r'\1#1'),
    ('mask', 'neon', 'prepare_t0', r'#8191', '#4095'),
    ('bound of the test', 'neon', 'r0_44_0', r'#59234', '#59235'),
    ('bound of the test', 'neon', 'z_44_0', r'#65378', '#65379'),
    ('beta + 1', 'neon', 'z_44_0', r'#79\n', '#78\n'),
    ('bound of the hint', 'neon', 'hint65_0', r'#65024', '#65023'),
    ('sum for difference', 'avx2', 'r0_44_0', r'vpsubd', 'vpaddd'),
    ('shift of the field', 'avx512', 'z_65_0', r'vpsllq \$4', 'vpsllq $8'),
    ('test not strict', 'avx512', 'hint44_0', r'vpcmpd \$6', 'vpcmpd $5'),
]


def run(job):
    i, (name, target, module, pattern, new) = job
    at = f'Proof/Dsa/{target}/{module}'
    text, *more = [open(f).read() for f in sorted(glob.glob(f'{at}/*.lean')) + [f'{at}.lean']]
    text += ''.join(re.sub(r'^import .*\n', '', t, flags=re.M) for t in more)
    file, symbol = re.search(r'^routine \S+ Code\.(\S+) "(\S+)"', text, re.M).groups()
    good = glob.glob(f'../code/asm/*/{file}.S')[0]
    code = open(good).read()
    if pattern:
        start, end = code.index(f'FASTP_LOCAL {symbol}\n'), code.index(f'FASTP_END {symbol}\n')
        part, n = re.subn(pattern, new, code[start:end], count=1)
        if not n:
            return f'{target} {module}, {name}: NOT SEEDED'
        code = code[:start] + part + code[end:]
    path, test = good[:-2] + f'_fault{i}.S', f'.lake/dsafault{i}.lean'
    program = f'open Isa.Core Isa.X86\n{"a64" if "aarch64" in good else "x86"}_program bad "../{path}" seen_by PQ.observer\nready bad\nroutine '
    open(path, 'w').write(code)
    open(test, 'w').write(text.replace(f'import Proof.Code.{file}\n', 'import TCB.Observer\nimport Proof.Routine.Extract\n').replace('\nroutine ', '\n' + program, 1).replace(f'Code.{file}', 'bad'))
    try:
        r = subprocess.run(['lake', 'lean', test], capture_output=True, text=True)
    finally:
        os.remove(path), os.remove(test)
    first = re.search(r'error: (.*)', r.stdout)
    return f'{target} {module}, {name}: ' + ('ACCEPTED' if r.returncode == 0 else
                                             'refused: ' + first[1][:90].rstrip(':') if first and 'not met' in first[1] else 'ERROR ' + (r.stdout + r.stderr)[:200])


jobs = [('control', t, m, None, None) for t, m in sorted({f[1:3] for f in FAULTS})] + FAULTS
with concurrent.futures.ThreadPoolExecutor(10) as pool:
    out = list(pool.map(run, enumerate(jobs)))
print('\n'.join(out))
faults, controls = [': refused' in o for o in out if ', control:' not in o], [o.endswith(': ACCEPTED') for o in out if ', control:' in o]
print(f'{sum(faults)} of {len(faults)} faults refused, {sum(controls)} of {len(controls)} controls accepted')
sys.exit(not all(faults + controls))
