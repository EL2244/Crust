#!/usr/bin/env python3
"""extensions.py x86|a64 [TARGET=EXTENSIONS]: GNU as assembles the routines that each target reaches with only the extensions that c/cpu.c tests for it.
On x86-64 ibt is allowed as well, for endbr64, which cpu.c does not test: it executes as a no-op on processors without CET."""
import glob, os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
avx2 = 'generic64+ibt+popcnt+bmi+bmi2+avx2'
wide = avx2 + '+avx512f+avx512dq+avx512bw+avx512vl'
full = wide + '+avx512vbmi+avx512_vbmi2+avx512_vnni'
dit = 'enter_dit enter_dit_sb leave_dit leave_neon'
TARGETS = {'x86': {'portable': ('generic64+ibt', 'enter_x86 leave_sse2'), 'avx2': (avx2, 'enter_x86 leave_avx2'), 'avx512y': (wide, 'enter_x86 leave_avx512'),
                   'avx512': (full, 'enter_x86 leave_avx512'), 'zen': (full, 'enter_x86 leave_avx512')},
           'a64': {'neon': ('armv8-a', dit), 'sha3': ('armv8.2-a+sha3', dit), 'v2': ('armv8.2-a+sha3', dit), 'apple': ('armv8.2-a+sha3', dit)}}[sys.argv[1]]
arch, cc = ('x86_64', 'gcc') if sys.argv[1] == 'x86' else ('aarch64', os.environ.get('CC', 'aarch64-linux-gnu-gcc'))
code = {}
for f in glob.glob(f'{here}/../../code/asm/{arch}/*.S'):
    code.update((m[1], m[0]) for m in re.finditer(r'^FASTP_(?:LOCAL|STATIC) (\w+)\n.*?^FASTP_END.*?\n', open(f).read(), re.M | re.S))
bad, reached = 0, set()
for target, (march, edge) in TARGETS.items():
    march = dict(a.split('=') for a in sys.argv[2:]).get(target, march)
    names, new = set(), set(re.findall(r'\w+', re.sub(r'^\w.*;$', '', open(f'{here}/../Gen/Text/{target}.c').read(), flags=re.M))) | {'fastpq_edge_' + e for e in edge.split()}
    while new := new & code.keys() - names:
        names |= new
        new = {w for n in new for w in re.findall(r'\w+', code[n])}
    text = f'#include "fastp_asm{"_a64" * (arch == "aarch64")}.h"\n.text\n' + ''.join(code[n] for n in sorted(names))
    r = subprocess.run([cc, '-c', f'-I{here}/../../code/asm/include', '-Wa,-march=' + march, '-xassembler-with-cpp', '-o', '/dev/null', '-'], input=text, text=True, capture_output=True)
    print(f'  {target}: {len(names)} routines, {march}, {r.stderr.count("Error")} lines rejected')
    bad |= r.returncode or not names
    reached |= names
print(f'  {len(code.keys() - reached)} of {len(code)} routines are in no target', *sorted(code.keys() - reached))
sys.exit(bad)
