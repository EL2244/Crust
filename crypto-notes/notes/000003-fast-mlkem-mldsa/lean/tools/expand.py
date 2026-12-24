#!/usr/bin/env python3
"""Writes the C files of Gen/Text: the targets, the portable files, api.c and sha3.c after clang's preprocessor, with offsetof evaluated by clang,
and the portable wipe function. --check compares instead of writing,
also with the text for macOS and, for the files that both architectures share, for AArch64."""
import os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
code, out = os.path.join(here, '../../code'), os.path.join(here, '../Gen/Text')
TARGETS = {'avx2': 'x86_64', 'avx512y': 'x86_64', 'avx512': 'x86_64', 'zen': 'x86_64', 'neon': 'aarch64', 'sha3': 'aarch64', 'v2': 'aarch64', 'apple': 'aarch64',
           'portable': 'x86_64', 'keccak_portable': 'x86_64', 'kem_portable': 'x86_64', 'dsa_portable': 'x86_64', 'dsa_sample_portable': 'x86_64',
           'api_x86': 'x86_64', 'api_a64': 'aarch64', 'init': 'x86_64'}
FILES = {'api_x86': 'api', 'api_a64': 'api', 'init': 'sha3'}


def expand(target, arch, system='linux-gnu'):
    with tempfile.TemporaryDirectory() as empty:
        for h in 'stddef stdint string'.split():
            open(f'{empty}/{h}.h', 'w')
        clang = ['clang', f'--target={arch}-{system}', '-O2', '-nostdinc', f'-I{empty}', f'-I{code}/include', f'-I{code}/c']
        text = subprocess.run(clang + ['-E', '-P', '-D_Alignas(n)=__attribute__((aligned(n)))', '-D_Static_assert(a,b)=asserted', '-Drestrict=',
                                       f'{code}/c/' + FILES.get(target, target if target.endswith('_portable') else f'target_{target}') + '.c'],
                              capture_output=True, text=True, check=True).stdout
        assert all(re.match(r'#pragma (GCC unroll|GCC diagnostic|clang attribute (push|pop)|clang diagnostic)', p) for p in re.findall(r'^#pragma .*', text, re.M))
        text = re.sub(r'^#pragma .*\n', '', text, flags=re.M).replace('asserted;', '')
        if target == 'dsa_portable':     # untyped memory gets the type by which this file uses it
            text = re.sub(r'^ *dsa_\w+_f fastpq_.*\n', '', text, flags=re.M).replace('void *scratch', 'int32_t *scratch')
            text = re.sub(r'(hint_c\d+_portable\()dsa_tail (\*out, const uint16_t \*offsets, const )dsa_tail', r'\1dsa_aimed \2uint16_t', text)
            text = re.sub(r'(hint\d+_portable\([^)]*)dsa_tail', r'\1dsa_aimed', text)
            text = re.sub(r'(verify_c\d+_portable\(|verify_row\d+_portable\([^)]*)dsa_tail', r'\1ready', text)
        uses = sorted(set(re.findall(r'offsetof\(\w+, \w+\)', text)))
        types = 'typedef __SIZE_TYPE__ size_t;' + ''.join(f'typedef __{s}INT{n}_TYPE__ {s.lower()}int{n}_t;' for s in ('', 'U') for n in (8, 16, 32, 64))
        types += 'void *memcpy(), *memset(), *memmove(); int memcmp();'
        probe = types + re.sub('offsetof', '__builtin_offsetof', text) + ''.join(f'\nsize_t probe{i} = __builtin_{u};' for i, u in enumerate(uses))
        ir = subprocess.run(clang + ['-w', '-x', 'c', '-S', '-emit-llvm', '-O0', '-o', '-', '-'], input=probe, stdout=subprocess.PIPE, text=True, check=True).stdout
        for i, u in enumerate(uses):
            text = text.replace(u, '(size_t)' + re.search(rf'@probe{i} = .* i64 (\d+)', ir)[1])
    return '#include <stddef.h>\n#include <stdint.h>\n#include <string.h>\n' + text


def wipe():
    return '#include <stddef.h>\n#include <string.h>\n' + re.search(r'^[^\n]*void fastpq_edge_wipe_portable.*?^}\n', open(f'{code}/c/api.c').read(), re.M | re.S)[0]


for target, arch in list(TARGETS.items()) + [('wipe_portable', None)]:
    text, path = expand(target, arch) if arch else wipe(), f'{out}/{target}.c'
    if '--check' in sys.argv:
        assert open(path).read() == text, path
        assert not arch or text == expand(target, arch, 'apple-macos'), path
        assert not arch or not (target.endswith('portable') or target == 'init') or text == expand(target, 'aarch64'), path
    else:
        open(path, 'w').write(text)
