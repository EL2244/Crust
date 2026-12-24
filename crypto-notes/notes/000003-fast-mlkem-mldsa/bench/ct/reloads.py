#!/usr/bin/env python3
"""reloads.py [-v]: prints reloads.tsv, the loads in the compiled C of an operation whose result becomes an address (x86-64, gcc and clang), without loads.awk.

A load of eight bytes into a general register counts if the register, or a copy or sum of it, is next used in an address or passed to a
routine. The count is static and covers the compiled functions that the operation reaches. The second count is of the saved registers that
those functions restore before returning to compiled code. kem_more, which runs when a matrix entry needs a fourth block, is left out."""
import os, re, subprocess as sp, sys

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code')
ARGUMENTS, SCRATCH = {'rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9'}, {'rax', 'r10', 'r11'}
wide = lambda r: re.sub(r'^e', 'r', re.sub(r'(?<=\d)[dwb]$', '', r))


def functions(path):
    f = {}
    for line in sp.check_output(['objdump', '-dr', '--no-show-raw-insn', path], text=True).split('\n'):
        if m := re.fullmatch(r'\w+ <(.+)>:', line):
            body = f[m[1]] = []
        elif m := re.match(r'\s+\w+: R_X86_64_PLT32\s+(\w+)', line):
            body[-1] = body[-1].split()[0] + f' <{m[1]}>'
        elif m := re.match(r'\s+\w+:\t(.*)', line):
            body.append(' '.join(m[1].split('#')[0].split()))
    return f


def becomes_address(body, i, register):
    held = {register}
    for text in body[i + 1:]:
        op, _, rest = text.partition(' ')
        inside = {r for m in re.findall(r'\((.*?)\)', rest) for r in re.findall(r'%(\w+)', m)}
        if op == 'call' or op == 'jmp' and '+0x' not in rest:
            if held & ARGUMENTS:
                return True
            held -= SCRATCH
        elif op != 'lea' and held & inside:
            return True
        elif m := re.fullmatch(r'(.*),%(\w+)', rest):
            sources, target = {wide(r) for r in re.findall(r'%(\w+)', m[1])}, wide(m[2])
            if held & sources:
                held |= {target} if re.match('mov|lea|add|sub|and|or|cmov', op) else set()
            elif re.match('mov|lea', op) or op == 'xor' and target in sources:
                held -= {target}
        if not held or op == 'ret':
            return False
    return False


print('compiler\ttarget\toperation\tloads\trestored registers')
for cc in 'gcc', 'clang':
    sp.run(f'make -s -j4 CC={cc} OUT=build/plain-{cc} PLAIN_LOADS=1', shell=True, check=True, cwd=CODE)
    version = cc + ' ' + sp.check_output([cc, '-dumpversion'], text=True).strip().split('.')[0]
    for target in 'zen', 'avx512', 'avx512y', 'avx2':
        f = functions(f'{CODE}/build/plain-{cc}/target_{target}.o')
        for name in 'mlkem768_keygen mlkem768_encaps mlkem768_decaps mlkem768_encaps_prepared mlkem768_decaps_prepared ' \
                    'mldsa65_keygen mldsa65_sign mldsa65_sign_prepared'.split():
            entry = f'fastpq_{name}_{target}'
            reached, todo = set(), [entry]
            while todo:
                if (g := todo.pop()) in f and g not in reached and not g.startswith('kem_more'):
                    reached.add(g)
                    todo += [m[1] for text in f[g] if (m := re.fullmatch(r'(?:call|j\w+) .*<([\w.]+)>', text))]
            loads = [(g, t) for g in sorted(reached) for i, t in enumerate(f[g])
                     if (m := re.fullmatch(r'mov (?!.*%rip).*\),%(r\w+)', t)) and wide(m[1]) == m[1] and becomes_address(f[g], i, m[1])]
            pops = sum(t.startswith('pop') for g in reached - {entry} for t in f[g])
            print(version, target, name, len(loads), pops, *(loads if '-v' in sys.argv else ()), sep='\t')
