"""Writes the modules that prove the Keccak routines."""
import glob
import hashlib
import os
import re

POOL = {'avx2': 'sideBySide 4', 'avx512y': 'sideBySide 4', 'avx512': 'sideBySide 8', 'zen': 'sideBySide 8',
        'neon': 'neon', 'sha3': 'sha3', 'v2': 'sha3', 'apple': 'apple'}
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
os.makedirs('Proof/Keccak/Routines', exist_ok=True)
for old in glob.glob('Proof/Keccak/Routines/**/*.lean', recursive=True):
    os.remove(old)
title = lambda name: ''.join(w.capitalize() for w in name.split('_'))


def write(module, imports, lines, part=''):
    path = f'Proof/Keccak/Routines/{module}{part}.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, 'w').write(
        'import Proof.Keccak.Cert\n' + ''.join(f'import {i}\n' for i in imports) + f'namespace PQ.Keccak.{module}\nopen PQ.Code\n' +
        '\n'.join(lines) + f'\nend PQ.Keccak.{module}\n')


claims = []
for path in sorted(glob.glob('../code/asm/*/keccak_*.S')):
    t, a64 = os.path.basename(path)[7:-2], 'aarch64' in path
    code = f'Keccak{t.capitalize()}'
    text, libraries = open(path).read(), {}
    inner = dict(re.findall(r'FASTP_STATIC (\w+)\n(.*?)FASTP_END', text, re.S))
    bodies = dict(re.findall(r'FASTP_LOCAL (\w+)\n(.*?)FASTP_END', text, re.S))
    inner.update((f, bodies.pop(f)) for f in set(re.findall(r'  bl (\w+)', text)))
    for f in inner:
        write(title(f), [f'Proof.Code.{code}'], [f'keccak_function piece keccak_{t} "{f}"' + ' framed' * a64])
    for symbol, body in bodies.items():
        if '_absorb_' in symbol:  # entered from one136 and one168
            continue
        body += ''.join(bodies[f] for f in re.findall(r'  b (fastpq\w+)', body))
        kind, n = re.fullmatch(r'fastpq_keccak_([a-z]+)(\d*)_' + t, symbol).groups()
        called = (re.findall(r'(?:callq|  bl) (\w+)', body) or [None])[0]
        stack = sum(map(int, re.findall(r'sub sp, sp, #(\d+)', body))) if a64 else \
            8 * (body.count('pushq') + (1 + inner[called].count('pushq') if called else 0))
        pool, p, name, n = f'({POOL[t]})', f'keccak_{t}', symbol[14:], int(n)
        head, lines, imports = f'{p} "{symbol}"', [], [f'Proof.Code.{code}']
        if kind == 'seed':
            claim = f'Seeds {head} {POOL[t][-1]} {n}'
            find, end = (f'keccak_masks_{x} masks {head} {POOL[t][-1]} {n}' for x in ('find', 'end'))
            evaluate = lambda j, k: f'kernel_part {j} {k} ' + ' '.join(f'masks.rate{r}.checked' for r in (0, 72, 136, 168))
            lines = [find, evaluate(0, 1), end, f'theorem holds : {claim} := masks.holds']
            if POOL[t][-1] == '8':  # 256 masks
                write(title(name), imports, [find], '/Found')
                for j in range(4):
                    write(title(name), [f'Proof.Keccak.Routines.{title(name)}.Found'], [evaluate(j, 4)], f'/Part{j}')
                imports, lines = [f'Proof.Keccak.Routines.{title(name)}.Part{j}' for j in range(4)], lines[2:]
        else:
            flag, lost = str(a64).lower(), '[]'
            if n == 1 and t == 'avx2':
                pool, lost = 'withSpare', "(List.range' 100 25)"
            if n == 1 and t == 'apple':
                lost = '(apple.places 1)'
            sig, want, claim, lemma, cases = {
                'run': (f'runSig {pool} {stack} {n} {lost}', f'runWant {pool} {n} {lost}', f'Runs {head} {pool} {stack} {n} {lost}',
                        'run_eval', [f'{c} {s}' for c in range(1, 6) for s in (136, 168)]),
                'chain': (f'chainSig {pool} {stack} {n} {lost}', f'chainWant {pool} {n} {lost}',
                          f'Chains {head} {pool} {stack} {n} {lost}', 'chain_eval', [str(c) for c in range(1, 13)]),
                'one': (f'oneSig {flag} {stack} {n // 8}', f'oneWant {flag} {n // 8}', f'Absorbs {head} {flag} {stack} {n // 8}',
                        'one_eval', [str(c) for c in range(1, 13)])}[kind]
            first, after = f'({sig} {cases[0]}) ({want} {cases[0]})', ''
            if called:  # routines that use the same number of states of a function share its summary
                library = title(called) + f'For{n if n < 9 else 1}'
                if library not in libraries:
                    libraries[library] = 1
                    write(library, [f'Proof.Keccak.Routines.{title(called)}'], [f'keccak_library pieces {title(called)}.piece {head} {first}'])
                imports, after = [f'Proof.Keccak.Routines.{library}'], f' after {library}.pieces'
            else:
                top = re.search(r'L\w+_(round|first)(?=:)', body)[0]
                label = (re.search(r'  b (L\w+_second)', body) or [top, top])[1]
                for i in range(2 if '_half:' in body else 1):  # the loop runs twice a block, from two rows of its table
                    lines += [f'keccak_loop loop{i} {head} "{label}" "{top}" ({sig} {cases[0]}){after}',
                              f'keccak_library pieces{i} loop{i} {head} {first}{after}']
                    after = f' after pieces{i}'
            lines += [f'keccak_routine case{i} {head} ({sig} {c}) ({want} {c}){after}' for i, c in enumerate(cases)]
            lines += [f'theorem holds : {claim} := by',
                      f'  simp only [{claim.split()[0]}, {"" if kind == "run" else "counts, "}List.forall_mem_cons, List.not_mem_nil, '
                      f'false_imp_iff, implies_true, and_true{", and_assoc" if kind == "run" else ""}]',
                      '  exact ⟨' + ', '.join(f'restate case{i}.holds fun x => {lemma} x ..' for i in range(len(cases))) + '⟩']
            for flags, skipped in {'_no1:': ((1, '[0]'), (2, '[1]'), (3, '[0, 1]')), '_none:': ((1, '[0, 1]'),)}.get(
                    (re.findall(r'_no1:|_none:', body) or [''])[0], ()):
                more = f'Skips {head} {pool} {stack} {n} {flags} {skipped}'
                write(title(f'{name}_skip{flags}'), imports + ['Proof.Keccak.Skips'], [
                    f'keccak_routine case{i} {head} (skipSig {pool} {stack} {n} {flags} {c}) (skipWant {pool} {n} {skipped} {c}){after}'
                    for i, c in enumerate(cases)] + [f'theorem holds : {more} := Skips.of <| by', lines[-2].replace('Runs, ', ''),
                    '  exact ⟨' + ', '.join(f'case{i}.holds' for i in range(len(cases))) + '⟩'])
                claims.append((title(f'{name}_skip{flags}'), f'{name}_skip{flags}', more))
        module = title(name)
        write(module, imports, lines)
        claims.append((module, name, claim))
