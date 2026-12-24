#!/usr/bin/env python3
"""Deletes one check at a time from the two verifiers, rebuilds, and names the tests that then accept more than before.

Given the comparison of the skipped set with the challenge, its size and the number of zeros imply one another."""
import os, re, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
GATES = '''gcc -O1 -march=native -fno-strict-aliasing -w -DSB=16 -c commitment.c &&
clang++ -O1 -march=native -fno-integrated-as -fno-strict-aliasing -std=c++17 -w -DBUILD='"test"' gates.cpp commitment.o -o gates &&
./gates test 8 && ./gates cheat 32 && ./gates misuse 2'''
STREAM = 'gcc -O2 -DX86 -w -DSPEC=1 -DBUILD=2 stream.c -o stream && ./stream 16'

# name, folder, and the edits (file, text, replacement)
gate = lambda name, file, *texts: (name, 'gates', [(file, t, '') for t in texts])
DELETIONS = [
    ('none', 'gates', []),
    gate('parameters', 'gates.cpp', 'if (memcmp(&x.par, &params, 16)) return false;'),
    gate('range of the fee', 'gates.cpp', 'if ((u64)x.misc[0] >> 51) return false;'),
    gate('range of the era', 'gates.cpp', 'if ((u64)x.misc[1] >> 56) return false;'),
    gate('digest of the table', 'gates.cpp', 'if (!table_matches(x)) return WRONG_TABLE;'),
    gate('unused cells', 'gates.cpp', 'if (memcmp(up + 1309, up + 1332, 48) || memcmp(up + 1313, up + 1332, 48)) return 7;'),
    ('grinding at zeta', 'gates', [('gates.cpp', 'if (!P) return 6;', 'if (!P) break;')]),
    gate('size of the skipped set', 'commitment.c', 'if (__builtin_popcountll(pf->sk) != zz) return 8;'),
    gate('number of zeros', 'commitment.c', 'if (!(g >> *nonce % 16 & 1)) return 1;'),
    gate('both of these', 'commitment.c', 'if (__builtin_popcountll(pf->sk) != zz) return 8;', 'if (!(g >> *nonce % 16 & 1)) return 1;'),
    gate('skipped set against the challenge', 'commitment.c', 'if (sk != pf->sk) return 5;'),
    gate('padding word', 'commitment.c', 'if (pf->pd) return 8;'),
    gate('unsent bytes', 'commitment.c', 'if (memcmp(&c, pf, sizeof c)) return 7;'),
    gate('last claim', 'commitment.c', 'if (v) return 1;'),
    gate('Root', 'commitment.c', 'if (memcmp(h, pf->root, 32)) return 2;'),
    gate('Chk', 'commitment.c', 'if (memcmp(h, pf->hv, 32)) return 3;'),
    gate('Opn', 'commitment.c', 'if (memcmp(h, pf->hy, 32)) return 4;'),
    ('none', 'streaming', []),
    ('length', 'streaming', [('verifier.h', 'if (len != 8 + 98 * NT + 12 * NG + 5 + 32 * NT) return 0;', '')]),
    ('public key', 'streaming', [('verifier.h', 'if ((p[i] & EV) != pk[4 + i]) return 0;', ';')]),
    ('unused bits of the challenge', 'streaming', [('verifier.h', 'memcmp(c, D, 20)', 'memcmp(c, D, 18)')]),
    ('role tag', 'streaming', [('stream.c', 'ab(st, m, 1, ROLE, 0);', 'ab(st, m, 1, 0, 0);')]),
    ('first check', 'streaming', [('stream.c', 'if (!(j & 1)) ab(st, h, j, 0, 2);', 'F (i, 8) p[i] = 0;\nif (!(j & 1)) ab(st, h, j, 0, 2);')]),
    ('second check', 'streaming', [('stream.c', 'ab(st, z, VARIANT, 0, 3);', 'F (i, 16) z[i] &= ~255;\nab(st, z, VARIANT, 0, 3);')]),
    ('equation of the zero bit', 'streaming', [('stream.c', 'my(z);\n    F (i, 16) t[i] ^= z[i];', 'F (i, 16) z[i] = 0;'),
                                               ('stream.c', 'F (i, 16) s[i] &= b;', 'F (i, 16) s[i] = 0;')]),
]


def counts(folder, edits):
    """The numbers that the tests print, each under the words before it."""
    work = tempfile.mkdtemp(dir=HERE)
    try:
        for f in os.listdir(f'{HERE}/{folder}'):
            if f.endswith(('.c', '.cpp', '.h')):
                shutil.copy(f'{HERE}/{folder}/{f}', work)
        for f, old, new in edits:
            text = open(f'{work}/{f}').read()
            assert text.count(old) == 1, old
            open(f'{work}/{f}', 'w').write(text.replace(old, new))
        out = subprocess.run(GATES if folder == 'gates' else STREAM, shell=True, cwd=work, capture_output=True, text=True, check=True).stdout
    finally:
        shutil.rmtree(work)
    found = {}
    for line in out.splitlines():
        if folder == 'gates':
            m = re.match(r'(.*?):? (accepted|witness opened) (\d+)', line)
            if m: found[m[1]] = int(m[3])
            m = re.search(r'altered table refused by both (\d+)', line)
            if m: found['altered table'] = -int(m[1])
        elif not line.startswith('faults'):
            line = re.sub(r' ?\(.*?\)', '', line.split(': ')[-1])
            found.update((k.strip(), int(n)) for k, n in re.findall(r'([a-z][a-z 1]*?) (\d+)(?=,| [a-z]|$)', line.replace('in 1 tree', 'in one tree')))
    return found


with ThreadPoolExecutor(int(os.environ.get('NP', 3))) as pool:
    results = list(pool.map(lambda d: counts(*d[1:]), DELETIONS))
for (name, folder, edits), got in zip(DELETIONS, results):
    if not edits:
        base = got
        print(folder)
        continue
    slack = lambda k: 6 if re.search('adaptive|inconsistent|tree', k) else 0  # these cheats pass by chance, too
    print(f'  {name}:', ', '.join(k for k in got if got[k] > base[k] + slack(k)) or 'no test')
