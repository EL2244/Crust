#!/usr/bin/env python3
"""census.py DIR: every program of a registry passes the mechanical check of Theorem B11 (census.h of proof-node, run
whenever a program is loaded), and a mutant of the program for each of its rules is refused by that rule."""
import os, struct, subprocess, sys
from array import array
from program import Program
from registry import HERE, TREE
import atexit, shutil, tempfile
TMP = tempfile.mkdtemp(); atexit.register(shutil.rmtree, TMP)
os.chdir(sys.argv[1])


def load(n, pg):
    a = open(n + '.fm').read()
    assert f' {n}.pg\n' in a, n
    a = a.replace(f' {n}.pg\n', f' {pg}\n', 1)
    open(TMP + '/census.fm', 'w').write(a)
    return subprocess.run([HERE + '/bin/step', 'f', TMP + '/census.fm'], capture_output=True, text=True).stdout.strip()


print('programs that pass:', sum('census' not in load(n, n + '.pg') for n in TREE), 'of', len(TREE))
P = Program('class3.pg')
ops = list(P.ops())
first = lambda f, k=0: [(i, p) for i, p in ops if f(p)][k]
row = lambda i, p: P.op[i + len(p) + 1]   # the slot of the row after an operation
(i1, read), (i2, read2) = first(lambda p: p[0] == 1 and p[2] == 16, 5), first(lambda p: p[0] == 1 and p[2] == 16, 6)
i3, nonce = first(lambda p: p[0] == 1 and p[2] < 16)
(i4, test), (i5, test2) = [b for a, b, c in zip(ops, ops[1:], ops[2:]) if a[1][0] == b[1][0] == 2 and a[1][3] < 2**32 - 1 and b[1][2:4] == array('I', [1, 2**32 - 1])][:2]
i6, define = first(lambda p: p[0] == 2 and p[2] == 2 and p[3] < 2**32 - 1)
own = next(e for e in range(P.fo[P.Cf[define[1]]], P.fo[P.Cf[define[1]] + 1]) if P.atom[3 * P.ent[2 * e] + 2] == define[3])
(i7, div), (i8, mux), (i9, call), (i10, claim) = (first(lambda p: p[0] == k, 3) for k in (4, 5, 6, 7))
public = next(k for k in range(P.nphi) if P.phi[2 * k] > 52)
long_ = next(f for f in range(div[4]) if P.fo[f + 1] - P.fo[f] > 1)
plain = next(f for f in range(1, mux[2]) if P.form(f)[0][1:] == (0, 1) and len(P.form(f)) == 1)
pair = P.fo[P.B[row(i8, mux)]]   # the entries for the two words of a selection
factor = next(f for f in P.clm[10 * claim[1] + 2:10 * claim[1] + 10] if f < 2**32 - 1)
for rule, what, edits in (
        (1, 'sizes', [(None, 2, 8)]), (2, 'an index out of range', [('ent', 0, P.natom)]),
        (3, 'two words in one place', [('loc', read[1], P.loc[read2[1]])]), (4, 'a term read from another place', [('atom', 3, P.atom[3] ^ 1)]),
        (5, 'bits of a public word', [('phi', 2 * public + 1, 1)]), (6, 'a word defined twice', [('op', i2 + 1, read[1])]),
        (7, 'a form used before its words', [('op', i6 + 4, 1)]), (8, 'a short input not padded', [('op', i3 + 2, nonce[2] + 1)]),
        (9, 'a slot in two constraints', [('op', i5 + 1, test[1])]), (10, 'a defined word with a coefficient', [('ent', 2 * own + 1, 1)]),
        (11, 'a quotient without its constraint', [('B', row(i7, div), 0)]),
        (12, 'a quotient that may be 0/0', [('op', i7 + 2, long_), ('Cf', row(i7, div), long_)]),
        (13, 'a selector that is no bit', [('op', i8 + 2, plain)]), (14, 'a selection without its constraint', [('A', row(i8, mux), 0)]),
        (15, 'a call under other constants', [('ct', call[1] & -8, 0)]), (16, 'a claim on another value', [('clm', 10 * claim[1] + 1, 0)]),
        (17, 'a value beside the claims', [('X', P.voff + P.nclm, 1)]),
        (4, 'a place outside the table', [('atom', 3, P.atom[3] | 1 << 20)]),
        (12, 'a quotient by the empty form', [('op', i7 + 3, 0), ('B', row(i7, div), 0)]),
        (14, 'a selection with one word twice', [('ent', 2 * pair + 2, P.ent[2 * pair])]),
        (17, 'a factor whose end wraps', [('fac', 3 * factor + 1, 2**32 - P.fac[3 * factor + 2])])):
    b = bytearray(P.b)
    for s, i, v in edits:
        struct.pack_into('<I', b, (P.at[s] if s else 0) + 4 * i, v)
    open(TMP + '/census.pg', 'wb').write(b)
    print(f'rule {rule}, {what}:', load('class3', TMP + '/census.pg').replace(TMP + '/census.pg: census', 'refused by'))
