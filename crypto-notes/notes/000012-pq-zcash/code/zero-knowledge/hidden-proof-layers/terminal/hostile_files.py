#!/usr/bin/env python3
# hostile_files.py program shape input list : changes one parameter of a shape at a time, to the prover's advantage,
# and shows whether the loader takes the file, whether a proof under it is accepted, and what bounds/round_errors.py says.
import os
import re
import subprocess as sp
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TERMINAL, ROUNDS = HERE + '/../bin/terminal', HERE + '/../bounds/round_errors.py'
program, shape, block, listed = sys.argv[1:5]
lines = [l for l in open(shape).read().splitlines() if l[0] != '#']
less, half, twice = (lambda x: x - 1), (lambda x: x // 2), (lambda x: 2 * x)
tenth_less = lambda x: x * 9 // 10


def number(line, name, change):
    return line, '%s in line %d' % (name, line), lambda s: re.sub(r'\b%s=(\d+)' % name, lambda m: '%s=%d' % (name, change(int(m[1]))), s)


def text(line, old, new, name):
    return line, '%s in line %d' % (name, line), lambda s: re.sub(old, new, s)


def tag(field, name, change):
    def edit(s):
        v = re.search(r'kl=([\d,]+)', s)[1].split(',')
        w = v[:field] + [str(change(int(v[field])))] + v[field + 1:]
        return s.replace(','.join(v), ','.join(w))
    return 0, name + ' of the first tag level', edit


CHANGES = [number(0, 'lam', lambda x: 120), number(0, 'R', half), number(0, 'deg', half), number(0, 'V', twice),
           tag(2, 't', less), tag(3, 'j', half), tag(4, 'e', half), tag(5, 'N', twice), tag(6, 'B', half)]
for layer in range(1, len(lines)):
    CHANGES += [number(layer, 'q', less), number(layer, 'a', tenth_less), number(layer, 't', half), number(layer, 'thrq', twice),
                number(layer, 'thrgam', lambda x: 0), number(layer, 'thrpin', lambda x: 0), number(layer, 's', lambda x: 96),
                text(layer, r'm0=[\d,]+', 'm0=2', 'a reducible polynomial'), text(layer, r'\bdep=(\d+)x(\d+)', r'dep=\1x\2,8', 'trees of unequal depths')]
CHANGES += [number(1, x, less) for x in ('jq', 'jnp')] + [number(1, x, tenth_less) for x in ('ja0', 'jd', 'jD')]
CHANGES += [number(1, x, lambda x: 4 * x) for x in ('thrjp', 'thrjf', 'thrjq')]
CHANGES += [text(1, r'jdep=(\d+)x(\d+)', r'jdep=\1x\2,8', 'first trees of unequal depths'), text(1, ' zk=1', '', 'no mask'),
            number(1, 't0', half), number(1, 'dz', twice),
            number(1, 'nodes', twice), number(1, 'jnodes', twice), number(2, 'sy', half), text(2, 'sch=1,2,', 'sch=', 'three rounds left out'),
            text(3, 'sch=4,8,4,8', 'sch=4,8,4,4', 'four rounds left out'), text(3, r'l0=[\d.]+', 'l0=100', 'l0'), text(3, r'l2=[\d.]+', 'l2=100', 'l2'),
            number(3, 'maxpath', twice), (3, 'a less by one in line 3', number(3, 'a', less)[2])]
run = lambda *a: sp.run(a, capture_output=True, text=True, timeout=600)
loaded = accepted = weak = 0
for line, name, edit in CHANGES:
    changed = lines[:line] + [edit(lines[line])] + lines[line + 1:]
    assert changed != lines, name
    open('hostile.txt', 'w').write('\n'.join(changed) + '\n')
    if run(TERMINAL, 'm', 'hostile.img', '1', '1', '1', program, 'hostile.txt', shape).returncode:
        print(name + ': refused by the loader')
        continue
    ok = ' accepted 1 ' in run(TERMINAL, 'p', 'hostile.img', program + '.ops', 'hostile.proof', block, listed).stdout
    sound = run(sys.executable, ROUNDS, 'hostile.txt').stdout.rstrip().endswith('OK')
    loaded, accepted, weak = loaded + 1, accepted + ok, weak + (ok and not sound)
    print('%s: loads, %s, %s' % (name, 'a proof is accepted' if ok else 'no proof is accepted', 'every round keeps its bits' if sound else 'fails the script'))
print('%d files: %d load, %d of them accept a proof, and %d of those fail the script' % (len(CHANGES), loaded, accepted, weak))
