#!/usr/bin/env python3
"""registry.py DIR [shapes file]: compiles the registry of the steps above the batches, in DIR.

DIR holds prog, the wallet proof's verifier program. The batch formats are small.kf (128 slots) and large.kf (1,024).
The shapes file has a line for each format: name, lg of its runs, 1 for plain layers, and the levels of its commitment,
or a price mu in their place, for which shapes.py picks them. Writes NAME.pg, NAME.fm, NAME.check and reg.txt."""
import os, re, struct, subprocess, sys
import shapes
HERE = os.path.dirname(os.path.abspath(__file__))
# name: kind, rank, children
TREE = {'cut4': ('c', 2, ['small']), 'cut16': ('c', 2, ['large']), 'product': ('p', 3, ['cut16']),
        'merge16': ('m', 2, ['large']), 'merge256': ('m', 3, ['merge16']), 'list': ('l', 3, ['merge16', 'large']),
        'join': ('j', 4, ['merge256', 'list']),
        'class1': ('t', 5, ['cut4']), 'class2': ('t', 5, ['cut16']), 'class3': ('t', 5, ['product']), 'class4': ('t', 5, ['join']),
        'universal': ('u', 6, ['class1', 'class2', 'class3', 'class4']), 'block': ('b', 7, ['universal']),
        'cover': ('m', 8, ['block'])}
LOW = 3   # tables of lower programs that the top of a class may name


def sh(*a, env={}, ok=(0,)):
    r = subprocess.run(a, capture_output=True, text=True, env={**os.environ, **env})
    if r.returncode not in ok:
        raise SystemExit(f'{a}: {r.stdout}{r.stderr}')
    return r


def build(conf, tree=TREE, hooks='', env={}, quiet=False):
    """env maps a format's name to switches for the compiler of its program (tests)"""
    C, S = f'{HERE}/bin/compile{hooks}', f'{HERE}/bin/step{hooks}'
    every = env.get('*', {})
    reg = ['net 1', 'branch 1']
    def pin(line):
        reg.append(line)
        open('reg.txt', 'w').write('\n'.join(reg) + '\n')
    pin('leaf ' + sh(S, 'f', 'small.kf').stdout.strip())
    pin('leaf ' + sh(S, 'f', 'large.kf').stdout.strip())
    file = lambda n: n + ('.fm' if n in tree else '.kf')
    below, table, used = {}, {}, {}

    def fmt(n):
        kind, rank, kids = tree[n]
        g, plain, shape = conf[n]
        c, h = struct.unpack('<2I', open(n + '.pg', 'rb').read(8))
        mask = 5 * (kind == 'b')
        if shape[0] != '(':
            shape = shapes.pick(4 * c + h + mask, g, mask > 0, float(shape))[2]
        used[n] = (g, plain, shape)
        open(n + '.fm', 'w').write(f'{rank} {g} {shapes.EXTRA} {shape} {mask + 16 * plain + 32 * (mask > 0)} {table[n]} {n}.pg\n'
                                   + ''.join(f'tab {table[k]} {k}.pg\n' for k in sorted(below[n])))

    def size(r):
        return re.search(r'calls.*?sp \d+\)', r.stdout).group(0) + re.search(r' in \d+ B', r.stdout).group(0)
    tops = [n for n in tree if tree[n][0] == 't']
    for n, (kind, rank, kids) in tree.items():
        table[n] = 11 + len(table)
        below[n] = set() if kind == 'l' else {x for k in kids if k in tree for x in below[k] | {k}}
        e = {**every, **env.get(n, {})}
        a = [C, kind, n + '.pg', *map(file, kids)]
        if kind == 't':
            if n == tops[0]:   # drafts of all classes, then each padded to the shape that holds them all
                for t in tops:
                    sh(C, 't', t + '.draft', file(tree[t][2][0]), str(LOW), env={**every, **env.get(t, {})})
            a += [str(LOW)] + [t + '.draft' for t in tops]
        r = sh(*a, env=e)
        fmt(n)
        while kind == 'b':     # the pads depend on the verifier, and the verifier on the program that holds them
            v = sh(C, 'm', n + '.check', n + '.fm', env={**every, 'DUMP': n + '.pads'}, ok=(0, 7))
            if 'calls' in v.stdout:
                break
            r = sh(*a, env={**e, 'PADS': n + '.pads'})
            fmt(n)
        if kind != 'b':
            v = sh(C, 'v', n + '.check', n + '.fm', env=every)
        pin(f'fmt {n}.fm')
        pin('check ' + sh(S, 'd', n + '.check').stdout.strip())
        if not quiet:
            bits = min(map(float, re.findall(r'bits ([\d.]+)', sh(S, 'f', n + '.fm', env={**every, 'BITS': '1'}).stdout)))
            print(f'{n}: rank {rank}, 2^{used[n][0]} runs of {size(r)}; {used[n][2]}{" plain" * used[n][1]}, '
                  f'{bits:.2f} bits; verifier {size(v)}', flush=True)
    return used


def batches(conf):
    """the batch formats over the wallet proof's verifier program, for 2^(g + 3) slots"""
    open('reg.txt', 'w').write('net 1\nbranch 1\n')
    calls, hints = struct.unpack('<2I', open('prog', 'rb').read(8))
    for n in ('small', 'large'):
        g, _, shape = conf[n]
        a = map(str, (g, -(-calls // 64), -(-(calls + -(-hints // 12)) // 64), 4, shape))
        r = sh(HERE + '/../../../shared/wallet-proof/batch/bin/format', 'prog', *a, n + '.kf', env={'BITS': '1'})
        open(n + '.levels', 'w').write(r.stdout)


def read(path):
    return {a[0]: (int(a[1]), int(a[2]), a[3]) for a in map(str.split, open(path)) if a and a[0][0] != '#'}


if __name__ == '__main__':
    conf = read(sys.argv[2] if sys.argv[2:] else HERE + '/shapes.txt')
    os.chdir(sys.argv[1])
    batches(conf)
    for n, u in build(conf).items():
        print(n, *u, file=sys.stderr)
