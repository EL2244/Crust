#!/usr/bin/env python3
"""tie.py release SHAPE DIR        compiles the circuits of a shape and fixes their formats
tie.py release-small DIR SHAPE ...   the same in DIR/SHAPE for each shape, with Protocol S: one final circuit W for all
tie.py prove SHAPE DIR WINDOW   proves a window made by bin/window, and writes WINDOW/tie
tie.py prove epoch-SHAPE DIR EPOCH WORDS   makes an epoch of that many words in the folder EPOCH, and proves it
tie.py mutate SHAPE DIR NEW   for tests: a copy of a release whose upper circuits lack check DEL, under the same record
tie.py join DIR OUT SHAPE:FOLDER ...  joins up to eight ties of a small release, each proved with JOIN set
The levels of each commitment come from the one-proof design's shapes.py, at the price mu in the table below."""
import hashlib, os, re, resource, struct, subprocess, sys, time
K = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, K + '/../../systems/one-proof-design/steps')
import shapes
S, BIN = K + '/hash/shapes.txt', K + '/bin/'
# name: rank, children, plain layers, mu
TREE = {'B': (2, '', 0, 1), 'O': (2, '', 0, 1), 'X': (2, '', 0, 1), 'TW': (2, '', 0, 1), 'TN': (2, '', 0, 1), 'E': (2, '', 0, 1),
        'E2': (2, '', 0, 1), 'M': (3, 'B X TW', 0, .3), 'Z': (3, 'E E2 TN O', 0, .3), 'F': (128, 'M Z', 1, .1)}
FINAL = list(TREE)[-1]
EPOCH = {'D': (2, '', 0, .3), 'G': (2, '', 0, .3), 'Y': (3, 'D G', 0, .1), 'top': (128, 'Y', 1, .1)}
SLICES = {'epoch-small': 4, 'epoch-three': 4, 'epoch-ten': 7}
LIST = 'small' if os.environ.get('SMALL_LIST') else 'full'


def choose(shape, small):
    """with Protocol S the last circuit, F or Y, is proved by a step of rank 4"""
    global TREE, FINAL
    t = dict(EPOCH if shape in SLICES else WINDOW)
    if small:
        t.pop('top', 0)
        t[list(t)[-1]] = (4, *t[list(t)[-1]][1:3], .1)
    TREE, FINAL = t, list(t)[-1]


WINDOW = dict(TREE)


def sh(*a, **k):
    r = subprocess.run(a, capture_output=True, text=True, **k)
    if r.returncode:
        raise SystemExit(f'{a}: {r.stdout}{r.stderr}')
    return r


def record(shape):
    if shape in SLICES:
        return shape, {'D': (SLICES[shape] - 1).bit_length()}, 0, SLICES[shape]
    line = next(l for l in open(S) if l.split()[0] == shape)
    n = list(map(int, line.replace('|', ' ').split()[1:]))
    t = [n[5 * i:5 * i + 5] for i in range(3)]
    lg = lambda x: x.bit_length() - 1
    g = {'B': n[17], 'O': n[32], 'X': t[0][0] - t[0][3], 'TW': t[1][0] - t[1][3], 'TN': t[2][0] - t[2][3], 'E': lg(t[0][4]), 'E2': lg(t[2][4])}
    return line, g, n[16], [x[4] for x in t]


def below(n):
    return {x for k in TREE[n][1].split() for x in below(k) | {k}}


def release(shape, keep=0):
    line, g, _, _ = record(shape)
    reg = ['net 1', 'branch 1']
    open('reg.txt', 'w').write('\n'.join(reg) + '\n')
    comp = BIN + ('compile-hooks' if 'DEL' in os.environ else 'compile')
    for i, (n, (rank, kids, plain, mu)) in enumerate(TREE.items()):
        if rank < keep:
            reg += [f'fmt {n}.fm', 'check ' + sh(BIN + 'step', 'd', n + '.check').stdout.strip()]
            open('reg.txt', 'w').write('\n'.join(reg) + '\n')
            continue
        r = sh(comp, S, shape, 'wrap' if n == 'top' else n, n + '.pg', *[k + '.fm' for k in kids.split()])
        c, h = struct.unpack('<2I', open(n + '.pg', 'rb').read(8))
        lv = shapes.pick(4 * c + h, g.get(n, 0), 0, mu)[2]
        open(n + '.fm', 'w').write(f'{rank} {g.get(n, 0)} 4 {lv} {16 * plain} {11 + i} {n}.pg\n'
                                   + ''.join(f'tab {11 + list(TREE).index(k)} {k}.pg\n' for k in sorted(below(n))))
        reg.append(f'fmt {n}.fm')
        v = sh(comp, S, shape, 'check', n + '.check', n + '.fm')
        reg.append('check ' + sh(BIN + 'step', 'd', n + '.check').stdout.strip())
        open('reg.txt', 'w').write('\n'.join(reg) + '\n')
        bits = min(map(float, re.findall(r'bits ([\d.]+)', sh(BIN + 'step', 'f', n + '.fm', env={**os.environ, 'BITS': '1'}).stdout)))
        f = lambda o: re.search(r'calls (\d+).*?hints (\d+).*?slots (\d+).*? in (\d+) B', o.stdout).groups()
        print(f'{n}: rank {rank}, 2^{g.get(n, 0)} runs of %s calls, %s hints, %s slots; levels {lv}, {bits:.1f} bits; ' % f(r)[:3]
              + 'verifier %s calls, proof with statement %s bytes' % (f(v)[0], f(v)[3]), flush=True)
    for e in ('fm', 'check'):
        sh('cp', f'{FINAL}.{e}', 'final.' + e)
    fd = sh(BIN + 'step', 'f', 'final.fm').stdout.strip()
    open('record', 'wb').write(hashlib.sha256((fd + line).encode()).digest())
    print('circuit files: %.1f MB' % (sum(os.path.getsize(x) for x in [k + '.pg' for k in below(FINAL) | {FINAL}] + ['final.check']) / 1e6))


def fix(shape, n, rank, g, mu, table, pg, low=()):
    """a format for program pg, with its check"""
    c, h = struct.unpack('<2I', open(pg, 'rb').read(8))
    lv = shapes.pick(4 * c + h, g, 0, mu)[2]
    open(n + '.fm', 'w').write(f'{rank} {g} 4 {lv} 16 {table} {pg}\n' + ''.join(low))
    v = sh(BIN + 'compile', S, shape, 'check', n + '.check', n + '.fm')
    open('reg.txt', 'a').write(f'fmt {n}.fm\ncheck ' + sh(BIN + 'step', 'd', n + '.check').stdout)
    bits = min(map(float, re.findall(r'bits ([\d.]+)', sh(BIN + 'step', 'f', n + '.fm', env={**os.environ, 'BITS': '1'}).stdout)))
    print(f'{n}: rank {rank}, 2^{g} runs; levels {lv}, {bits:.1f} bits; verifier %s calls, proof with statement %s bytes'
          % re.search(r'calls (\d+).*? in (\d+) B', v.stdout).groups(), flush=True)


def splice(s, names, f, order, low):
    r = sh(BIN + 'compile', S, s, 'U', 'U.pg', f + '.fm', *[f'../{x}/U.draft' for x in names])
    print(s, 'U:', re.search(r'calls.*?sp \d+\)', r.stdout).group(0))
    assert re.search(r'numbering(.*)', r.stdout)[1].split() == [str(11 + order.index(k)) for k in low]
    fix(s, 'U', 5, 0, .03, 40, 'U.pg', [f'tab {11 + order.index(k)} {k}.pg\n' for k in low + [f]])
    for n in (f, 'U'):
        sh(BIN + 'compile', S, s, 'probe', n + '.probe', n + '.fm')
    r = sh(BIN + 'tables', 'release', LIST, 'entry', *[f'{i}:{k}.pg' for i, k in enumerate(low)], f'14:{f}.pg', '15:U.pg')
    print(r.stdout, end='')
    open('entry', 'wb').write(bytes.fromhex(sh(BIN + 'step', 'f', 'U.fm').stdout.strip()) + open('entry.root', 'rb').read())
    r = sh(BIN + 'compile', S, s, 'W', 'W.pg', 'U.fm')
    print(s, 'W:', re.search(r'calls.*?sp \d+\)', r.stdout).group(0), hashlib.sha256(open('W.pg', 'rb').read()).hexdigest()[:16])
    fix(s, 'final', 128, 0, float(os.environ.get('MU', .03)), 41, 'W.pg')
    fix(s, 'Wstep', 7, 0, .03, 41, 'W.pg')
    sh(BIN + 'compile', S, s, 'wrap', 'J.pg', 'Wstep.fm')
    for g in (2, 3):
        fix(s, f'J{1 << g}', 128, g, .03, 42, 'J.pg', ['tab 41 W.pg\n'])
    fd = ''.join(sh(BIN + 'step', 'f', n + '.fm').stdout + sh(BIN + 'step', 'd', n + '.check').stdout for n in ('final', 'Wstep', 'J4', 'J8'))
    open('record', 'wb').write(hashlib.sha256((fd + record(s)[0]).encode() + open('entry', 'rb').read()).digest())
    print('circuit files: %.1f MB, with joins %.1f MB' % tuple(sum(map(os.path.getsize, x)) / 1e6 for x in (['W.pg', 'final.check'], ['W.pg', 'final.check', 'J.pg', 'J4.check', 'J8.check'])))


def release_small(names):
    top = os.getcwd()
    last = {}
    for s in names:
        os.makedirs(s, exist_ok=True)
        os.chdir(s)
        choose(s, 1)
        print(s)
        release(s)
        last[s] = (FINAL, list(TREE), sorted(below(FINAL), key=list(TREE).index))
        sh(BIN + 'compile', S, s, 'U', 'U.draft', FINAL + '.fm')
        os.chdir(top)
    for s in names:
        os.chdir(s)
        splice(s, names, *last[s])
        os.chdir(top)
    if len({open(f'{s}/W.pg', 'rb').read() for s in names}) > 1:
        raise SystemExit('the entries need different circuits W')
    print('one W for all entries')


def mutate(shape, old, new):
    sh('cp', '-r', old, new)
    os.chdir(new)
    small = os.path.exists('entry')
    choose(shape, small)
    if os.environ['DEL'] == '70':
        sh(BIN + 'compile-hooks', S, shape, 'W', 'W.pg', 'U.fm')
        return fix(shape, 'final', 128, 0, .03, 41, 'W.pg')
    release(shape, 3)
    if small:
        names = [x for x in os.listdir('..') if os.path.exists(f'../{x}/U.draft')]
        splice(shape, names, FINAL, list(TREE), sorted(below(FINAL), key=list(TREE).index))
    sh('cp', old + '/record', '.')


def join(top, out, pairs):
    """the wallet rebuilds each tie's statement, and checks one proof on them all; spare runs repeat the ties"""
    n = 4 if len(pairs) <= 4 else 8
    os.chdir(f'{top}/{pairs[0][0]}')
    ws = [pairs[i % len(pairs)][1] for i in range(n)]
    open(out + '.in', 'wb').write(b''.join(open(w + '/Wstep.pf', 'rb').read() for w in ws))
    t = os.times()
    r = sh(BIN + 'step', f'J{n}.fm', f'J{n}.check', input=f'p {out}.in {out}\n')
    d = os.times()
    for s, w in pairs:
        sh(*([BIN + 'epoch-tie', 'check', s] if s in SLICES else [BIN + 'wallet', S, s]), f'{top}/{s}', w, env={**os.environ, 'STATEMENT': w + '/statement'})
    proof = open(out, 'rb').read()[32 * n:]
    open(out + '.check', 'wb').write(b''.join(open(w + '/statement', 'rb').read() for w in ws) + proof)
    r = sh(BIN + 'step', f'J{n}.fm', f'J{n}.check', input=f'c {out}.check\nc {out}.check\n').stdout.split()
    head = sum(os.path.getsize(w + '/tie.head') + 48 * (s not in SLICES) for s, w in pairs)
    print(f'join of {len(pairs)}: {r[-4]}, {len(proof) + head} bytes, of which {len(proof)} are the proof')
    if 'SWAP' in os.environ:   # test: the statements in another order
        open(out + '.check', 'wb').write(b''.join(open(w + '/statement', 'rb').read() for w in ws[::-1]) + proof)
        r2 = subprocess.run([BIN + 'step', f'J{n}.fm', f'J{n}.check'], input=f'c {out}.check\n', capture_output=True, text=True)
        print('the same proof on the statements in another order:', r2.stdout.split()[1])
    print(f'{d[2] + d[3] - t[2] - t[3]:.1f} processor seconds; proof checked in {r[-3]} ms', file=sys.stderr)


def prove(shape, w, words=0):
    small = os.path.exists('entry')
    choose(shape, small)
    _, g, parts, sl = record(shape)
    total = [0, 0]

    def timed(name, a, **k):
        t, c = time.time(), os.times()
        r = sh(*a, **k)
        d = os.times()
        x = [d[2] + d[3] - c[2] - c[3], time.time() - t]
        total[0] += x[0]
        total[1] += x[1]
        print(f'{name}: {x[0]:.1f} processor seconds, {x[1]:.1f} elapsed', file=sys.stderr, flush=True)
        return r

    def step(n, out, *files):
        src = f'{w}/{files[0]}'
        if len(files) > 1:
            src = f'{w}/{out}.in'
            open(src, 'wb').write(b''.join(open(f'{w}/{f}', 'rb').read() for f in files))
        r = timed(out, [BIN + 'step', n + '.fm', n + '.check'], input=f'p {src} {w}/{out}.pf\nc {w}/{out}.pf\n')
        if r.stdout.count('ok ') != 2:
            raise SystemExit(f'{out} refused')

    def close():
        name = FINAL
        if small:
            get = lambda f: open(f'{w}/{f}', 'rb').read()
            put = lambda f, x: open(f'{w}/{f}', 'wb').write(x)
            timed('values', [BIN + 'probe', FINAL + '.fm', FINAL + '.probe', f'{w}/{FINAL}.pf', w + '/v1'])
            # tests: U takes a false value, and S carries it as far as it can (1), or proves the true one (2)
            lie = os.environ.get('SFAULT')
            cheat, false = ['value'] * (lie == '1'), get('v1')[:208] + b'\1' + get('v1')[209:]
            if cheat:
                put('v1', false)
            put('U.aux', (false if lie else get('v1'))[:240])
            step('U', 'U', 'U.aux', FINAL + '.pf')
            timed('value of U', [BIN + 'probe', 'U.fm', 'U.probe', w + '/U.pf', w + '/v2'])
            a, b = get('v1'), get('v2')
            put('S.in', a[240:] + b[-816:] + a[:240] + b[224:240])
            timed('S', [BIN + 'tables', 'prove', LIST, 'entry', w + '/S.in', w + '/S.pf', *cheat])
            put('W.aux', get('U.pf')[:32] + open('entry', 'rb').read() + a + b[224:240] + get('U.pf')[32 if os.environ.get('DEL') == '70' else 64:])
            step('final', name := 'final', 'W.aux', 'S.pf')
        open(w + '/tie', 'wb').write(open(w + '/tie.head', 'rb').read() + open(f'{w}/{name}.pf', 'rb').read()[32:])
        print(f'total: {total[0]:.1f} processor seconds, {total[1]:.1f} elapsed', file=sys.stderr)
        if small and 'JOIN' in os.environ:
            step('Wstep', 'Wstep', 'final.in')
    lower = 'UPPER' not in os.environ   # tests keep the links and the proofs of level 2
    if shape in SLICES:
        if lower:
            print(timed('tree, links and K', [BIN + 'epoch-tie', 'seal', shape, '.', w, words]).stdout, end='', file=sys.stderr)
            step('D', 'D', *[f'link3{i if i < sl else 0}' for i in range(1 << g['D'])])
            step('G', 'G', 'K.in')
        step('Y', 'Y', 'D.pf', 'G.pf')
        if not small:
            step('top', 'top', 'Y.pf')
        return close()
    b = [f'B{i}' for i in range(parts)]
    if lower:
        print(timed('hints and links', [BIN + 'seal', S, shape, w, '.']).stdout, end='', file=sys.stderr)
        for x in b:
            step('B', x, x + '.in')
        for x in ('O', 'X', 'TW', 'TN'):
            step(x, x, x + '.in')
        step('E', 'E', *[f'link0{i}' for i in range(sl[0])])
        step('E2', 'E2', *[f'link2{i}' for i in range(sl[2])])
    step('M', 'M', *[x + '.pf' for x in b], 'X.pf', 'M.aux0', 'TW.pf', 'M.aux1')
    step('Z', 'Z', 'E.pf', 'E2.pf', 'TN.pf', 'O.pf', 'link10')
    step('F', 'F', 'M.pf', 'Z.pf', 'F.aux')
    close()


if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'join':
        join(os.path.abspath(a[2]), os.path.abspath(a[3]), [(x.split(':')[0], os.path.abspath(x.split(':')[1])) for x in a[4:]])
    elif a[1] == 'mutate':
        mutate(a[2], os.path.abspath(a[3]), os.path.abspath(a[4]))
    elif a[1] == 'release-small':
        os.makedirs(a[2], exist_ok=True)
        os.chdir(a[2])
        release_small(a[3:])
    else:
        w = os.path.abspath(a[4]) if a[4:] else None
        os.makedirs(a[3], exist_ok=True)
        os.chdir(a[3])
        if a[1] == 'release':
            choose(a[2], 0)
            release(a[2])
        else:
            os.makedirs(w, exist_ok=True)
            prove(a[2], w, *a[5:])
            open(w + '/../peak', 'w').write(str(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024))
