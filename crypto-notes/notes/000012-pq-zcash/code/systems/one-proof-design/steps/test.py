#!/usr/bin/env python3
"""test.py DIR [GROUP]: honest and cheating runs of the steps, on registries with few runs and cheap commitments.
GROUP is the beginning of a heading in test.out.

DIR holds small.kf, large.kf, prog and prog.cov, and a batch of each size (small.batch, large.batch)."""
import multiprocessing, os, re, shutil, subprocess, sys
import registry
from registry import HERE, TREE, sh
from close import *
from program import Program
SRC = os.path.abspath(sys.argv[1])
CONF = registry.read(HERE + '/shapes-test.txt')
FULL = dict(TREE)
os.environ['OMP_NUM_THREADS'] = '1'
small, large = (open(f'{SRC}/{n}.batch', 'rb').read() for n in ('small', 'large'))
ONE = ['cut4', 'class1', 'universal', 'block']
forged = bytes(range(32))   # an item with no wallet proof


def enter(name, names=None, edit={}, env={}):
    """builds a registry of the named formats in a folder of its own"""
    d = f'{HERE}/work/{name}'
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    os.chdir(d)
    for f in 'small.kf', 'large.kf', 'prog', 'prog.cov':
        os.symlink(f'{SRC}/{f}', f)
    TREE.clear()
    TREE.update({n: edit.get(n, FULL[n]) for n in FULL if not names or n in names})
    k, r, kids = TREE['universal']
    TREE['universal'] = (k, r, [c for c in kids if c in TREE])
    registry.build(CONF, hooks='-hooks' * bool(env), env=env, quiet=True)


def setup(hooks='', env={}):
    """the test at setup: loading the validator walks the registry"""
    r = subprocess.run([f'{HERE}/bin/step{hooks}', 'block.fm', 'block.check'], input='', text=True, capture_output=True,
                       env={**os.environ, **env})
    return 'passes' if r.stdout == 'ready\n' else 'refused, ' + r.stdout.strip()


def step(args, line, env={}):
    r = subprocess.run([HERE + '/bin/step-hooks', *args], input=line + '\n', text=True, capture_output=True,
                       env={**os.environ, **env}).stdout.split('\n')
    assert r[0] == 'ready', r
    return [x.startswith('ok') for x in r if x.startswith(('ok', 'bad'))]


def put(name, x):
    open(name, 'wb').write(x)
    return name


def said(x):
    return 'accepted' if x else 'refused'


def flip(x, i, m=1):
    return x[:i] + bytes([x[i] ^ m]) + x[i + 1:]


def one(P, x=None):
    """bits that make the first slot of a small batch live, or the first that holds x"""
    t = [0] * P.slots['small']
    t[0 if x is None else [small[32 * i:32 * i + 32] for i in range(len(t))].index(x)] = 1
    return t


def finish(P, top, items, run=None, lie=None, fresh=None):
    """the close above one top of a class; run(gamma) replaces the universal step's input"""
    n = 1 << P.g['universal']
    live = [[1]] + [[0]] * (n - 1)
    cd = dig(b''.join(product_cd(top.cds, b, PART) for b in live), TOP)
    st, salt = commit(cd, '', fresh)
    if lie:
        st.raw = lie(st.raw)
    N.n_statement(st, items, ctypes.c_long(len(items) // 32))
    ga = st.raw[:32]
    kinds = TREE['universal'][2]
    x = run(ga) if run else b''.join((c == top.name).to_bytes(16, 'little') for c in kinds) + top.prove(ga)[32:]
    u = P.prove('universal', [ga + x + pack(b) for b in live])
    return P.prove('block', [st.raw + salt + u[32:]])


# ---- honest runs, flipped bytes and false lists
def honest():
    enter('honest')
    yield f'setup test: {setup()}'
    P, last = Provers(), {}
    prove = P.prove
    def keep(n, runs, secret=''):
        last[n] = prove(n, runs, secret)
        return last[n]
    P.prove = keep
    S, L = small[:32 * P.slots['small']], large[:32 * P.slots['large']]
    m = merge16(P, [large])
    sizes = set()
    for name, parts, items in (('class 1', [('small', [small])], S[:32 * 50]), ('class 2', [('large', [large] * 2)], L + L[:64]),
                               ('class 3', [('large', [large] * 3)], L * 3), ('class 4', [('merged', [m])], L[32:]),
                               ('four parts', [('small', [small]), ('large', [large]), ('large', [large] * 3), ('merged', [m])], S + L * 6),
                               ('empty list', [('small', [small])], b'')):
        b = close(P, parts, items)
        sizes.add(len(b))
        ok, _, _, fl = P.validate(items, b, 100)
        other = items[32:] + items[:32] if items[:32] != items[-32:] else items + forged
        fewer = f'one item fewer {said(P.validate(items[32:], b)[0])}, ' if items else ''
        yield (f'{name}: {said(ok)}; flips accepted {fl} of 100; {fewer}'
               f'one more {said(P.validate(items + S[:32], b)[0])}, reordered {said(P.validate(other, b)[0])}')
    yield f'block proofs of all classes have one length: {len(sizes) == 1}'
    yield f'the last block with no file for its list: {said(P.ask("block", "v none " + put("b", b))[0])}'
    cd, stuck = os.urandom(32), bytes(32)
    yield f'with a stuck generator, Cm depends on the secret: {commit(cd, "a", stuck)[0].raw[64:96] != commit(cd, "b", stuck)[0].raw[64:96]}'
    st = ctypes.create_string_buffer(bytes(64) + b[:160], 224)
    N.n_statement(st, b'', ctypes.c_long(0))
    P.prove('cover', [st.raw + b[160:]])
    for n in TREE:
        if n != 'block':
            ok, _, _, fl = P.check(n, last[n], 100)
            yield f'{n}: {said(ok)}; flips accepted {fl} of 100'
    P.stop()
    P = Provers('-hooks', {'block': {'FAIL': '2'}})
    b = close(P, [('small', [small])], S[:64])
    yield f'two failed tests of the challenges: {P.tries} attempts, the last {said(P.validate(S[:64], b)[0])}'
    P.stop()
    P = Provers('-hooks', {'cut4': {'STOP': '1'}})
    x = os.urandom(48) + small
    a = P.prove('cut4', [x])
    tries, ok = P.tries, P.check('cut4', a)[0]
    P.stop()
    P.env = {}
    yield f'a prover that stops once: {tries} attempts, the last {said(ok)}; its salt changes the proof: {a != P.prove("cut4", [x])}'
    P.stop()


def lists():
    enter('lists', ONE)
    P = Provers('-hooks')
    S = small[:32 * P.slots['small']]
    x = S[:32]
    n = sum(S[i:i + 32] == x for i in range(0, len(S), 32))
    every = [[S[i:i + 32] == x for i in range(0, len(S), 32)]]
    xor = lambda o: lambda s: flip(s, o)
    for name, items, bits, lie in (('an item in no batch', x + forged, [one(P)], None), ('an item once too often', x * (n + 1), every, None),
                                   ('a live item left out', x * (n - 1), every, None), ('another gamma', x, None, xor(0)),
                                   ('another fingerprint', x, None, xor(32)), ('another Cm', x, None, xor(64)),
                                   ('another shift', x, None, xor(96)), ('another key', x, None, xor(128))):
        r = []
        for force in (None, '0', '-1', '1', '2', '3'):
            P.env = {'block': {'FORCE': force}} if force else {}
            try:
                r.append(said(P.validate(items, close(P, [('small', [small])], items, bits=bits, lie=lie))[0]))
            except Refused:
                r.append('no proof')
            P.stop('block')
        yield f'{name}: honest prover {r[0]}; five cheating provers: {", ".join(r[1:])}'
    P.stop()


# ---- each check of the step's verifier, deleted in turn
CHECKS = {1: 'grinding', 2: 'end of a layer', 3: 'wires of a layer', 4: 'end of the constraints', 5: 'claims on tables',
          6: 'joined claims', 7: 'ring switch', 8: 'paths in small strata', 9: 'roots', 10: 'last message'}


def checks(n):
    """verifier programs of format n, each without one check"""
    for d in CHECKS:
        sh(HERE + '/bin/compile-hooks', 'v', f'{n}.{d}', n + '.fm', env={'DEL': str(d)})
        open('reg.txt', 'a').write('check ' + sh(HERE + '/bin/step', 'd', f'{n}.{d}').stdout)
        yield d


def matrix():
    enter('matrix', ONE)
    for gq in range(8, 24):   # a last level whose queries form one size of strata, so that only the root binds its columns
        shape = f'(1,16,16,11)(4,3,{gq},11)'
        open('x.fm', 'w').write(re.sub(r'\(.*\)', shape, open('class1.fm').read(), count=1))
        q = int(re.findall(r' q (\d+)', sh(HERE + '/bin/step', 'f', 'x.fm', env={'BITS': '1'}).stdout)[-1])
        if q & q - 1 == 0:
            break
    CONF['class1'] = (0, 1, shape)
    enter('matrix', ONE)
    P = Provers()
    ga, t = os.urandom(32), pack(one(P))
    cut = P.prove('cut4', [ga + t + small])
    step(['cut4.fm'], f'p {put("i", ga + t + forged + small[32:])} false-cut', {'FORCE': '1'})
    inputs = {'cut4': (ga + t + small, ga + t + forged + small[32:]),
              'class1': (cut + pack([1, 0]), open('false-cut', 'rb').read() + pack([1, 0]))}
    for n, (good, bad) in inputs.items():
        ds = list(checks(n))
        cheats = [('false child', bad, {'FORCE': '0'})] + [(f'false child, carried on ({k})', bad, {'FORCE': str(k)}) for k in (-1, 1, 2, 3)] \
            + [(f'false call, plane {b}', good, {'CALL': str(b)}) for b in range(4)] + [('no grinding', good, {'LAZY': '1'})]
        if n == 'class1':   # the claims of a run are 7 for the layers, 14 stand-ins, the child's own table and 4 more
            cheats.append(('false child, mended by a false value of a table', bad, {'TABLE': '21'}))
        else:
            cheats.append(('false call, carried on', good, {'CALL': '3', 'WIRES': '1'}))
        for name, x, env in cheats:
            assert step([n + '.fm'], f'p {put("i", x)} o', env)[0], name
            ok = [CHECKS[d] for d in ds if step([n + '.fm', f'{n}.{d}'], 'c o', {'DEL': '1'})[0]]
            yield f'{n}, {name}: {said(step([n + ".fm", n + ".check"], "c o")[0])}; passes without: {", ".join(ok) or "none"}'
            if env == {'FORCE': '3'}:
                for _ in range(4):  # the search can miss on one proof, so it gets a fresh one
                    ok = [CHECKS[d] for d in (8, 9) if step([n + '.fm', f'{n}.{d}'], 'x o m\nc m', {'DEL': '1'}) == [True, True]]
                    if ok:
                        break
                    x = os.urandom(32) + t + forged + small[32:]
                    if n == 'class1':
                        step(['cut4.fm'], f'p {put("i", x)} false-cut', {'FORCE': '1'})
                        x = open('false-cut', 'rb').read() + pack([1, 0])
                    step([n + '.fm'], f'p {put("i", x)} o', env)
                yield f'{n}, the same with columns changed: {said(step([n + ".fm", n + ".check"], "x o m")[0])}; passes without: {", ".join(ok) or "none"}'
    seen = {}
    prove = P.prove
    P.prove = lambda n, runs, secret='': seen.update({n: runs}) or n != 'block' and prove(n, runs)
    x = small[:32]
    close(P, [('small', [small])], x + forged, bits=[one(P)])
    bad = seen['block'][0]
    finish(P, Product(P, 'class1', [Cut(P, 'cut4', [(small, one(P))])]), x, lie=lambda s: flip(s, 64))
    call = flip(seen['block'][0], 64)   # gamma is that of the false Cm
    close(P, [('small', [small])], x, bits=[one(P)])
    P.stop()
    # Under masks a check is a residual, and the last message carries them all. They are dropped one at a time.
    n = 12 + int.from_bytes(open('block.pads', 'rb').read()[12:16], 'little')
    ds = {'check': None, **{d: {'DEL': str(d)} for d in (1, 8, 9, 10)},
          **{d: {'ZERO': str(k)} for d, k in ((2, 6), (5, n - 5), (4, n), (6, n + 1), (7, n + 2))}}
    shutil.copy('block.pads', 'block.check.pads')
    for d, env in list(ds.items())[1:]:
        sh(HERE + '/bin/compile-hooks', 'm', f'block.{d}', 'block.fm', env={**env, 'DUMP': f'block.{d}.pads'})
        open('reg.txt', 'a').write('check ' + sh(HERE + '/bin/step', 'd', f'block.{d}').stdout)
    for name, i, l, env in [(f'forged item, carried on ({k})', bad, x + forged, {'FORCE': str(k)}) for k in (0, -1, 1, 2, 3)] \
            + [('false call for Cm', call, x, {'CALL': '0'}), ('no grinding', seen['block'][0], x, {'LAZY': '1'})]:
        put('i', i), put('l', l)
        ok = [d for d in ds if step(['block.fm', f'block.{d}', f'block.{d}.pads'], 'p i o\nv l o', {'DEL': '1', **env})[1]]
        yield f'block, {name}: {said("check" in ok)}; passes without: {", ".join(CHECKS[d] for d in ok if d in CHECKS) or "none"}'
        if env == {'FORCE': '3'}:
            for _ in range(4):  # the search can miss on one proof, so it gets a fresh one
                put('o', i[:64] + open('o', 'rb').read())
                ok = [d for d in ('check', 8, 9) if step(['block.fm', f'block.{d}'], 'x o m', {'DEL': '1'})[0]]
                if ok:
                    break
                step(['block.fm', 'block.7', 'block.7.pads'], 'p i o', {'DEL': '1', **env})
            yield f'block, the same with columns changed: {said("check" in ok)}; passes without: {", ".join(CHECKS[d] for d in ok if d in CHECKS) or "none"}'


# ---- checks of the programs deleted, with records that hide it
def kmul(a, b):
    r = 0
    while b:
        r ^= a * (b & -b)
        b &= b - 1
    while r >> 128:
        h = r >> 128
        r = r & (1 << 128) - 1 ^ h ^ h << 1 ^ h << 2 ^ h << 7
    return r


def kinv(a):
    r = 1
    for _ in range(127):
        a = kmul(a, a)
        r = kmul(r, a)
    return r


def mul2(a, b):
    q = kmul(a[1], b[1])
    return kmul(a[0], b[0]) ^ kmul(q, 1 << 121), kmul(a[0], b[1]) ^ kmul(a[1], b[0]) ^ q


def root(c):
    """w with w^2 + w = c, or None"""
    rows = {}
    for i in range(1, 128):
        v, w = kmul(1 << i, 1 << i) ^ 1 << i, 1 << i
        while v and v.bit_length() in rows:
            p = rows[v.bit_length()]
            v, w = v ^ p[0], w ^ p[1]
        if v:
            rows[v.bit_length()] = v, w
    w = 0
    while c and c.bit_length() in rows:
        p = rows[c.bit_length()]
        c, w = c ^ p[0], w ^ p[1]
    return None if c else w


def pair(x):
    return int.from_bytes(x[:16], 'little'), int.from_bytes(x[16:32], 'little')


def free_bits(ga, items, y):
    """field elements b_i, b_j in place of bits with (1 + b_i y_i)(1 + b_j y_j) = gamma + y, for y_i = gamma + x_i + 1"""
    g, det = pair(ga), lambda a, b: kmul(a[0], b[1]) ^ kmul(a[1], b[0])
    sh = lambda x: (g[0] ^ pair(x)[0] ^ 1, g[1] ^ pair(x)[1])
    u = sh(y)
    for i in range(len(items)):
        for j in range(i):
            p, q = sh(items[i]), sh(items[j])
            z = mul2(p, q)
            a, b, c = det(p, z), det(u, z) ^ det(p, q), det(u, q)
            w = a and b and root(kmul(kmul(a, c), kinv(kmul(b, b))))
            if w:
                b1 = kmul(w, kmul(b, kinv(a)))
                b2 = kmul(u[0] ^ kmul(b1, p[0]), kinv(q[0] ^ kmul(b1, z[0])))
                return [b1 if k == i else b2 if k == j else 0 for k in range(len(items))]


JOIN = ['merge16', 'merge256', 'list', 'join', 'class4', 'universal', 'block']


def deleted(code):
    names, at, what = {60: (ONE, 'cut4', 'live bits are bits'), 63: (ONE, 'class1', 'a child has our gamma'),
                       64: (JOIN, 'join', 'list step and merge have the same digests'), 66: (ONE, 'block', 'Cm opens to the top digest'),
                       67: (ONE, 'block', 'the fingerprint is the product'),
                       68: (ONE + ['cut16', 'class2'], 'universal', 'the selectors sum to 1')}[code]
    enter(f'deleted{code}', names, env={at: {'DEL': str(code), 'HIDE': '1'}})
    P, items, x, lie, run = Provers(), forged, small[:32], None, None
    n = P.slots['small']
    if code == 64:
        m = merge16(P, [large])
        j = Join(P, [((m[0], forged + m[1][32:]), [1] + [0] * (len(m[1]) // 32 - 1))])
        d = dig(b''.join(dig(j.x[0][0][1][i:i + 32 * P.slots['large']], 1) for i in range(0, len(m[1]), 32 * P.slots['large'])), 2)
        j.inner = [dig(t + d, LIST) for _, t in j.x]
        j.cds = [product_cd(j.inner, [1] * len(j.inner))]
        def prove(ga):
            K, l = len(j.x), P.prove('list', [ga + t + q for (_, q), t in j.x])
            return P.prove('join', [ga + P.prove('merge256', [m[0]]) + l[32:] + pack([1] * K)])
        j.prove = prove
        top = Product(P, 'class4', [j])
    else:
        cut = Cut(P, 'cut4', [(small, one(P))])
        cut.live = [1] + [0] * (len(cut.cds) - 1)
        top = Product(P, 'class1', [cut])
    if code == 60:
        def prove(ga):
            b = free_bits(ga, [small[32 * i:32 * i + 32] for i in range(n)], forged)
            return P.prove('cut4', [ga + t + s + b''.join(v.to_bytes(16, 'little') for v in b) for s, t in cut.x])
        cut.prove = prove
    if code == 63:
        top.prove = lambda ga: P.prove('class1', [ga + cut.prove(bytes(a ^ b ^ c for a, b, c in zip(ga, x, forged))) + pack(cut.live)])
    if code == 66:
        items, lie = x, lambda s: s[:64] + os.urandom(32) + s[96:]
    if code == 68:
        def run(ga):
            put('i', ga + top.cds[0] + bytes(a ^ b for a, b in zip(ga, forged)))
            assert step(['class1.fm'], 'p i o', {'EMPTY': 'class2.pg'})[0]
            return bytes(32) + open('o', 'rb').read()[32:]
    ok = P.validate(items, finish(P, top, items, run, lie))[0]
    P.stop()
    yield (f'{at} without "{what}": setup test {setup()}; '
           + (f'a block under a random Cm {said(ok)}' if code == 66 else f'forged item {said(ok)}'))


def controlled(code):
    """forgeries that need a registry of their own, each against the program with its check and without it"""
    r = []
    for off in ({}, {'DEL': str(code), 'HIDE': '1'}):
        try:
            r.append(said({61: late_cut, 62: other_table, 65: mixed}[code](off)))
        except Refused:
            r.append('no proof')
        r.append(setup())
    yield {61: 'cut4, "cd hashes the bits": a second list under the same Cm',
           62: 'universal, "tables follow the selectors": forged item', 65: 'universal, "one selector is set": forged item'}[code] \
        + f' {r[0]}; without the check {r[2]}; setup test {r[1]}, {r[3]}'


def false_cut(P):
    """a cut whose first batch slot holds the forged item"""
    cut = Cut(P, 'cut4', [(forged + small[32:], one(P))])
    cut.live = [1] + [0] * (len(cut.cds) - 1)
    def prove(ga):
        assert step(['cut4.fm'], f'p {put("i", b"".join(ga + t + b for b, t in cut.x))} o', {'FORCE': '1'})[0]
        return open('o', 'rb').read()
    cut.prove = prove
    return cut


def late_cut(off):
    """The bits are chosen after gamma. What remains is a product of a subset in GF(2^256), where logarithms are easy."""
    enter('late', ONE, env={'cut4': off})
    P, fresh, heads, ok = Provers(), os.urandom(32), set(), True
    cds = None
    try:
        for x in small[:32], next(small[i:i + 32] for i in range(32, 4096, 32) if small[i:i + 32] != small[:32]):
            cut = Cut(P, 'cut4', [(small, one(P, x))])
            cds = cut.cds = cds or ([dig(dig(small[:32 * P.slots['small']], 1), CUT)] * len(cut.cds) if off else cut.cds)
            b = finish(P, Product(P, 'class1', [cut]), x, fresh=fresh)
            heads.add(b[:160])
            ok &= P.validate(x, b)[0]
        return ok and len(heads) == 1
    finally:
        P.stop()


def other_table(off):
    """Two products with the same constraints, whose claims read other slots. With the table of the first in the format of
    the second, all claims read zero, and any value of a lower table passes."""
    enter('tables', ['cut4', 'product', 'list', 'class3', 'class4', 'universal', 'block'],
          {'product': ('p', 3, ['cut4']), 'list': ('p', 3, ['cut4']), 'class4': ('t', 5, ['list'])}, {'list': {'XOFF': '4096'}, 'universal': off})
    P = Provers('-hooks', {'class4': {'ALIAS': open('list.fm').read().split()[5] + ':product.pg'}})
    cut = false_cut(P)
    mid = Product(P, 'list', [cut])
    mid.live = [1] + [0] * (len(mid.cds) - 1)
    P.env['list'] = {'MOVED': '4096:list.pg', 'TABLE': '7'}   # the child's own table, after 7 claims for the layers
    try:
        return P.validate(forged, finish(P, Product(P, 'class4', [mid]), forged))[0]
    finally:
        P.stop()


def mixed(off):
    """Two classes with the same checks, the second multiplied by 2. Selectors 2/3 and 1/3 cancel every check."""
    enter('mixed', ['cut4', 'class1', 'class2', 'universal', 'block'], {'class2': ('t', 5, ['cut4'])},
          {'class2': {'SCALE': '2'}, 'universal': off})
    sh(HERE + '/bin/compile-hooks', 't', 'zero.pg', 'cut4.fm', str(registry.LOW), 'class1.draft', 'class2.draft', env={'SCALE': '0'})
    assert 'class1.pg' in open('class1.fm').read()
    put('zero.fm', open('class1.fm', 'rb').read().replace(b'class1.pg', b'zero.pg'))
    e = kmul(2, kinv(3))
    a, b = (pair(bytes.fromhex(sh(HERE + '/bin/step', 'f', n).stdout)) for n in ('class1.fm', 'class2.fm'))
    fd = b''.join((kmul(e, x) ^ kmul(e ^ 1, y)).to_bytes(16, 'little') for x, y in zip(a, b))
    P = Provers()
    cut = false_cut(P)
    def run(ga):
        assert step(['zero.fm'], f'p {put("i", cut.prove(ga) + pack(cut.live))} o', {'FD': fd.hex()})[0]
        return e.to_bytes(16, 'little') + (e ^ 1).to_bytes(16, 'little') + open('o', 'rb').read()[32:]
    try:
        return P.validate(forged, finish(P, Product(P, 'class1', [cut]), forged, run))[0]
    finally:
        P.stop()


def last_verifier():
    enter('last', ONE)
    sh(HERE + '/bin/compile-hooks', 'm', 'block.check', 'block.fm', env={'DEL': '5', 'HIDE': '1', 'DUMP': 'block.pads'})
    unpinned = setup()
    open('reg.txt', 'a').write('check ' + sh(HERE + '/bin/step', 'd', 'block.check').stdout)
    P = Provers('-hooks', {'block': {'FORCE': '0'}})
    b = close(P, [('small', [small])], forged, bits=[one(P)])
    P.stop()
    P = Provers()
    yield f'last verifier without its check of claims: setup test {unpinned}; once pinned it {setup()}, forged item {said(P.validate(forged, b)[0])}'
    P.stop()


# ---- ill-typed registries
def unlisted():
    names, edit, off = ['merge16', 'list', 'class1', 'universal', 'block'], {'class1': ('t', 5, ['list'])}, {'OFF': 'a product reads cuts'}
    enter('untyped', names, edit, {'*': off})
    P = Provers('-hooks', {'*': off})
    n, m = P.slots['large'], 1 << P.g['merge16']
    lists, t = forged + bytes(32 * (n * m - 1)), pack([1] + [0] * (n * m - 1))
    d = dig(b''.join(dig(lists[i:i + 32 * n], 1) for i in range(0, len(lists), 32 * n)), 2)
    class Bare:   # the product reads (cd, pi) of run 0, and (D, cd) as a dead second run
        cds, live = [dig(t + d, LIST), d], [1, 0]
        prove = lambda s, ga: P.prove('list', [ga + t + lists])
    b = finish(P, Product(P, 'class1', [Bare()]), forged)
    yield f'a product that reads a list step: setup test {setup()}; with the rule off, forged item {said(P.validate(forged, b)[0])}'
    P.stop()


def types():
    enter('types')
    C, S = HERE + '/bin/compile', HERE + '/bin/step'
    def run(*a, env={}):
        r = sh(*a, env=env, ok=range(-20, 256))
        return r.stdout.strip().split('\n')[-1] if r.returncode else 'PASSES'
    def variant(new, old, **k):   # a format file with some fields changed
        a = open(old + '.fm').read().split('\n')
        h = a[0].split()
        for f, i in (('rank', 0), ('g', 1), ('gx', 2), ('shape', 3), ('flags', 4), ('tab', 5), ('pg', 6)):
            h[i] = str(k.get(f, h[i]))
        open(new + '.fm', 'w').write('\n'.join([' '.join(h) + k.get('word', '')] + a[1:]) + k.get('more', ''))
        return new + '.fm'
    def made(new, kind, like, *kids, **k):
        sh(C, kind, new + '.pg', *kids)
        low = sorted({l for c in kids if c.endswith('.fm') for l in open(c).read().split('\n')[1:] + ['tab %s %s' % tuple(open(c).readline().split()[5:7])] if l.startswith('tab')})
        f = variant(new, like, pg=new + '.pg', **k)
        head = open(f).readline()
        open(f, 'w').write(head + '\n'.join(low * (kind != 'l')) + '\n')
        return f
    yield 'a cut over a merge: ' + run(C, 'c', 'x', 'merge16.fm')
    yield 'a product over a merge: ' + run(C, 'p', 'x', 'merge16.fm')
    yield 'a merge over a cut: ' + run(C, 'm', 'x', 'cut4.fm')
    yield 'a list step after a merge of merges: ' + run(C, 'l', 'x', 'merge256.fm', 'large.kf')
    yield 'a list step on another batch than its merge: ' + run(C, 'l', 'x', 'merge16.fm', 'small.kf')
    yield 'a join of a merge and a cut: ' + run(C, 'j', 'x', 'merge256.fm', 'cut4.fm')
    yield 'a join with unequal runs: ' + run(C, 'j', 'x', 'merge256.fm', variant('l2', 'list', g=2, shape='(1,16,16,11)(4,2,15,11)'))
    yield 'a join over a merge with extra words: ' + run(C, 'j', 'x', variant('w', 'merge256', word=' word 4'), 'list.fm')
    ms = made('ms', 'm', 'merge16', 'small.kf', tab=40)
    yield 'a join whose list step follows a merge of small batches: ' + run(C, 'j', 'x', 'merge256.fm', made('ls', 'l', 'list', ms, 'small.kf', tab=41))
    m4 = variant('m4', 'merge16', g=2, shape='(1,16,16,11)(4,2,15,11)(4,5,15,11)')
    yield 'a join whose list step follows a merge of other width: ' + run(C, 'j', 'x', 'merge256.fm', made('l4', 'l', 'list', m4, 'large.kf', tab=41))
    yield 'a universal step over a cut with several runs: ' + run(C, 'u', 'x', 'cut4.fm')
    yield 'a universal step over classes of two shapes: ' + run(C, 'u', 'x', 'class1.fm', variant('c2', 'class2', shape='(1,16,15,11)(4,2,14,9)'))
    yield 'a universal step over a class that is not padded: ' + run(C, 'u', 'x', 'class1.fm', variant('c3', 'class4', pg='class4.draft'))
    yield 'a block proof over a class: ' + run(C, 'b', 'x', 'class1.fm')
    yield 'a block proof without masks: ' + run(S, 'f', variant('b0', 'block', flags=16))
    yield 'a block proof with several runs: ' + run(S, 'f', variant('b1', 'block', g=1))
    yield 'masks on another format: ' + run(S, 'f', variant('u1', 'class1', flags=53))
    yield 'a check as a format: ' + run(S, 'f', variant('v', 'class1', pg='cut4.check'))
    yield 'a rank that is not above the child: ' + run(S, 'f', variant('r', 'class1', rank=2))
    yield 'a rank among the tags of the digests: ' + run(S, 'f', variant('r64', 'cover', rank=64))
    yield 'a class padded to drafts of other classes only: ' + run(C, 't', 'x', 'product.fm', '3', 'class1.draft', 'class2.draft')
    b = open('class1.pg', 'rb').read()
    at = Program('class1.pg').at['ct']
    at = next(i for i in range(at + 16, len(b), 32) if b[i + 2] == PRODUCT)
    put('gamma.pg', flip(b, at + 2, PRODUCT ^ 71))
    yield 'a program with a call under the tag of gamma: ' + run(S, 'f', variant('tg', 'class1', pg='gamma.pg'))
    yield 'three extra bits of grinding: ' + run(S, 'f', variant('g3', 'class1', gx=3))
    yield 'the number of a gate table for a program: ' + run(S, 'f', variant('t1', 'class1', tab=10))
    yield 'one table number for two programs, in one file: ' + run(S, 'f', variant('t2', 'class1', tab=11))
    c5 = variant('c5', 'cut16', tab=11)
    k5 = made('k5', 't', 'class2', c5, '3', *[f'class{i}.draft' for i in range(1, 5)])
    yield 'one table number for two programs, in two classes: ' + run(C, 'u', 'x', 'class1.fm', k5)
    yield 'another program under a child\'s number: ' + run(S, 'f', variant('t3', 'class1', more='tab 11 cut16.pg\n'))
    mb = variant('mb', 'merge256', shape='(1,16,16,11)(4,2,15,11)', tab=42)
    jb = made('jb', 'j', 'join', mb, 'list.fm', tab=43)
    sh(C, 't', 'kb.draft', jb, '3')
    k = [made(n, 't', 'class4', c, '3', 'class4.draft', 'kb.draft', tab=t) for n, c, t in (('ka', 'join.fm', 44), ('kb', jb, 45))]
    yield 'two merges of one rank and length: ' + run(C, 'u', 'x', *k)
    sh(HERE + '/bin/compile-hooks', 'c', 'cd.pg', 'small.kf', env={'DEL': '60'})
    yield 'a child that admits a deleted check: ' + run(C, 'p', 'x', variant('cd', 'cut4', pg='cd.pg'))
    reg = open('reg.txt').read()
    assert 'fmt join.fm\n' in reg and 'leaf' in reg
    open('reg.txt', 'w').write(reg.replace('fmt join.fm\n', ''))
    yield 'a format below that is not listed: ' + setup()
    open('reg.txt', 'w').write(reg.replace('leaf', 'left', 1))
    yield 'a batch format that is not pinned: ' + setup()


FAULT = re.compile(r'STOPPED|PASSES|False|without: none|refused; flips|accepted [1-9]|accepted; (passes|without)|the last refused'
                   r'|^setup test: refused|(claims|list step): setup test passes|once pinned it refused'
                   r'|(fewer|more|reordered|its list:|prover|provers:.*) accepted|(listed|pinned): passes|(item|Cm) refused$|without the check [nr]')


def job(a):
    out = []
    try:
        out.extend(a[0](*a[1:]))
    except BaseException as e:
        out.append(f'STOPPED {e!r}')
    return out


if __name__ == '__main__':
    jobs = [('Honest runs and false lists', [(honest,), (lists,)]), ("Checks of a step's verifier", [(matrix,)]),
            ('Checks of the programs', [(deleted, c) for c in (60, 63, 64, 66, 67, 68)] + [(controlled, c) for c in (61, 62, 65)] + [(last_verifier,)]),
            ('Ill-typed registries', [(types,), (unlisted,)])]
    if sys.argv[2:]:
        jobs = [j for j in jobs if j[0].startswith(sys.argv[2])]
        if not jobs:
            sys.exit(f'no group of tests begins with {sys.argv[2]!r}')
    with multiprocessing.Pool(4, maxtasksperchild=1) as pool:
        r = [(t, [pool.apply_async(job, (a,)) for a in js]) for t, js in jobs]
        faults = 0
        for t, rs in r:
            print(t)
            for x in rs:
                print(*('  ' + l for l in x.get()), sep='\n', flush=True)
                faults += sum(bool(FAULT.search(l)) for l in x.get())
    sys.exit(faults > 0)
