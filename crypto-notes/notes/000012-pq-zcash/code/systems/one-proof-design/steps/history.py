"""Covers and history proofs over block proofs: setup, provers and readers."""
import ctypes, filecmp, os, shutil, subprocess
from close import N, Provers, Refused, dig
from registry import HERE, TREE, sh
STUB, RANK = 70, 9   # tags.h; the rank of links and history steps


def setup(shape, hooks='', env={}):
    """adds the formats link and history to the registry in the current folder; env as in registry.build"""
    C, S = f'{HERE}/bin/compile{hooks}', f'{HERE}/bin/step{hooks}'
    every = env.get('*', {})
    ek, eh = ({**every, **env.get(n, {})} for n in ('link', 'history'))
    head, *low = open('block.fm').read().split('\n')[:-1]
    low.append('tab %s block.pg' % head.split()[5])
    first = 11 + len(TREE)

    def fmt(n, table, more=[]):
        open(n + '.fm', 'w').write('\n'.join([f'{RANK} 1 4 {shape} 16 {table} {n}.pg'] + low + more) + '\n')
    fmt('link', first), fmt('history', first + 1, [f'tab {first} link.pg'])
    sh(C, 'k', 'link.draft', 'block.fm', env=ek)
    shutil.copy('link.draft', 'link.pg'), shutil.copy('link.draft', 'history.pg')
    while True:   # the history program depends on its own shape: repeat until it reproduces itself
        sh(C, 'h', 'history.draft', 'link.fm', 'history.fm', env=eh)
        drafts = ['link.draft', 'history.draft', 'history.pg']
        r = sh(C, 'h', 'history.new', 'link.fm', 'history.fm', *drafts, env=eh)
        sh(C, 'k', 'link.new', 'block.fm', *drafts, env=ek)
        if all(filecmp.cmp(n + '.new', n + '.pg', False) for n in ('link', 'history')):
            break
        os.replace('link.pg', 'link.old'), os.replace('link.new', 'link.pg'), os.replace('history.new', 'history.pg')
        fmt('history', first + 1, [f'tab {first} link.old'])   # the link that this draft was compiled against
    fmt('history', first + 1, [f'tab {first} link.pg'])
    reg = [l for l in open('reg.txt').read().split('\n')[:-1] if 'link' not in l and 'history' not in l]
    sh(C, 's', 'block.stub', 'block.fm', env=every)
    for n in ('link', 'history'):
        v = sh(C, 'v', n + '.check', n + '.fm', env=every)
        reg.append(f'fmt {n}.fm')
    reg += ['check ' + sh(S, 'd', n).stdout.strip() for n in ('link.check', 'history.check', 'block.stub')]
    open('reg.txt', 'w').write('\n'.join(reg) + '\n')
    return r.stdout.split('\n')[0], v.stdout.split('\n')[0]


def digest(n, hooks=''):
    return bytes.fromhex(sh(f'{HERE}/bin/step{hooks}', 'f', n + '.fm').stdout.split()[-1])


def statement(items, head):
    """a block proof's statement, from the block's items and the 160 bytes at its head"""
    st = ctypes.create_string_buffer(bytes(64) + head[:160], 224)
    N.n_statement(st, items, ctypes.c_long(len(items) // 32))
    return st.raw


def cover(P, blocks):
    """blocks: (items, block proof); gives the proof alone"""
    K = 1 << P.g['cover']
    assert len(blocks) <= K
    return P.prove('cover', [statement(i, b) + b[160:] for i, b in (blocks[k % len(blocks)] for k in range(K))])[32 * K:]


def read_cover(P, heads, proof, flips=0):
    """heads: (items, 160 bytes)"""
    if not 0 < len(heads) <= 1 << P.g['cover'] or any(len(i) % 32 or len(h) != 160 for i, h in heads):
        return False, 0, 0, 0
    d = [dig(statement(*h), TREE['block'][1]) for h in heads]
    return P.check('cover', b''.join(d[k % len(d)] for k in range(1 << P.g['cover'])) + proof, flips)


class History:
    """A proof is (format, statement | proof). Its statement has 176 bytes: digest, depth, two ranges."""
    def __init__(s, P):
        s.P, s.fd, s.block = P, digest('history', P.hooks), digest('block', P.hooks)
        s.stubber = subprocess.Popen([f'{HERE}/bin/step{P.hooks}', 'block.fm', 'block.stub'], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, text=True, env={**os.environ, **P.env.get('*', {})})
        s.stubber.stdout.readline()

    def stub(s, items, block):
        """what a reader keeps of a valid block proof: its 160 bytes and its last transcript state"""
        open(s.P.tmp + 's', 'wb').write(statement(items, block) + block[160:])
        s.stubber.stdin.write(f'o {s.P.tmp}s {s.P.tmp}t\n'), s.stubber.stdin.flush()
        if s.stubber.stdout.readline().split()[0] != 'ok':
            raise Refused('block')
        return block[:160] + open(s.P.tmp + 't', 'rb').read()[32:]

    def extend(s, d, items, stub):
        return dig(d + s.block + dig(statement(items, stub), TREE['block'][1]) + stub[160:], STUB)

    def link(s, start, blocks):
        """over one block or two"""
        runs, d = [], start
        for k, (items, b) in enumerate((blocks * 2)[:2]):
            live = k < len(blocks)
            runs.append(s.fd + bytes(16) + d + live.to_bytes(16, 'little') + statement(items, b) + b[160:])
            d = s.extend(d, items, s.stub(items, b)) if live else d
        return 'link', s.P.prove('link', runs)

    def merge(s, x, y, depth=None):
        if depth is None:
            depth = 1 + max(int.from_bytes(p[32:48], 'little') for _, p in (x, y))
        one = lambda b: b.to_bytes(16, 'little')
        return 'history', s.P.prove('history', [s.fd + one(depth) + one(n == 'link') + one(n != 'link') + p[32:] for n, p in (x, y)])

    def read(s, start, stubs, x, flips=0):
        """stubs: (items, 192 bytes) for each block of the range. The proof travels with its depth and middle digest."""
        if x[0] not in ('link', 'history') or any(len(i) % 32 or len(t) != 192 for i, t in stubs):
            return False, 0, 0, 0
        d = start
        for items, t in stubs:
            d = s.extend(d, items, t)
        n, p = x
        depth, middle = p[32:48], p[80:112]
        if int.from_bytes(depth, 'little') > len(stubs):
            return False, 0, 0, 0
        return s.P.check(n, s.fd + depth + start + middle + middle + d + p[176:], flips)

    def stop(s):
        s.stubber.communicate()
        for c in 'st':
            os.path.exists(s.P.tmp + c) and os.remove(s.P.tmp + c)
