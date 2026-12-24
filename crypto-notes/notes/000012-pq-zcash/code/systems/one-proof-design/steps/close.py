"""The block prover's close: early merges, two passes over the tree, and the provers of each format as resident programs."""
import ctypes, os, resource, subprocess
from registry import HERE, TREE
CUT, PRODUCT, LIST, PART, TOP = 64, 65, 66, 67, 68   # tags.h
N = ctypes.CDLL(HERE + '/bin/native.so')
N.n_init()
resource.setrlimit(resource.RLIMIT_STACK, (64 << 20, resource.getrlimit(resource.RLIMIT_STACK)[1]))   # for the provers


def dig(words, tag):
    o = ctypes.create_string_buffer(32)
    N.n_dig(words, ctypes.c_long(len(words) // 16), tag, o)
    return o.raw


def pack(bits):
    """bits as whole words of 128"""
    x = sum(1 << i for i, b in enumerate(bits) if b)
    return x.to_bytes(16 * -(-len(bits) // 128), 'little')


def processor():
    return next(l.split(':')[1].strip() for l in open('/proc/cpuinfo') if l.startswith('model name'))


class Refused(Exception):
    pass


class Provers:
    """One process for each format in the registry of the current folder; ms adds up their processor times."""
    def __init__(self, hooks='', env={}, tmp='/dev/shm', keep=True):
        self.p, self.hooks, self.env, self.ms, self.keep = {}, hooks, env, {}, keep
        self.tmp = f'{tmp}/close{os.getpid()}'
        self.g = {n: int(open(n + '.fm').read().split()[1]) for n in TREE}
        self.slots = {n: int.from_bytes(open(n + '.kf', 'rb').read()[4:8], 'little') for n in ('small', 'large')}
        self.slots = {n: 8 << g for n, g in self.slots.items()}

    def ask(self, n, line):
        if n not in self.p:
            a = [f'{HERE}/bin/step{self.hooks}', n + '.fm', n + '.check'] + [n + '.pads'] * (n == 'block')
            self.p[n] = subprocess.Popen(a, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                                         env={**os.environ, **self.env.get('*', {}), **self.env.get(n, {})})
            r = self.p[n].stdout.readline()
            if r != 'ready\n':
                raise Refused(f'{n}: {r}')
        self.p[n].stdin.write(line + '\n')
        self.p[n].stdin.flush()
        while (r := self.p[n].stdout.readline().split()) and r[0] not in ('ok', 'bad'):
            print(' '.join(r))
        return r[0] == 'ok', float(r[1]), int(r[2]), int(r[3])

    def stop(self, *names):
        for n in names or list(self.p):
            if n in self.p:
                self.p.pop(n).communicate()

    def prove(self, n, runs, secret=''):
        open(self.tmp + 'i', 'wb').write(b''.join(runs))
        ok, ms, _, self.tries = self.ask(n, f'p {self.tmp}i {self.tmp}o {secret}')
        if not ok:
            raise Refused(n)
        self.ms[n] = self.ms.get(n, 0) + ms
        out = open(self.tmp + 'o', 'rb').read()
        os.remove(self.tmp + 'i'), os.remove(self.tmp + 'o')
        if not self.keep:
            self.stop(n)
        return out

    def check(self, n, proof, flips=0):
        open(self.tmp + 'c', 'wb').write(proof)
        r = self.ask(n, f'c {self.tmp}c {flips}')
        os.remove(self.tmp + 'c')
        return r

    def validate(self, items, block, flips=0):
        open(self.tmp + 'l', 'wb').write(items), open(self.tmp + 'b', 'wb').write(block)
        r = self.ask('block', f'v {self.tmp}l {self.tmp}b {flips}')
        os.remove(self.tmp + 'l'), os.remove(self.tmp + 'b')
        return r


def fill(x, n, dead):
    """pads a list of (object, bits) to n with dead copies of the first"""
    assert 0 < len(x) <= n
    return x + [(x[0][0], dead)] * (n - len(x))


# A node of the tree has cd, known in the first pass, and prove(gamma), which gives gamma | runs' (cd, pi) | proof.
class Cut:
    def __init__(s, P, name, batches):   # batches: (items | proof, bits)
        n = P.slots[TREE[name][2][0]]
        s.P, s.name, s.x = P, name, [(b, pack(t)) for b, t in fill(batches, 1 << P.g[name], [0] * n)]
        s.cds = [dig(t + dig(b[:32 * n], 1), CUT) for b, t in s.x]

    def prove(s, ga):
        return s.P.prove(s.name, [ga + t + b for b, t in s.x])


def product_cd(cds, bits, tag=PRODUCT):
    return dig(pack(bits) + b''.join(cds), tag)


class Product:
    """each run multiplies the fingerprints of one child, all of them live unless the run is a dead copy"""
    def __init__(s, P, name, kids):
        s.P, s.name = P, name
        s.x = fill([(k, getattr(k, 'live', [1] * len(k.cds))) for k in kids], 1 << P.g[name], [0] * len(kids[0].cds))
        s.cds = [product_cd(k.cds, t) for k, t in s.x]

    def prove(s, ga):
        done = {}
        for k, _ in s.x:
            if id(k) not in done:
                done[id(k)] = k.prove(ga)
        return s.P.prove(s.name, [done[id(k)] + pack(t) for k, t in s.x])


def merge16(P, batches):
    """an early merge: (its proof, the lists under it)"""
    m, n = 1 << P.g['merge16'], P.slots['large']
    batches = [batches[i % len(batches)] for i in range(m)]
    return P.prove('merge16', batches), b''.join(b[:32 * n] for b in batches)


class Join:
    def __init__(s, P, merges, last=None):   # merges: ((proof, lists), bits); last: their merge, if made before
        m, n = 1 << P.g['merge16'], P.slots['large']
        s.P, s.last, s.x = P, last, [(b, pack(t)) for b, t in fill(merges, 1 << P.g['list'], [0] * (m * n))]
        seen = {}
        for (p, _), t in s.x:
            if (p, t) not in seen:
                seen[p, t] = dig(t + dig(p[:32 * m], TREE['merge16'][1]), LIST)
        s.inner = [seen[p, t] for (p, _), t in s.x]
        s.cds = [product_cd(s.inner, [1] * len(s.inner))]

    def prove(s, ga):
        K = len(s.x)
        s.last = s.last or s.P.prove('merge256', [p for (p, _), _ in s.x])
        l = s.P.prove('list', [ga + t + q for (_, q), t in s.x])
        own = b''.join(l[32 + 96 * i:96 + 96 * i] for i in range(K))
        return s.P.prove('join', [ga + s.last + own + l[32 + 96 * K:] + pack([1] * K)])


def choose(lists, wanted):
    """one live slot for each wanted item; lists are byte strings of items"""
    left = {}
    for i in range(0, len(wanted), 32):
        left[wanted[i:i + 32]] = left.get(wanted[i:i + 32], 0) + 1
    out = []
    for l in lists:
        t = []
        for i in range(0, len(l), 32):
            x = l[i:i + 32]
            t.append(left.get(x, 0) > 0)
            if t[-1]:
                left[x] -= 1
        out.append(t)
    if any(left.values()):
        raise Refused('an item is in no batch')
    return out


def part(P, kind, inputs, bits, last=None):
    """the subtree of the least class that holds the inputs: (class number, top)"""
    x = list(zip(inputs, bits))
    if kind == 'small':
        return 0, Product(P, 'class1', [Cut(P, 'cut4', x)])
    if kind == 'merged':
        return 3, Product(P, 'class4', [Join(P, x, last)])
    m = 1 << P.g['cut16']
    if len(x) <= m:
        return 1, Product(P, 'class2', [Cut(P, 'cut16', x)])
    return 2, Product(P, 'class3', [Product(P, 'product', [Cut(P, 'cut16', x[i:i + m]) for i in range(0, len(x), m)])])


def commit(cd, secret='', fresh=None):
    """a statement with Cm, shift and key filled in, and the salt; all from BLAKE3 over fresh bytes, cd and the secret"""
    seed, coins = (fresh or os.urandom(32)) + cd + secret.encode(), ctypes.create_string_buffer(208)
    N.n_coins(coins, ctypes.c_long(208), seed, ctypes.c_long(len(seed)))
    st = ctypes.create_string_buffer(bytes(96) + coins.raw[80:], 224)
    N.n_commit(st, cd, coins.raw[:80])
    return st, coins.raw[:80]


def close(P, parts, items, secret='', bits=None, lie=None):
    """parts: up to four of (kind, inputs[, last merge]); gives Cm, shift, key | proof. lie edits the statement (tests)."""
    lists = lambda k, x: x[1] if k == 'merged' else x[:32 * P.slots[k]]
    bits = iter(bits or choose([lists(p[0], x) for p in parts for x in p[1]], items))
    tops = fill([(part(P, p[0], p[1], [next(bits) for _ in p[1]], *p[2:]), [1]) for p in parts], 1 << P.g['universal'], [0])
    cd = dig(b''.join(product_cd(t.cds, b, PART) for (_, t), b in tops), TOP)
    st, salt = commit(cd, secret)
    N.n_statement(st, items, ctypes.c_long(len(items) // 32))
    ga, done, runs = st.raw[:32], {}, []
    for (c, t), b in tops:
        if id(t) not in done:
            done[id(t)] = t.prove(ga)
        runs.append(ga + b''.join((i == TREE['universal'][2].index(t.name)).to_bytes(16, 'little') for i in range(len(TREE['universal'][2]))) + done[id(t)][32:] + pack(b))
    u = P.prove('universal', runs)
    return P.prove('block', [(lie(st.raw) if lie else st.raw) + salt + u[32:]], secret)
