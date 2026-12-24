"""Primitives (P1, n=256). H_X = BLAKE3 keyed mode with a public per-domain key, so that
the counted compressions are the real ones: ceil(len/64) plus one per extra 64 output bytes.
Each tag fixes the widths of its arguments, so that joining them is injective."""

import blake3, bisect
from collections import Counter
from contextlib import contextmanager

CNT = Counter()
CNT2 = Counter()
# CNT2: P2 count, 48-byte digests, 128-byte blocks, 64 bytes out per call
_sc = ['-']
_K = {}


@contextmanager
def scope(s):
    _sc.append(s)
    try:
        yield
    finally:
        _sc.pop()


def pad(n, n2=None):
    assert n >= 0
    CNT[_sc[-1]] += n
    CNT2[_sc[-1]] += n if n2 is None else n2


def widths(tag, p):
    "the width in bytes of each argument under this tag; the number of arguments is free only where all widths follow from it"
    n = len(p)
    if tag in ('fT', 'outs', 'sighash'):
        return (32,) * n
    if tag == 'prf':
        return (32,) + (8,) * (n - 1)
    if tag == 'sch':
        return (1,) + (15,) * (n - 1)
    if tag == 'eff':  # nf, number of outputs, outputs, value balance, and last a memo of any length
        return (32, 8) + (32,) * (n - 4) + (8, len(p[-1]))
    if tag == 'ctx':
        return (32, 32, P.LB, 8, 4, 1, 2)
    if tag == 'stm':
        return (32,) * 6 + (reclen(), 4, 4, 8, 8)
    return FIXED[tag]


# fmt: off
FIXED = dict.fromkeys('node ctn rtn cmn fn mn agg bm bl lot rec nxt own addr'.split(), (32, 32)) | {
    'rho': (32,), 'leaf': (32,) * 4, 'dig': (32,) * 3, 'R': (32,) * 3, 'y': (2, 2, 32), 'note': (32, 8), 'ls': (32, 8),
    'st': (32, 32, 32, 32, 8, 4, 1), 'id': (32, 8, 1), 'msg': (32, 32, 32, 32, 1, 8, 8, 4), 'nf': (32, 32, 8),
    'lab': (32, 8, 8), 'grec': (1, 4, 4, 4, 1, 1, 32), 'anc': (32, 32, 32, 8),
}
# fmt: on


def H(tag, *p, out=32):
    need(all(type(x) is bytes for x in p) and tuple(map(len, p)) == widths(tag, p), 'width')
    k = _K.get(tag) or _K.setdefault(tag, blake3.blake3(b'pq/lane/' + tag.encode()).digest())
    m = b''.join(p)
    blocks = max(1, -(-len(m) // 64))
    chunks = max(1, -(-len(m) // 1024))
    CNT[_sc[-1]] += blocks + (chunks - 1) + (-(-out // 64) - 1)
    CNT2[_sc[-1]] += max(1, -(-sum(len(x) * 3 // 2 if len(x) % 32 == 0 else len(x) for x in p) // 128)) + (
        -(-(out + 16 if tag == 'rec' else out if tag == 'dig' else out * 3 // 2) // 64) - 1
    )
    return blake3.blake3(m, key=k).digest(out)


def PRF(k, lab, *j):
    return H('prf', k, lab.encode().ljust(8, b'\0'), *[u(x) for x in j])


def u(x, n=8):
    need(isinstance(x, int) and 0 <= x < 1 << 8 * n, 'field')
    return x.to_bytes(n, 'little')


def s64(x):
    need(isinstance(x, int) and -(1 << 63) <= x < 1 << 63, 'field')
    return x.to_bytes(8, 'little', signed=True)


def plain(v):
    "built from integers and bytes by lists and tuples, so that every reading of it agrees"
    return all(map(plain, v)) if type(v) in (list, tuple) else v is None or type(v) in (int, bool, bytes)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


Z = bytes(32)
LO = Z
HI = b'\xff' * 32
MAX = 21 * 10**14


class Bad(Exception):
    pass


def need(c, why):
    if not c:
        raise Bad(why)


class P:  # parameters
    KAPPA = 2
    DMAX = 40
    RT = 18
    CT = 50
    CM = 42
    LMAX = 3
    MMAX = 16
    EPOCH = 4096
    DELTA = 2048
    # HJ = period lengths (blocks) of classes 0..J-1
    HJ = []
    G = 2048
    LB = 5
    DJ = None
    PHI = None
    SUR = None
    MK = 22
    MA = 9
    MH = 8
    FAST = False


def reclen():
    return 32 + -(-(54 + 50 * (1 + P.KAPPA)) // 8)


# ---- trees
def climb(dom, x, idx, path, dmax=None):
    need(0 <= idx < (1 << len(path)), 'index range')
    for i, s in enumerate(path):
        x = H(dom, s, x) if idx >> i & 1 else H(dom, x, s)
    if dmax is not None:
        need(len(path) <= dmax, 'depth')
        pad(dmax - len(path))
    return x


_E = {}


class SMT:
    def __init__(s, dom, d, empty=Z):
        s.dom, s.d, s.n = dom, d, {}
        if (dom, d, empty) not in _E:
            e = [empty]
            with scope('setup'):
                for _ in range(d):
                    e.append(H(dom, e[-1], e[-1]))
            _E[dom, d, empty] = e
        s.e = _E[dom, d, empty]

    def get(s, l, i):
        return s.n.get((l, i), s.e[l])

    def set(s, i, x):
        for l in range(s.d):
            s.n[l, i] = x
            o = s.get(l, i ^ 1)
            x = H(s.dom, o, x) if i & 1 else H(s.dom, x, o)
            i >>= 1
        s.n[s.d, 0] = x

    def root(s):
        return s.get(s.d, 0)

    def path(s, i):
        return [s.get(l, (i >> l) ^ 1) for l in range(s.d)]

    def copy(s):
        c = SMT(s.dom, s.d, s.e[0])
        c.n = dict(s.n)
        return c


def levels(dom, lv):
    L = [lv]
    while len(L[-1]) > 1:
        a = L[-1]
        L.append([H(dom, a[i], a[i + 1]) for i in range(0, len(a), 2)])
    return L


def lpath(L, i):
    return [L[l][(i >> l) ^ 1] for l in range(len(L) - 1)]


def xrho(rho):
    o = H('rho', rho, out=64)
    return o[:32], o[32:]


# ---- sorted tables
def column(keys):
    keys = sorted(keys)
    d = 0
    while 3 * 2**d + 1 < len(keys) + 2:
        d += 1
    return d, [LO] + keys + [HI] * (3 * 2**d - len(keys))


def colroot(col):
    return levels('node', [H('leaf', *col[j : j + 4]) for j in range(0, len(col) - 1, 3)])


class Table:
    def __init__(s, keys):
        s.d, s.col = column(keys)
        s.L = colroot(s.col)
        s.root = s.L[-1][0]

    def gap(s, t):
        i = bisect.bisect_left(s.col, t)  # col[i-1] < t <= col[i]
        i = min(max(i, 1), len(s.col) - 1)
        j, k = divmod(i - 1, 3)
        return (s.col[3 * j : 3 * j + 4], j, k, lpath(s.L, j))


def check_gap(t, d, root, g, dmax=None):
    lf, j, k, path = g
    need(len(path) == d and len(lf) == 4 and k in (0, 1, 2), 'gap shape')
    need(climb('node', H('leaf', *lf), j, path, dmax) == root, 'gap path')
    need(lf[k] < t < lf[k + 1], 'key not in a gap')


# ---- limited-use signature: a tree over 2^MH few-time keys, each of MK trees with 2^MA leaves
def slot_secret(seed, i, j):
    return PRF(seed, 'fts', i, j)


def yv(i, j, s):
    return H('y', u(i, 2), u(j, 2), s)


def dig(R, pk, m):
    k, a, h = P.MK, P.MA, P.MH
    d = int.from_bytes(H('dig', R, pk, m, out=-(-(k * a + h) // 8)), 'little')
    return [d >> (a * i) & ((1 << a) - 1) for i in range(k)], d >> (k * a) & ((1 << h) - 1)


class FKey:
    def __init__(s, seed):
        s.seed = seed
        s.tr = [levels('fn', [yv(i, j, slot_secret(seed, i, j)) for j in range(1 << P.MA)]) for i in range(P.MK)]
        s.pk = H('fT', *[t[-1][0] for t in s.tr])

    def op(s, ix):
        return [(slot_secret(s.seed, i, j), lpath(s.tr[i], j)) for i, j in enumerate(ix)]


class Key:
    def __init__(s, seed):
        # FAST: counting only
        s.seed = seed
        n = 1 << P.MH
        s.ks = [FKey(seed)] * n if P.FAST else [FKey(PRF(seed, 'i', i)) for i in range(n)]
        s.L = levels('mn', [k.pk for k in s.ks])
        s.pk = s.L[-1][0]

    def sign(s, m):
        R = H('R', s.seed, s.pk, m)
        ix, i = dig(R, s.pk, m)
        return R, s.ks[i].op(ix), lpath(s.L, i)

    def __deepcopy__(s, _):
        return s


def verify(pk, m, sig):
    need(
        sig is not None and len(sig[1]) == P.MK and all(len(p) == P.MA for _, p in sig[1]) and len(sig[2]) == P.MH,
        'sig shape',
    )
    ix, i = dig(sig[0], pk, m)
    need(
        climb(
            'mn', H('fT', *[climb('fn', yv(n, j, x), j, p) for n, (j, (x, p)) in enumerate(zip(ix, sig[1]))]), i, sig[2]
        )
        == pk,
        'sig',
    )
