# The decoder Dec for the BLAKE3 key proof, run on a log of hash calls.
# The format, field and hash calls are those of code/keys/hash-key-blinding/row/verify_blake3.py.
# Dec reads the committed columns, the seeds of the multipliers and the first response g, so the
# test prover below runs the commitment and that response, and stops there.
import json, os, random, struct, sys

sys.dont_write_bytecode = True
ROW = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../keys/hash-key-blinding/row')
sys.path.insert(0, ROW)
os.chdir(ROW)
import compiler, relation, verify_blake3 as V
from verify_blake3 import fb, fi, ti, om, unval, XP, TT, HH

NAME, SHAPE = 'blind', (6, 28, 5, 41, 5, 8, 4)
d, t, w, m, rho, _, _ = SHAPE
n, H0, r = t << d, t + 1, rho - 1
k = H0 + m  # rows have degree below k, and g has degree below k + r
A = k + 3 * r + 1  # the agreement of the soundness analysis
ROWS = w + 2  # data rows, the row of pads, the mask of the second response
P = json.load(open('prog/%s.json' % NAME))
NW = P['NW']
rnd = random.Random(1)
rel = lambda: fi(rnd.getrandbits(128))

count = {'mul': 0, 'look': 0}


def mul(a, b):
    count['mul'] += 1
    return V.mul(a, b)


def inv(a):
    count['mul'] += 254
    return V.inv(a)


def dot(a, b):
    s = 0
    for x, y in zip(a, b):
        s ^= mul(x, y)
    return s


def basis(x, K):  # the values N_0(x), ..., N_{K-1}(x) at column x
    v, j = [1], 0
    while len(v) < K:
        o = om(x >> j)
        v += [mul(y, o) for y in v[: K - len(v)]]
        j += 1
    return v


# ---- constants of the format
def clmul(a, b):
    s = 0
    while b:
        s ^= a * (b & -b)
        b &= b - 1
    return s


S = [2]  # s_0 = X, s_{j+1} = s_j^2 + s_j, as bit masks of coefficients in F_2
for _ in range(7):
    S.append(clmul(S[-1], S[-1]) ^ S[-1])
NB = [1]  # N_c is the product of the s_j over the bits j of c: monic, of degree c
for j in range(7):
    NB += [clmul(x, S[j]) for x in NB]


def trace(a):
    s = 0
    for _ in range(128):
        s ^= a
        a = V.mul(a, a)
    return s


TR = sum(trace(XP[l]) << l for l in range(128))


def ten(I):
    c = 1
    for b in range(7):
        if not I >> b & 1:
            c = V.mul(c, TT[(b + 4) % 7] ^ 1)
    return c


# bit I of a symbol x is Tr(ten(I) x); IM[l] holds the 128 bits of the symbol X^l
TEN = [ten(I) for I in range(128)]
IM = [sum((bin(ti(V.mul(TEN[I], XP[l])) & TR).count('1') & 1) << I for I in range(128)) for l in range(128)]
from_bits, rank = V.solver(IM)
assert rank == 128


def to_bits(x):
    x, s = ti(x), 0
    while x:
        s ^= IM[(x & -x).bit_length() - 1]
        x &= x - 1
    return s


# ---- the relation
F = 2**64 - 1


def holds(words, pub):
    env, it = words + pub + P['consts'], iter(P['terms'])
    for h in P['hd']:
        a = b = c = 0
        for _ in range(h):
            i, kd = next(it)
            for f, rot, m0, m1, m2 in P['kinds'][kd]:
                v = compiler.rol(env[i], rot) & m0
                if f & 1:
                    a ^= v & m1
                if f & 2:
                    b ^= v & m1
                if f & 4:
                    c ^= v & m1
                if f & 8:
                    c ^= compiler.rol(v, 63) & m2
        if a & b != c:
            return False
    return True


def blind(alpha, a):
    y = compiler.b3c(relation.cv0(relation.TK), struct.unpack('<16I', a), 64, 10)
    return y, compiler.b3c(relation.cv0(relation.TB_), struct.unpack('<16I', alpha + y), 64, 10)


kept = []
compiler.P.build = lambda s: kept.append(s)
relation.st(NAME)
PROG = kept[0]


def witness(alpha, a):
    y, u = blind(alpha, a)
    val = {i: lo | hi << 32 for i, lo, hi in zip(PROG.ins, struct.unpack('<16I', a), struct.unpack('<16I', alpha + y))}

    def ev(o):
        s = o.c
        for i, rot, M in o.t:
            s ^= compiler.rol(val[i], rot) & M
        return s

    LO, HI = compiler.LO, compiler.HI
    for x, ops, _, _ in PROG.rows:
        if x is not None:
            o, p, q = (ev(z) for _, z in ops)
            val[x] = (((p & LO) + (q & LO)) & LO | ((p & HI) + (q & HI)) & HI) ^ o
    live, order = set(), []
    for x, ops, _, _ in reversed(PROG.rows):
        if x is None or x in live:
            order.append(x)
            live |= {i for _, o in ops for i, _, _ in o.t}
    return [val[x] for x in reversed(order) if x is not None] + [val[i] for i in PROG.ins], u


def opening(words):  # (alpha, a) from the sixteen input words
    x = words[-16:]
    return struct.pack('<8I', *[v >> 32 for v in x[:8]]), struct.pack('<16I', *[v & compiler.LO for v in x])


# ---- the oracle and its log. A cell's kind is (kind, number, index); a step's index is a nonce, not part of its kind.
class Log:
    def __init__(s):
        s.by, s.plant = {}, {}

    def ask(s, kind, num, i, key, msg):
        msg = msg.ljust(64, b'\0')
        out = s.plant.get((kind, num, i, key)) or HH(kind, num, i, key, msg)
        s.by.setdefault((kind, num, 0 if kind == 1 else i, out[:32]), (key, msg))
        return out

    def find(s, kind, num, i, digest):
        count['look'] += 1
        return s.by.get((kind, num, i, digest))

    def seeds(s, num, st):
        b = b''.join(s.ask(4, num, j, st, b'') for j in range((2 * rho + 3) // 4))
        return [(fb(b[32 * e : 32 * e + 16]), fb(b[32 * e + 16 : 32 * e + 32])) for e in range(rho)]


NCAP = (t + 1) // 2
NG = -(-(k + r) // 4)


def mults(seeds):
    zs = []
    for ph, psi in seeds:
        l = [ph]
        for _ in range(ROWS - 1):
            l.append(mul(l[-1], psi))
        zs.append(l)
    return zs


def prove(log, msg, u, cols, g_of, skip=(), other=(), seeds=None):
    """Hash the columns and absorb the tops and g. Columns in skip are never queried, those in other hold another message."""
    st = D = log.ask(1, 0, 0, relation.cid(NAME, SHAPE, HH), msg + u)[:32]
    lv = [
        (
            rnd.randbytes(32)
            if x in skip
            else log.ask(2, 1, x, log.ask(2, 0, x, rnd.randbytes(32) if x in other else msg, c[:64])[:32], c[64:])[:32]
        )
        for x, c in enumerate(b''.join(map(unval, c)) for c in cols)
    ]
    for l in range(1, d + 1):
        lv = [log.ask(3, l, i, D, lv[2 * i] + lv[2 * i + 1])[:32] for i in range(len(lv) // 2)]
    for j in range(NCAP):
        st = log.ask(1, j + 1, 0, st, b''.join(lv[2 * j : 2 * j + 2]))[:32]
    if seeds:
        b = b''.join(unval(x) for p in seeds for x in p).ljust(192, b'\0')
        for j in range(3):
            log.plant[4, NCAP, j, st] = b[64 * j : 64 * j + 64]
    b = b''.join(map(unval, g_of(log.seeds(NCAP, st))))
    for j in range(NG):
        st = log.ask(1, NCAP + 1 + j, 0, st, b[64 * j : 64 * j + 64])[:32]
    return st


def read(log, st):
    """The reading: from the step that ends g back to the first step, and down to the columns."""
    ms, states = [], []
    for num in range(NCAP + NG, -1, -1):
        states.append(st)
        e = log.find(1, num, 0, st)
        if e is None:
            return None
        st = e[0]
        ms.append(e[1])
    ms.reverse()
    states.reverse()
    msg = ms[0][:32]
    lv = [x[i : i + 32] for x in ms[1 : NCAP + 1] for i in (0, 32)][:t]
    for l in range(d, 0, -1):
        nx = []
        for i, h in enumerate(lv):
            e = h and log.find(3, l, i, h)
            nx += [e[1][:32], e[1][32:]] if e else [None, None]
        lv = nx
    cols = []
    for x, h in enumerate(lv):
        e1 = h and log.find(2, 1, x, h)
        e0 = e1 and log.find(2, 0, x, e1[0])
        cols.append([fb((e0[1] + e1[1])[16 * i : 16 * i + 16]) for i in range(8)] if e0 and e0[0] == msg else None)
    b = b''.join(ms[NCAP + 1 :])
    return cols, log.seeds(NCAP, states[NCAP]), [fb(b[16 * i : 16 * i + 16]) for i in range(k + r)]


def kernel(M):  # a nonzero vector that all rows of M annihilate, or None
    piv, cols = {}, len(M[0])
    for row in M:
        row = list(row)
        for c, p in piv.items():
            if row[c]:
                f = row[c]
                row = [a ^ mul(f, b) for a, b in zip(row, p)]
        c = next((c for c in range(cols) if row[c]), None)
        if c is None:
            continue
        f = inv(row[c])
        row = [mul(f, a) for a in row]
        for c2, p in piv.items():
            if p[c]:
                f = p[c]
                piv[c2] = [a ^ mul(f, b) for a, b in zip(p, row)]
        piv[c] = row
    free = next((c for c in range(cols) if c not in piv), None)
    if free is None:
        return None
    return [1 if c == free else piv[c][free] if c in piv else 0 for c in range(cols)]


def dec(cols, seeds, g):
    # (1) the first k + 2r unerased columns that agree with g
    zs, T = mults(seeds), []
    for x, U in enumerate(cols):
        if U is None or len(T) == k + 2 * r:
            continue
        N = basis(x, k + r)
        v = dot(g, N)
        for q in range(rho):
            v ^= mul(N[q], dot(zs[q], U))
        if v == U[ROWS]:
            T.append((om(x), U))
    if len(T) < k + 2 * r:
        return None
    # (2) a common denominator D, from the parity checks of the code of degree below k + r on T
    Z = [1]
    for x, _ in T:
        Z = [a ^ mul(x, b) for a, b in zip([0] + Z, Z + [0])]
    Q = []  # Z / (X - x), and its value at x
    for x, _ in T:
        q, c = [], 0
        for a in reversed(Z[1:]):
            c = a ^ mul(c, x)
            q.append(c)
        e = 0
        for a in q:
            e = a ^ mul(e, x)
        Q.append((q[::-1], e))
    pre = [1]
    for _, e in Q:
        pre.append(mul(pre[-1], e))
    acc, wt = inv(pre[-1]), []
    for j in range(len(T) - 1, -1, -1):
        wt.append(mul(acc, pre[j]))
        acc = mul(acc, Q[j][1])
    wt.reverse()
    pw = []
    for (x, _), c in zip(T, wt):
        l = [c]
        for _ in range(2 * r - 1):
            l.append(mul(l[-1], x))
        pw.append(l)
    L = [[dot([p[e] for p in pw], [U[i] for _, U in T]) for e in range(2 * r)] for i in range(ROWS)]
    D = kernel([L[i][b : b + r + 1] for i in range(ROWS) for b in range(r)])
    if D is None:
        return None
    while not D[-1]:
        D.pop()
    f = inv(D[-1])
    D = [mul(f, a) for a in D]
    dw = []
    for (x, _), c in zip(T, wt):
        e = 0
        for a in reversed(D):
            e = a ^ mul(e, x)
        dw.append(mul(e, c))
    # (3) interpolate D U_i, divide by D, and write the quotient in the basis N; (4) read the bits
    sym = []
    for i in range(w):
        c = [mul(a, U[i]) for a, (_, U) in zip(dw, T)]
        p = [dot(c, [q[e] for q, _ in Q]) for e in range(k + r)]
        quo = [0] * (k + r)
        for e in range(k + r - 1, len(D) - 2, -1):
            a = quo[e - len(D) + 1] = p[e]
            for j in range(len(D) - 1):
                p[e - len(D) + 1 + j] ^= mul(a, D[j])
        for e in range(k + r - 1, -1, -1):
            for j in range(e):
                if NB[e] >> j & 1:
                    quo[j] ^= quo[e]
        sym += quo[H0:k]
    return [to_bits(x) >> s & F for x in sym[: NW // 2] for s in (0, 64)], len(D) - 1


def trial(case):
    alpha, a, msg = rnd.randbytes(32), rnd.randbytes(64), rnd.randbytes(32)
    words, u = witness(alpha, a)
    pub = V.words(u)
    assert holds(words, pub)
    sym = [fi(from_bits(words[2 * j] | words[2 * j + 1] << 64)) for j in range(NW // 2)]
    sym += [rel() for _ in range(w * m - len(sym))]
    f = [[rel() for _ in range(H0)] + sym[i * m : i * m + m] for i in range(w)]
    f += [[rel() for _ in range(k)] for _ in range(2)] + [[rel() for _ in range(k + r)]]
    Ns = [V.Nall(x, k + r) for x in range(n)]
    cols = [[V.dot(p, N) for p in f] for N in Ns]
    pts = list(range(k + r))
    true = [list(cols[x]) for x in pts]

    # g = f_7 + sum z_i f_i, by interpolation in the basis N on the first k + r columns
    def g_of(seeds):
        zs = mults(seeds)
        val = []
        for x, U in zip(pts, true):
            v = U[ROWS]
            for q in range(rho):
                v ^= V.mul(Ns[x][q], V.dot(zs[q], U))
            val.append(v)
        return solve_first(val)

    keep = set(rnd.sample(range(n), {'short': k + 2 * r - 1}.get(case, A)))
    if case in ('last', 'root'):
        keep = set(range(n - A, n))
    rest = set(range(n)) - keep
    skip = other = ()
    seeds = None
    if case in ('missing', 'short'):
        skip = rest
    if case == 'other message':
        other = rest
    if case in ('junk', 'last', 'fraction', 'root'):
        for x in rest:
            cols[x] = [rel() for _ in range(8)]
    # seeds planted in the oracle; e is orthogonal to the multipliers at the point c
    if case in ('fraction', 'root'):
        seeds = [(rel(), rel()) for _ in range(rho)]
        zs = mults(seeds)
        c = rel() if case == 'fraction' else om(n - A)
        s1 = V.mul(c, c) ^ c
        s2 = V.mul(s1, s1) ^ s1
        Nc = [1, c, s1, V.mul(c, s1), s2]
        zc = [V.dot(Nc, [z[i] for z in zs]) for i in range(ROWS)]
        e = [rel() for _ in range(ROWS)]
        e[0] = 0
        e[0] = V.mul(V.dot(zc, e), V.inv(zc[0]))
        for x in (keep if case == 'fraction' else [n - A]):
            s = V.inv(om(x) ^ c) if case == 'fraction' else 1
            for i in range(ROWS):
                cols[x][i] ^= V.mul(s, e[i])
        if case == 'fraction':  # g gains the polynomial (sum z_i e_i) / (X - c)
            for x, U in zip(pts, true):
                s = V.inv(om(x) ^ c)
                for i in range(ROWS):
                    U[i] ^= V.mul(s, e[i])
    log = Log()
    st = prove(log, msg, u, cols, g_of, skip, other, seeds)
    count.update(mul=0, look=0)
    out = dec(*read(log, st))
    if out is None:
        return 'no output', None, dict(count)
    ok = out[0] == words and holds(out[0], pub) and opening(out[0]) == (alpha, a) and blind(*opening(out[0]))[1] == u
    return 'the witness' if ok else 'WRONG', out[1], dict(count)


# the inverse of the matrix N_c(x) on the first k + r columns, for the test prover
_M = [V.Nall(x, k + r) + [int(x == j) for j in range(k + r)] for x in range(k + r)]
for c in range(k + r):
    j = next(j for j in range(c, k + r) if _M[j][c])
    _M[c], _M[j] = _M[j], _M[c]
    f = V.inv(_M[c][c])
    _M[c] = [V.mul(f, a) for a in _M[c]]
    for j in range(k + r):
        if j != c and _M[j][c]:
            f = _M[j][c]
            _M[j] = [a ^ V.mul(f, b) for a, b in zip(_M[j], _M[c])]


def solve_first(val):
    return [V.dot(row[k + r :], val) for row in _M]


print(
    f'{n} columns, {ROWS} rows of degree below {k}, multipliers of degree {r}, agreement {A}; Dec uses {k + 2 * r} columns'
)
worst = {'mul': 0, 'look': 0}
for case, what in (
    ('honest', 'all columns honest'),
    ('missing', f'all but {A} never queried'),
    ('other message', f'all but {A} hold another message'),
    ('junk', f'all but {A} random'),
    ('last', f'all but the last {A} random'),
    ('fraction', f'{A} columns of fractions, planted seeds'),
    ('root', 'one wrong column that agrees with g, planted seeds'),
    ('short', f'all but {k + 2 * r - 1} never queried'),
):
    res = [trial(case) for _ in range(3)]
    for x in worst:
        worst[x] = max([worst[x]] + [c[x] for *_, c in res])
    print(
        f'{what}: {[o for o, *_ in res]}, degree of D {[x for _, x, _ in res]}, products {max(c["mul"] for *_, c in res)}, look-ups {max(c["look"] for *_, c in res)}'
    )
steps = 1 + NCAP + NG + 31 + (w - 1).bit_length() + -(-k // 4)
print(
    f'most products {worst["mul"]} < 2^19: {worst["mul"] < 2**19}; look-ups from the last of {steps} steps at most {steps + t * (2**d - 1) + 2 * n} < 2^13'
)
