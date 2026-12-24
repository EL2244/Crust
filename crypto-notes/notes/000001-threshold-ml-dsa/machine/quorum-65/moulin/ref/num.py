"""Arithmetic for moulin.py: residues mod P and q as int64 arrays, extension fields, transforms, samplers."""
import functools
import numpy as np
from numba import njit, types
from numba.extending import intrinsic
from llvmlite import ir

P, Q = 16291530649, 8380417
EPS = pow(17, (P - 1) // 1944, P)
OM = pow(EPS, 3, P)
I64, U64 = np.int64, np.uint64
MLIST = [
    10284319957563350921408409634529692420, 10254850323457156143422119994116484471, 10166947123888609320431606395877591969,
    10022113031477703254980036842123656702, 9822804957630140070421410945720869162, 9572364723943624685123032427565552252,
    9274925869607311697408631764078536488, 8935300225553129083316134636015125134, 8558848601886537249350434829778818409,
    8151340437284912889086052027981386359, 7718807528280930755942682690343015136, 7267396986949883542471002186357848812,
    6803228375315511097203889212315821532, 6332259554109787835013169023789520309, 5860165193409452754324176767053452892,
    5392231162451351891333376672940110707, 4933267190363147583795230031628112739, 4487539315796465086574152705199316286,
    4058722768069509096180305738844923835, 3649875088603362540055255554298622309, 3263428546659435409250630683557892454,
    2901200257669050121164736497170075329, 2564417897190850662576759261549255637, 2253758531048394248374840479052580361,
    1969397855866785050432167973048482028, 1711067059206859141231770682960511420, 1478114552908806067934927904418170323,
    1269569989676806487265245013793569272, 1084208220064377254016916651142449009, 920611161410821576922291454894393165,
    777225907981923650367784465047592960, 652417789588364021854859228112237533, 544517463457408372289898546990454772,
    451861483337345136395905475538582539, 372826116570558077172819027925955179, 305854463921495251164681187810104577,
    249477171898715444625302738132101648, 202327210379852004662247246371729874, 163149319911483862047064660102876482,
    130804816087345026190219939313630251, 104272477853666074227769454374029861, 82646248729299911657028036124911251,
    65130451771891263217308208616054050, 51033167878652532901284263559402851, 39758359644726279543117529705799916,
    30797245890732976119456142545047602, 23719350668374820094108259061176818, 18163569653156370226761411783847223,
    13829519920101355559433053798848344, 10469368766499877501820396639250297, 7880275177333368880684914862389246,
    5897524607760441340981452821861351, 4388394204000150027214347316495083, 3246751101468817947523040440276536,
    2388360351313880212779303420547467, 1746860408685898650892024957971382, 1270351906370526956018967039577289,
    918538529092160928376049658687949, 660356116690952718121824414886585, 472026656013356763725957897563887,
    335476680288083365513433079165002, 237064018386997778869903453869029, 166562196451557196767086291735497,
    116357593177667621150045968196083, 80820310059310074530577949630766, 55815367388570917087859896479375,
    38326093592525444764834147683725, 26166330139439743167214955365232, 17762274195411121246912943067532,
    11988416313972185100140182424533, 8045120524507569580248050216951, 5367978726054503483740573060363,
    3561201191171786715919915598929, 2349036292068241675576231703026, 1540601923757045275764734155695,
    1004612639053560163749792192868, 651349872192874864187415117783, 419891921813808071583828079953,
    269133772649619562747003923088, 171516684011491963626851401398, 108680602366129917114435646148,
    68470767283283549946498750731, 42890967715033118635473764945, 26713696529450798607610302431,
    16542823025824626663456727577, 10185743888703795744638454443, 6235673579827187606575671945,
    3795609164886760126324939000, 2297138035718509380112241234, 1382293264253095263381242435,
    827029085359343182918224320, 491981607844739372628491038, 290994274673765508176227982,
    171130537245764139747102727, 100064049841315948130033837, 58174964994978847955136251,
    33628049500799395574663255, 19327457104608001609496467, 11044733743452111388124701,
    6275426915328424404931372, 3545184109785014150068619, 1991323434360544758459711,
    1112121682101972561914856, 617547408835065771610643, 340954001946948052036650,
    187166782012985346648317, 102157262662512133354869, 55439233079145642040882,
    29913874887906700760241, 16048543534584031589152, 8560636747512950410662,
    4540294316265715562628, 2394249667591059011072, 1255342863849612183827,
    654429357004893565783, 339211588531519499133, 174817973254584977823,
    89579570090092664089, 45639340422457907027, 23119436124171961546,
    11644547275190404572, 5831435439502028018, 2903593583280373334,
    1437486175552361598, 707585652265135509, 346307464096605099,
    168520282639466559, 81536111930753033, 39224309778336829,
    18761524064901078, 8922538118476523, 4219064860267897,
    1983588055456259, 927244486457764, 430967506894842,
    199160078103637, 91509786273137, 41806160811718,
    18989805876566, 8576463747855, 3851265683490,
    1719515900885, 763337160740, 336925674766,
    147862927715, 64519647794, 27991886434,
    12074797041, 5178869940, 2208501313,
    936413814, 394771193, 165474314,
    68964123, 28577441, 11774187,
]
TAIL = [sum(MLIST[k:]) for k in range(156)]                 # TAIL[k] = M_k + .. + M_155
assert TAIL[1] == 164999023481687556270983098898619259518 and TAIL[155] == 11774187
_THI = np.array([t >> 64 for t in TAIL], dtype=U64)
_TLO = np.array([t % 2**64 for t in TAIL], dtype=U64)

@intrinsic
def mulhi(ctx, a, b):
    def gen(context, builder, sig, args):
        w = ir.IntType(128)
        p = builder.mul(builder.zext(args[0], w), builder.zext(args[1], w))
        return builder.trunc(builder.lshr(p, ir.Constant(w, 64)), ir.IntType(64))
    return types.uint64(types.uint64, types.uint64), gen

@njit(cache=True, inline='always')
def mm(a, b, p, pi):
    k = I64(np.float64(a) * np.float64(b) * pi)
    r = I64(U64(a) * U64(b) - U64(k) * U64(p))
    if r < 0: r += p
    elif r >= p: r -= p
    return r

@njit(cache=True, inline='always')
def red(hi, lo, p, pi):
    """hi 2^64 + lo mod p, for values below 2^62 p."""
    k = U64((np.float64(hi) * 18446744073709551616.0 + np.float64(lo)) * pi)
    r = I64(lo - k * U64(p))
    r -= I64(np.float64(r) * pi) * p
    if r < 0: r += p
    if r >= p: r -= p
    return r

@njit(cache=True)
def digits(w, n, p, per):
    """n digits in base p, per for each chunk of eight 64-bit limbs."""
    out = np.empty(n, I64)
    x = np.empty(8, U64)
    up = U64(p)
    for c in range((n + per - 1) // per):
        for l in range(8): x[l] = w[8 * c + l]
        for k in range(min(per, n - per * c)):
            carry = U64(0)
            for l in range(8):
                lo = x[l] * up
                hi = mulhi(x[l], up)
                s = lo + carry
                if s < lo: hi += U64(1)
                x[l] = s
                carry = hi
            out[per * c + k] = I64(carry)
    return out

@njit(cache=True)
def _gauss(w, thi, tlo):
    n = len(w) // 2
    out = np.empty(n, I64)
    one = U64(1)
    for i in range(n):
        lo, hi = w[2 * i], w[2 * i + 1]
        l2 = (lo >> one) | ((hi & one) << U64(63))
        h2 = hi >> one
        a, b = 0, 155                                       # the count is the largest k with tail_k > y (tail_k falls as k grows)
        while a < b:
            k = (a + b + 1) // 2
            if thi[k] > h2 or (thi[k] == h2 and tlo[k] > l2): a = k
            else: b = k - 1
        out[i] = -a if (lo & one) == one else a
    return out

def gauss(b): return _gauss(np.frombuffer(b, dtype='<u8'), _THI, _TLO)

@njit(cache=True)
def _vmul(a, b, p):
    pi = 1.0 / p
    out = np.empty(len(a), I64)
    for i in range(len(a)): out[i] = mm(a[i], b[i], p, pi)
    return out

def mul(a, b, p=P):
    """Product of residues with broadcasting."""
    a, b = np.broadcast_arrays(np.asarray(a, dtype=I64), np.asarray(b, dtype=I64))
    return _vmul(np.ascontiguousarray(a).reshape(-1), np.ascontiguousarray(b).reshape(-1), p).reshape(a.shape)

@njit(cache=True)
def _mat(m, x, p):
    pi = 1.0 / p
    r, s = m.shape
    n = x.shape[1]
    out = np.empty((r, n), I64)
    lo, hi = np.empty(256, U64), np.empty(256, U64)
    for o in range(0, n, 256):
        w = min(256, n - o)
        for i in range(r):
            lo[:] = 0
            hi[:] = 0
            for k in range(s):
                c = U64(m[i, k])
                if c == 0: continue
                for j in range(w):
                    y = U64(x[k, o + j])
                    l = c * y
                    t = lo[j] + l
                    hi[j] += mulhi(c, y) + U64(t < l)
                    lo[j] = t
            for j in range(w): out[i, o + j] = red(hi[j], lo[j], p, pi)
    return out

def mat(m, x, p=P):
    """m (r by s) times x (s by anything)."""
    m, x = np.ascontiguousarray(m, dtype=I64), np.ascontiguousarray(x, dtype=I64)
    m = m.reshape(-1, x.shape[0])
    return _mat(m, x.reshape(x.shape[0], -1), p).reshape((m.shape[0],) + x.shape[1:])

@njit(cache=True)
def segsum(v, idx, n, p):
    out = np.zeros(n, I64)
    for i in range(len(v)):
        t = out[idx[i]] + v[i]
        out[idx[i]] = t - p if t >= p else t
    return out

def vsum(a, p=P):
    """Sum over axis 0."""
    a = np.asarray(a, dtype=I64)
    out = np.zeros(a.shape[1:], I64)
    for o in range(0, len(a), 1 << 18): out = (out + a[o:o + (1 << 18)].sum(axis=0)) % p
    return out

@njit(cache=True)
def _pow1(a, e, p, pi):
    r = I64(1)
    while e > 0:
        if e & 1: r = mm(r, a, p, pi)
        a = mm(a, a, p, pi)
        e >>= 1
    return r

@njit(cache=True)
def vpow(a, e, p):
    pi = 1.0 / p
    out = np.empty(len(a), I64)
    for i in range(len(a)): out[i] = _pow1(a[i], e, p, pi)
    return out

@njit(cache=True)
def vinv(a, p):
    """Inverses; 0 gives 0."""
    pi = 1.0 / p
    n = len(a)
    pre = np.empty(n + 1, I64)
    pre[0] = 1
    for i in range(n): pre[i + 1] = mm(pre[i], a[i], p, pi) if a[i] != 0 else pre[i]
    t = _pow1(pre[n], p - 2, p, pi)
    out = np.zeros(n, I64)
    for i in range(n - 1, -1, -1):
        if a[i] != 0:
            out[i] = mm(t, pre[i], p, pi)
            t = mm(t, a[i], p, pi)
    return out

_ODD = (P - 1) >> 3
_GEN = pow(17, _ODD, P)                                     # of order 8
def _log_table():
    v, keys = 1, []
    for k in range(8): keys.append(v); v = v * _GEN % P
    keys = np.array(keys, dtype=I64)
    o = np.argsort(keys)
    return keys, keys[o], o
_LT = functools.lru_cache(1)(_log_table)

def vsqrt(a):
    """Roots below P / 2, or None if some value is 0 or not a square."""
    pw, keys, o = _LT()
    u = vpow(a, (_ODD - 1) // 2, P)
    r = mul(u, a)                                           # a^((odd + 1) / 2)
    t = mul(u, r)                                           # a^odd = gen^k
    if (a == 0).any(): return None
    k = o[np.searchsorted(keys, t)]
    if (k & 1).any(): return None
    r = mul(r, pw[(-(k // 2)) % 8])
    return np.minimum(r, P - r)

@functools.lru_cache(None)
def powers(w, n, p=P):
    out, v = [], 1
    for _ in range(n): out.append(v); v = v * w % p
    return np.array(out, dtype=I64)

@functools.lru_cache(None)
def _vand(w, r, c, order): return powers(w, order)[np.outer(np.arange(r), np.arange(c)) % order]

def slots(a):
    """slot k of each polynomial is a(om^k), k < 648."""
    return mat(_vand(OM, 648, 256, 648), np.asarray(a).reshape(-1, 256).T).T
@functools.lru_cache(1)
def _back():
    L = mul(_vand(pow(OM, -1, P), 648, 648, 648), pow(648, -1, P))
    return (L[:256] - L[(np.arange(256) - 256) % 648]) % P
def unslots(v):
    """The coefficients of a b* from the products slot_k(a) slot_-k(b)."""
    return mat(_back(), np.asarray(v).reshape(-1, 648).T).T
NEG = -np.arange(648) % 648

@njit(cache=True)
def hadamard(a, p):
    """H256 on each row of 256 entries."""
    out = a.copy()
    for r in range(a.shape[0]):
        h = 1
        while h < 256:
            for o in range(0, 256, 2 * h):
                for j in range(o, o + h):
                    u, v = out[r, j], out[r, j + h]
                    s = u + v
                    out[r, j] = s - p if s >= p else s
                    s = u - v
                    out[r, j + h] = s + p if s < 0 else s
            h *= 2
    return out

# ---- extension fields F_p[Z] / (Z^d - c); elements are rows of d residues
def const(p): return 17 if p == P else 5

@njit(cache=True, inline='always')
def _mac(a, b, lo, hi, d):
    for i in range(d):
        x = U64(a[i])
        if x == 0: continue
        for j in range(d):
            y = U64(b[j])
            l = x * y
            s = lo[i + j] + l
            hi[i + j] += mulhi(x, y) + U64(s < l)
            lo[i + j] = s

@njit(cache=True, inline='always')
def _fin(lo, hi, out, d, c, p, pi):
    for k in range(d):
        out[k] = red(U64(0), U64(red(hi[k], lo[k], p, pi) + c * red(hi[k + d], lo[k + d], p, pi)), p, pi)
        lo[k] = lo[k + d] = hi[k] = hi[k + d] = 0

@njit(cache=True, inline='always')
def _em(a, b, out, t, d, c, p, pi):
    _mac(a, b, t[0], t[1], d)
    _fin(t[0], t[1], out, d, c, p, pi)

@njit(cache=True)
def _emul(a, b, c, p):
    pi = 1.0 / p
    n, d = a.shape
    out = np.empty((n, d), I64)
    t = np.zeros((2, 2 * d), U64)
    for r in range(n): _em(a[r], b[r], out[r], t, d, c, p, pi)
    return out

def emul(a, b, p=P):
    a, b = np.broadcast_arrays(np.asarray(a, dtype=I64), np.asarray(b, dtype=I64))
    d = a.shape[-1]
    return _emul(np.ascontiguousarray(a).reshape(-1, d), np.ascontiguousarray(b).reshape(-1, d), const(p), p).reshape(a.shape)

@njit(cache=True)
def _epows(g, n, c, p):
    pi = 1.0 / p
    d = len(g)
    out = np.zeros((n + 1, d), I64)
    out[0, 0] = 1
    t = np.zeros((2, 2 * d), U64)
    for r in range(n): _em(out[r], g, out[r + 1], t, d, c, p, pi)
    return out

_EP = {}
def epows(g, n, p=P):
    """g^0 .. g^n."""
    key = (bytes(np.asarray(g, dtype=I64)), p)
    if key not in _EP or len(_EP[key]) <= n:
        if len(_EP) > 4: _EP.clear()
        _EP.pop(key, None)
        _EP[key] = _epows(np.asarray(g, dtype=I64), n, const(p), p)
    return _EP[key][:n + 1]

@njit(cache=True)
def _scale_sum(w, a, p):
    pi = 1.0 / p
    n, d = w.shape
    out = np.zeros(d, I64)
    for r in range(n):
        x = a[r]
        for k in range(d):
            v = out[k] + mm(w[r, k], x, p, pi)
            out[k] = v - p if v >= p else v
    return out

def comb(g, b, a, p=P, first=1):
    """b + sum g^(k + first) a_k for residues a_k."""
    a = np.ascontiguousarray(a, dtype=I64)
    return (b + _scale_sum(np.ascontiguousarray(epows(g, len(a) + first, p)[first:first + len(a)]), a, p)) % p

@njit(cache=True)
def _edot(w, a, c, p):
    """out[e] = sum_j w[j] a[j, e] for elements."""
    pi = 1.0 / p
    n, m, d = a.shape
    out = np.zeros((m, d), I64)
    t = np.zeros((m, 2, 2 * d), U64)
    for j in range(n):
        for e in range(m): _mac(a[j, e], w[j], t[e, 0], t[e, 1], d)
    for e in range(m): _fin(t[e, 0], t[e, 1], out[e], d, c, p, pi)
    return out

def edot(w, a, p=P): return _edot(np.ascontiguousarray(w), np.ascontiguousarray(a), const(p), p)

@njit(cache=True)
def _rowdot(x, y, c, p):
    """out[j] = sum_e y[j, e] x[j, e] for elements."""
    pi = 1.0 / p
    n, m, d = x.shape
    out = np.zeros((n, d), I64)
    t = np.zeros((2, 2 * d), U64)
    for j in range(n):
        for e in range(m): _mac(y[j, e], x[j, e], t[0], t[1], d)
        _fin(t[0], t[1], out[j], d, c, p, pi)
    return out

def rowdot(x, y): return _rowdot(np.ascontiguousarray(x), np.ascontiguousarray(y), 17, P)

def einv(a, p=P):
    """The inverse by linear algebra on the matrix of the product."""
    d = len(a)
    rows = [[int(v) for v in emul(a, np.eye(d, dtype=I64)[k], p)] for k in range(d)]
    m = [[rows[k][i] for k in range(d)] + [int(i == 0)] for i in range(d)]
    for c in range(d):
        r = next(r for r in range(c, d) if m[r][c])
        m[c], m[r] = m[r], m[c]
        iv = pow(m[c][c], -1, p)
        m[c] = [v * iv % p for v in m[c]]
        for r in range(d):
            if r != c and m[r][c]:
                f = m[r][c]
                m[r] = [(u - f * v) % p for u, v in zip(m[r], m[c])]
    return np.array([m[i][d] for i in range(d)], dtype=I64)

@njit(cache=True)
def _den(xs, p):
    pi = 1.0 / p
    n = len(xs)
    out = np.ones(n, I64)
    for i in range(n):
        for j in range(n):
            if i != j: out[i] = mm(out[i], (xs[i] - xs[j]) % p, p, pi)
    return out

@functools.lru_cache(64)
def _dinv(xs, p): return vinv(_den(np.array(xs, dtype=I64), p), p)

@njit(cache=True)
def _lagm(xs, di, ys, p):
    pi = 1.0 / p
    n = len(xs)
    out = np.empty((len(ys), n), I64)
    for r in range(len(ys)):
        a = I64(1)
        for i in range(n):
            out[r, i] = mm(a, di[i], p, pi)
            a = mm(a, (ys[r] - xs[i]) % p, p, pi)
        a = I64(1)
        for i in range(n - 1, -1, -1):
            out[r, i] = mm(out[r, i], a, p, pi)
            a = mm(a, (ys[r] - xs[i]) % p, p, pi)
    return out

@functools.lru_cache(4096)
def lagm(xs, ys, p=P):
    """Row r holds the Lagrange weights of the points xs at ys[r]."""
    return _lagm(np.array(xs, dtype=I64), _dinv(xs, p), np.array(ys, dtype=I64).reshape(-1), p)

def elag(xs, g, p=P):
    """The Lagrange weights of the points xs at an element g."""
    xs = tuple(int(x) for x in xs)
    n, d = len(xs), len(g)
    fac = np.tile(np.asarray(g, dtype=I64), (n, 1))
    fac[:, 0] = (fac[:, 0] - np.array(xs, dtype=I64)) % p
    return mul(_prods(fac, const(p), p), _dinv(xs, p)[:, None], p)

@njit(cache=True)
def _prods(fac, c, p):
    pi = 1.0 / p
    n, d = fac.shape
    pre = np.zeros((n + 1, d), I64)
    suf = np.zeros((n + 1, d), I64)
    pre[0, 0] = 1
    suf[n, 0] = 1
    t = np.zeros((2, 2 * d), U64)
    for i in range(n):
        _em(pre[i], fac[i], pre[i + 1], t, d, c, p, pi)
        _em(suf[n - i], fac[n - 1 - i], suf[n - 1 - i], t, d, c, p, pi)
    out = np.empty((n, d), I64)
    for i in range(n): _em(pre[i], suf[i + 1], out[i], t, d, c, p, pi)
    return out

@functools.lru_cache(256)
def coefm(xs, p=P):
    """Row r gives coefficient r of the polynomial through values at xs."""
    n, cols = len(xs), []
    for i in range(n):
        c = [1]
        for j in range(n):
            if j != i: c = [((c[k - 1] if k else 0) - xs[j] * (c[k] if k < len(c) else 0)) % p for k in range(len(c) + 1)]
        cols.append(c)
    return mul(np.array(cols, dtype=I64).T, _dinv(xs, p)[None, :], p)

@njit(cache=True)
def _round(x, lam, e, p, q):
    pi = 1.0 / p
    out = np.empty(len(x), I64)
    for i in range(len(x)):
        v = mm(x[i], lam[i], p, pi)
        k = I64(np.float64(v) * np.float64(q) * pi)
        r = I64(U64(v) * U64(q) - U64(k) * U64(p))
        out[i] = (k + (2 * (r + e[i]) + p) // (2 * p)) % q
    return out

LAM = np.array([486] * 1280 + [108] * 1536, dtype=I64)
def rnd(x, e=None):
    """Round(X, e) on vectors of 2,816 coefficients, one after the other."""
    x = np.ascontiguousarray(x, dtype=I64).reshape(-1)
    e = np.zeros(len(x), I64) if e is None else np.ascontiguousarray(e, dtype=I64).reshape(-1)
    return _round(x, np.tile(LAM, len(x) // 2816), e, P, Q)

# ---- encodings
def encP(v):
    v = np.asarray(v, dtype=I64).astype(U64)
    n = len(v) // 2
    a, b = v[0:2 * n:2], v[1:2 * n:2]
    w = np.empty((n, 2), dtype='<u8')
    w[:, 0] = a | (b << U64(34))
    w[:, 1] = b >> U64(30)
    out = w.view(np.uint8).reshape(n, 16)[:, :9].tobytes()
    return out + (int(v[-1]).to_bytes(5, 'little') if len(v) % 2 else b'')

def lenP(n): return 9 * (n // 2) + 5 * (n % 2)

def decP(b, n):
    """n values, or None if one is out of range."""
    h = n // 2
    w = np.zeros((h, 16), dtype=np.uint8)
    w[:, :9] = np.frombuffer(b, dtype=np.uint8, count=9 * h).reshape(h, 9)
    w = w.view('<u8')
    out = np.empty(n, I64)
    out[0:2 * h:2] = w[:, 0] & U64(2**34 - 1)
    out[1:2 * h:2] = (w[:, 0] >> U64(34)) | (w[:, 1] << U64(30))
    if n % 2: out[-1] = int.from_bytes(b[9 * h:9 * h + 5], 'little')
    return None if (out >= P).any() else out

def encQ(v): return np.asarray(v, dtype='<u4').view(np.uint8).reshape(-1, 4)[:, :3].tobytes()

def decQ(b, n):
    w = np.frombuffer(b, dtype=np.uint8, count=3 * n).reshape(n, 3).astype(I64)
    out = w[:, 0] + 256 * w[:, 1] + 65536 * w[:, 2]
    return None if (out >= Q).any() else out

@njit(cache=True, inline='always')
def ml(a, b, p, pi):
    """a b mod p in (-2p, 2p), for |a| < 2^42."""
    return I64(U64(a) * U64(b) - U64(I64(np.float64(a) * np.float64(b) * pi)) * U64(p))

@njit(cache=True, inline='always')
def _pass(x, y, tw, n, h, r, p, pi):
    """Transforms of size h, stored at rows j h + k, are joined to size r h; values grow by less than 4p."""
    m, st = n // (r * h), n // (r * h)
    w3 = tw[n // 3]
    for j in range(m):
        for k in range(h):
            a, o = j * h + k, j * r * h + k
            z1 = tw[k * st]
            if r == 2:
                for c in range(16):
                    u, v = x[a, c], ml(x[a + m * h, c], z1, p, pi)
                    y[o, c] = u + v
                    y[o + h, c] = u - v
            else:
                z2 = tw[2 * k * st]
                for c in range(16):
                    u, v, w = x[a, c], ml(x[a + m * h, c], z1, p, pi), ml(x[a + 2 * m * h, c], z2, p, pi)
                    t = ml(v - w, w3, p, pi)
                    y[o, c] = u + v + w
                    y[o + h, c] = u - w + t
                    y[o + 2 * h, c] = u - v - t

@njit(cache=True)
def _odd(a, tw, itw, sc, p):
    pi = 1.0 / p
    n, m = a.shape
    out = np.empty((n, m), I64)
    x, y = np.zeros((n, 16), I64), np.zeros((n, 16), I64)
    for o in range(0, m, 16):
        w = min(16, m - o)
        for i in range(n):
            for c in range(16): x[i, c] = a[i, o + c] if c < w else 0
        for t in range(2):
            h = 1
            for r in (2, 2, 3, 3, 3, 3, 3):
                _pass(x, y, itw if t == 0 else tw, n, h, r, p, pi)
                x, y = y, x
                h *= r
            if t == 0:
                for i in range(n):
                    for c in range(16): x[i, c] = ml(x[i, c], sc[i], p, pi)
        for i in range(n):
            for c in range(w): out[i, o + c] = mm(x[i, c] + 32 * p, 1, p, pi)
    return out

def odd_points(X):
    """From entries at eps^(2j) (axis 0, 972 rows) to the values at eps^(2j + 1)."""
    return _odd(np.ascontiguousarray(X.reshape(972, -1)), powers(EPS * EPS % P, 972), powers(pow(EPS, -2, P), 972),
                mul(powers(EPS, 972), pow(972, -1, P)), P).reshape(X.shape)

@njit(cache=True)
def rowdot1(x, y):
    """out[j] = sum_e y[j, e] x[j, e] for residues y mod P and elements x."""
    n, m, d = x.shape
    out = np.zeros((n, d), I64)
    t = np.zeros((2, 2 * d), U64)
    for j in range(n):
        for e in range(m):
            c = U64(y[j, e])
            for k in range(d):
                v = U64(x[j, e, k])
                l = c * v
                s = t[0, k] + l
                t[1, k] += mulhi(c, v) + U64(s < l)
                t[0, k] = s
        _fin(t[0], t[1], out[j], d, 17, P, 1.0 / P)
    return out

@njit(cache=True)
def scores(base, t0, t1, cost):
    """out[512 e + k] = sum of cost at base + t0[k] + t1[e] mod 1024."""
    out = np.empty(512 * len(t1), I64)
    for e in range(len(t1)):
        b = base.astype(np.int32) + t1[e]
        for k in range(512):
            s = 0
            for n in range(1536): s += cost[(b[n] + t0[k, n]) & 1023]
            out[512 * e + k] = s
    return out
