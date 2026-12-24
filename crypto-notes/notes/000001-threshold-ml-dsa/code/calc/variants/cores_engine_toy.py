"""The circuit of proofs/cores.md, section 3, on real shares: nine parties, four corrupt, 126 seeds, the standard's modulus.

Run:  python3 cores_engine_toy.py        (numpy and scipy, about two minutes)

Real: bits have points in GF(32), the top in GR(16, 5), and residues in F_q. Seven dealers give two outputs by a small matrix, and each gate is a Show.
Ideal: the check of section 4 reads each row and the nine sums of the link in the clear, with no folds, proof in the exponent, tags, echoes or packing.
A block opens in the clear, and a release shows the sum of the entries less c s2, up to a noise of deviation 1,600, at each place that passes the window. J has no offset of half an arc.
Part 1 runs cores and attempts in both forms of the top, counts Shows and tests each lift against its range.
Part 2 plays a false square, a false reply on a top bit, an old dither, a false tie, a known dither and a dealer in two columns.
The readers of part 2 get what the coordinator and parties 5 to 8 see. Only places near an edge tell anything, so they are drawn directly, each with a challenge of its own.
Part 3 plays a point off its polynomial among nine parties with three corrupt, on a check of one row with one level. The batch fails there, and its last lists show the carried wire if two panels differ.
"""
import itertools, sys
import numpy as np
from scipy.optimize import minimize
from scipy.special import log_ndtr
from _cores import noise, shows
q = 8380417; N, f, n = 9, 4, 2048; b, r, r2 = 18, 11, 9; cell = (q - 1) >> r; rng = np.random.default_rng(7); fails = []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: fails.append(name)
def mul(a, c, m):
    o = np.zeros(np.broadcast_shapes(a.shape, c.shape)[:-1] + (9,), np.int64)
    for i in range(5): o[..., i:i + 5] += a[..., i:i + 1] * c
    for i in (8, 7, 6, 5): o[..., i - 3] -= o[..., i]; o[..., i - 5] -= o[..., i]
    return o[..., :5] % m
one = np.array([1, 0, 0, 0, 0]); X = [np.array([(j >> i) & 1 for i in range(5)]) for j in range(1, N + 1)]
def inv(a):
    o = one
    for _ in range(31 * 8 - 1): o = mul(o, a, 16)      # the units of GR(16, 5) have exponent 31 * 8
    return o
def weights(S):      # Lagrange weights at 0 among the parties of S
    out = {}
    for j in S:
        p = one
        for i in S:
            if i != j: p = mul(p, mul(X[i], inv((X[i] - X[j]) % 16), 16), 16)
        out[j] = p
    return out
Us = list(itertools.combinations(range(N), f)); IX = [inv(x) for x in X]; C = (5, 6, 7, 8); HID = Us.index(C)      # the corrupt parties lack the seed of their own set alone
PH = np.zeros((len(Us), N, 5), np.int64); PQ = np.zeros((len(Us), N), object)
for k, U in enumerate(Us):
    for j in range(N):
        p, z = one, 1
        for u in U: p = mul(p, (one - mul(X[j], IX[u], 16)) % 16, 16); z = z * (1 - (j + 1) * pow(u + 1, -1, q)) % q
        PH[k, j], PQ[k, j] = p, z
PQ = PQ.astype(np.int64); PF = PH.reshape(len(Us), -1).astype(float); LQ = []
for j in range(N):
    z = 1
    for i in range(N):
        if i != j: z = z * (i + 1) * pow(i - j, -1, q) % q
    LQ.append(z)
L = np.array(list(weights(range(N)).values()))[:, None, :]; LQ = np.array(LQ)[:, None]
def pieces(m, p=None): x = rng.integers(0, m, (n, len(Us))); x[:, [p in U for U in Us]] = 0; return x
seen = lambda x: x.sum(1) - x[:, HID]      # the part of a value that the corrupt parties can form from their seeds
ring = lambda x, m: (x @ PF).astype(np.int64).reshape(n, N, 5).transpose(1, 0, 2) % m
modq = lambda x: np.array([(x * PQ[:, j] % q).sum(1) % q for j in range(N)])
const = lambda v: v[None, :, None] * one
val = lambda w, m: mul(L, w, m).sum(0)[:, 0] % m
centre = lambda v, m=q: (v + m // 2) % m - m // 2
cnt, rows = [0], []      # rows: (kind, number of places at which the row is false)
def send(terms, m): pad = rng.integers(0, m, terms.shape); pad[-1] = -pad[:-1].sum(0); return ((terms + pad) % m).sum(0) % m
def show(form, mask=None, kind='gate', lie=0):
    cnt[0] += kind == 'gate'; mu = ring(pieces(2), 2) if mask is None else mask; t = mul(L, form - mu, 2)[..., 0]; e = (send(t, 2) + lie) % 2
    rows.append((kind, np.count_nonzero((t.sum(0) - e) % 2))); return (mu + const(e)) % 2, e
def enter(bits, p): x = pieces(2, p); return (ring(x, 2) + const((bits - x.sum(1)) % 2)) % 2
M2 = lambda a, c: mul(a, c, 2)
maj = lambda x, y, z: (M2(x + z, y + z) + z) % 2
def add(ops, places, extra=None):
    cols = [[o[i] for o in ops if o[i] is not None] + (extra[i] if extra else []) for i in range(places)]; out = []
    for i in range(places):
        c = cols[i]
        if i == places - 2 and len(c) > 1:
            pre, form = c[0], 0
            for x in c[1:]: form = form + M2(pre, x); pre = (pre + x) % 2
            cols[i + 1].append(show(form % 2)[0]); c = [pre]
        while i < places - 2 and len(c) > 1:
            if len(c) > 2: x, y, z = c.pop(), c.pop(), c.pop(); cols[i + 1].append(show(maj(x, y, z))[0]); c.insert(0, (x + y + z) % 2)
            else: x, y = c.pop(), c.pop(); cols[i + 1].append(show(M2(x, y))[0]); c.insert(0, (x + y) % 2)
        out.append(sum(c) % 2)
    return out
neg = lambda o: [(x + one) % 2 for x in o]
enc = lambda x: np.minimum(x + x // 1023, 2 ** 23 - 1); gam = lambda F: F - (F >> 10)
def dabit(bits, lie=0):
    x = pieces(2 ** bits); R = ring(x, 2 ** bits); m = 2 ** bits; t = mul(L, mul(R, R, m) + R, m)[..., 0]; e = (send(t, m) + lie) % m
    rows.append(('square', np.count_nonzero((t.sum(0) - e) % m))); rows.append(('odd', np.count_nonzero(e & 1)))
    root = np.array([next((t for t in range(0, m, 2) if (t * t + t) % m == v), 0) for v in range(m)])[e]; u = np.array([pow(-1 - 2 * t, -1, m) for t in range(m)])[root]
    return R % 2, (R - const(root)) * u[None, :, None] % m
def lifted(top, lie=0):      # step 4 of a new block; lie turns the reply on the lowest top bit
    T = 8 * top[3] % 16
    for i in range(3): rb, rz = dabit(4 - i); e = show(top[i], rb, 'top bit', lie * (i == 0))[1]; T = (T + 2 ** i * (const(e) + (1 - 2 * e)[None, :, None] * rz)) % 16
    return T
E = np.array([[0, 0, 1, 1, 1, 1, 1], [1, 1, 0, 0, -1, -1, 1]])      # a matrix for f = 4
def core(dealers=range(7), shift=0, near=None):
    """A core on two lines. The dealer of the last column enters the bits of its value plus shift. near gives the residues of both lines, by the hidden pieces of columns 3 and 0."""
    xs = [pieces(q, p) for p in dealers]; start, idx, sums = len(rows), [], 0
    if near is not None:
        for line, col in ((0, 3), (1, 0)): xs[col][:, HID] = (xs[col][:, HID] + near[line] - E[line] @ [x.sum(1) % q for x in xs]) % q
    xi = np.array([modq(x) for x in xs])
    for col, (p, x) in enumerate(zip(dealers, xs)):
        F = enc((x.sum(1) + shift * (col == 6)) % q); a = -gam(F) % 16; w = [enter((F >> i) & 1, p) for i in range(23)]; a = [(w[0] + w[10]) % 2] + [enter((a >> i) & 1, p) for i in (1, 2, 3)]
        borrow = M2(w[10] + one, w[0])
        for i in (1, 2, 3): own = a[i] + w[10 + i] + w[i]; rows.append(('own', np.count_nonzero(val((own + borrow) % 2, 2)))); borrow = maj(w[10 + i] + one, w[i], own)
        lam = rng.integers(0, q, (9, n)); B = sum(val(x, 2) << i for i, x in enumerate(w)); v = (LQ * xi[col] % q).sum(0) % q
        sums = sums + (lam * ((gam(B) - v) % q) % q).sum(1); idx.append(w[23 - b:] + a)
    rows.append(('link', np.count_nonzero(sums % q)))
    s = cnt[0]; A, B, D = (add(idx[i:i + 2], b + 4) for i in (0, 2, 4)); lines = [add([B, D, idx[6]], b + 4), add([A, neg(D), idx[6]], b + 4)]; used = (cnt[0] - s) / 2; out = []
    for row, e, (P, Nn, nc) in zip(lines, E, ((5, 0, 0), (3, 2, 1))):
        m = row[b - 5:b]; pr = {k: show(M2(m[k[0]], m[k[1]]))[0] for k in ((0, 1), (0, 2), (1, 2), (3, 4))}; pr[(0, 1, 2)] = show(M2(pr[(0, 1)], m[2]))[0]; k = 2 ** (23 - b)
        out.append(dict(xi=np.tensordot(e, xi, 1) % q, m=m, pr=pr, top=row[b:], T=lifted(row[b:]), guess=e @ [seen(x) % q for x in xs] % q, mean=(P - Nn) * (k - 1) / 2 + nc * q / 2 ** b,
                        Lo=int(np.ceil(P * k + Nn + (nc - 1) * q / 2 ** b)), Up=int(np.ceil(P + Nn * k - nc * q / 2 ** b)) + 16))
    for c in out: c['rows'] = rows[start:]
    return out, used
def linear(c, ids, table):   # a function of a digit, as a form in its monomials (Moebius transform), with public coefficients for each coefficient
    k = len(ids); t = table.copy()
    for i in range(k):
        for s in range(2 ** k):
            if s >> i & 1: t[s] ^= t[s ^ (1 << i)]
    o = const(t[0])
    for s in range(1, 2 ** k):
        key = tuple(ids[i] for i in range(k) if s >> i & 1); o = o + t[s][None, :, None] * (c['m'][key[0]] if len(key) == 1 else c['pr'][key])
    return o % 2
def attempt(c, top, dither=None, lie=0, holders=range(f + 1), clear=False):
    """An attempt on the core c. With clear the coordinator names a J on the grid whose part below the top is zero. view holds what the coordinator and the corrupt parties see."""
    w = rng.integers(0, q, (N, n)); i16 = pow(16, -1, q); start = len(rows); own = np.zeros((N, n), np.int64)
    if top == 'ring': u = dither if dither is not None else pieces(16); U = u.sum(1); own = LQ * modq(u) % q; Uz = ring(u, 16); known = seen(u)
    else:
        u = dither if dither is not None else [[pieces(2, p) for _ in range(4)] for p in holders]
        for p, y in zip(holders, u): own[p] = sum((x.sum(1) % 2) << i for i, x in enumerate(y))
        U = own.sum(0); known = sum((seen(x) % 2) << i for y in u for i, x in enumerate(y))
    d = np.full((N, n), q - 1)
    while (d == q - 1).any():      # a term equal to q - 1 voids the attempt, and here new pads stand for the next one
        pad = rng.integers(0, q, (N, n)); pad[-1] = -pad[:-1].sum(0); d = (w + (own - LQ * c['xi'] % q) % q * i16 + pad) % q
    cells = (d // cell).sum(0); J = (cells + N // 2) % 2 ** r; J2 = ((J + 2 ** (r - r2 - 1)) >> (r - r2)) % 2 ** r2; J2 = J2 & ~31 if clear else J2; D = (J2 << (r - r2)) * cell
    err = centre(d.sum(0) - D); lo, hi, jt = J2 & 7, (J2 >> 3) & 3, J2 >> 5
    g1 = linear(c, (0, 1, 2), [(lo + s >= 8).astype(np.int64) for s in range(8)]); g2 = linear(c, (3, 4), [(hi + s >= 4).astype(np.int64) for s in range(4)]); p2 = linear(c, (3, 4), [(hi + s == 3).astype(np.int64) for s in range(4)])
    s0 = cnt[0]
    if top == 'ring': rb, rz = dabit(4, lie); kap, e = show((M2(p2, g1) + g2) % 2, rb); W = val((c['T'] + Uz + const(e) + (1 - 2 * e)[None, :, None] * rz) % 16, 16)
    else:
        kap, _ = show((M2(p2, g1) + g2) % 2); o = add([c['top']], 4, [[ring(y[i], 2) for y in u] + ([kap] if i == 0 else []) for i in range(4)]); W = sum(val(x, 2) << i for i, x in enumerate(o))
    w1 = (W + jt) % 16; x = ((LQ * c['xi'] % q).sum(0) + 16 * D) % q; Xt = (16 * ((w.sum(0) - err) % q) + U) % (16 * q); lift = (Xt - q * w1 + 4 * q) % (16 * q) - 4 * q
    return dict(kap=val(kap, 2), ok=((lift - x) % q == 0).all(), out=int(((lift < -c['Up']) | (lift >= q + c['Lo'])).sum()), false=(x >= c['Lo']) & (x < q - c['Up']) & (lift != x), err=err.std(), u=u, shows=cnt[0] - s0,
                x=x, w=w.sum(0) % q, rows=c['rows'] + rows[start:], view=dict(w1=w1, W=(w1 - jt) % 16, D=D, low=J2 & 31, e=centre(cells * cell + N * cell // 2 - D), U=known, Lo=c['Lo'], Up=c['Up'], mean=c['mean']))
passes = lambda a, drop='': all(bad == 0 for kind, bad in a['rows'] if kind != drop)      # the verdict of the batch, with one kind of row left out
failing = lambda a: sorted({kind for kind, bad in a['rows'] if bad})

print('Part 1, honest runs')
cs, used = core(); mat = dict(k=2, dealers=7, cols=[[[0, 1], 2], [[1, 0], 2], [[1, -1], 2], [[1, 1], 1]])
print('Shows for one output', used, '| ranges of the two rows', [(c['Lo'], c['Up']) for c in cs]); check('the count of Shows is that of _cores.py', used == shows(mat, b + 4))
for top in ('ring', 'binary'):
    R = [attempt(c, top) for c in cs for _ in range(12)]; h = np.bincount(np.concatenate([a['view']['w1'] for a in R]), minlength=16); chi = ((h - h.mean()) ** 2 / h.mean()).sum(); dev = np.mean([a['err'] for a in R])
    print(top, 'top:', len(R) * n, 'coefficients, Shows for an attempt', R[0]['shows'], ', error deviation %.0f against %.0f, chi-square of w1 on 15 degrees %.1f' % (dev, noise(N, r, r2), chi))
    check('the check passes, no lift leaves its range, w1 is uniform and the error is as computed', all(passes(a) and a['ok'] and a['out'] == a['false'].sum() == 0 for a in R) and chi < 38 and abs(dev / noise(N, r, r2) - 1) < 0.02)

print('Part 2, moves beside four corrupt parties')
s2 = rng.integers(-4, 5, 256); BETA, NEAR, CORES, TIE = 196, 600, 5, 32000
def challenges(m):
    c = np.zeros((m, 256), np.int8); np.put_along_axis(c, np.argsort(rng.random((m, 256)), axis=1)[:, :49], rng.choice([-1, 1], (m, 49)).astype(np.int8), axis=1); return c
def near(at, width, **kw):
    """A core is uniform and apart from c. So at the places where psi' - 16 Gamma J lies near at, this value is uniform there, and the core is this value plus 16 c s2."""
    ch = [challenges(n) for _ in cs]
    return list(zip(core(near=[(at + round(c['mean']) + rng.integers(-width, width, n) + 16 * (h @ s2)) % q for c, h in zip(cs, ch)], **kw)[0], ch))
def opened(a, h):      # psi', the test of the window, and the release on places that pass
    psi = (a['x'] - 16 * (h @ s2)) % q; v = a['view']; inside = (psi >= v['Lo'] + 16 * BETA) & (psi < q - v['Up'] - 16 * BETA)
    return psi, inside, np.where(inside, (a['w'] - h @ s2 - np.rint(rng.normal(0, 1600, n)).astype(np.int64)) % q, -1)
arc = lambda v, psi, z: np.abs(centre(q * np.arange(16)[:, None] + psi - 16 * ((z - v['e']) % q), 16 * q)).argmin(0)      # the arc of psi', from a release
def fit(a, side, c, dev=32 * (5 / 12) ** .5):      # side is 1 where a + 16 c s2 lies above the cut
    c = c.astype(np.float32)
    def cost(p):
        u = side * (a + 16 * (c @ p.astype(np.float32))) / dev; l = log_ndtr(u); g = np.exp(-u * u / 2 - l) / np.sqrt(2 * np.pi) * side / dev
        return -l.sum(), -16 * (g.astype(np.float32) @ c).astype(float)
    return np.clip(np.rint(minimize(cost, np.zeros(256), jac=True, method="L-BFGS-B", options=dict(maxiter=3000)).x), -4, 4)
def play(cores, batches, read, drop='', at=0):
    """batches gives the attempts on a core, of which the last opens. read gives, from views alone, the places that lie above the cut and the places that it uses."""
    got, share = [], []
    for c, h in cores:
        R = batches(c)
        if not all(passes(a, drop) for a in R): return 'the batch fails on rows of kind ' + ', '.join(sum((failing(a) for a in R), [])), None
        psi, inside, z = opened(R[-1], h); v = [a['view'] for a in R]; above, use = read(v, psi, z); share.append(inside.mean())
        got.append((centre(psi - 16 * v[-1]['D'] - at)[use] - v[-1]['mean'], np.where(above, 1, -1)[use], h[use]))
    a, side, h = (np.concatenate(x) for x in zip(*got)); right = int((fit(a, side, h) == s2).sum())
    return '%s of 256 coefficients of s2 from %d places, and %.2f of the places near the edge pass the window' % (right if right >= 64 else 'under 64', len(a), np.mean(share)), (right, np.mean(share))
def trio(name, move, ruled, idle, inside):      # the move with its rule dropped, the move under all rules, and a run with no move
    check('%s: %s' % (name, move[0]), move[1][0] == 256 and abs(move[1][1] - inside) < .05)
    if ruled: check('   control, the same move under all rules: ' + ruled[0], ruled[1] is None)
    check('   control, %s: %s' % (idle[0], idle[1][0]), idle[1][1][0] < 64)
def calm(cores, top, **kw):      # with no move a release shows the arc w1 at each place, and so nothing
    off = all_ = 0
    for c, h in cores: a = attempt(c, top, **kw); psi, inside, z = opened(a, h); off += (inside & (a['view']['w1'] != arc(a['view'], psi, z))).sum(); all_ += inside.sum()
    return 'w1 is not the arc of the release at %d of %d places' % (off, all_), (64 * off,)
zero = sum((near(0, NEAR) for _ in range(CORES)), [])      # each play below is a world of its own, in which these cores open once
print('     the %d places near an edge stand for 2^%.1f openings of one polynomial, or as many releases in the plays that read releases' % (2 * CORES * n, np.log2(2 * CORES * n * q / (256 * 2 * NEAR))))

st = rng.bit_generator.state; h = attempt(cs[0], 'ring'); rng.bit_generator.state = st; l = attempt(cs[0], 'ring', lie=2); dlt = (l['view']['W'] - h['view']['W']) % 16; moves = [sorted(set(dlt[h['kap'] == k].tolist())) for k in (0, 1)]
check('a square that is off by 2 moves w1 by %s or %s with the carry' % tuple(moves), moves == [[6], [10]])
square = lambda v, psi, z: ((v[0]['w1'] - arc(v[0], psi, z)) % 16 == 6, z >= 0)
trio('a false square, with no row on squares, and releases', play(zero, lambda c: [attempt(c, 'ring', lie=2)], square, 'square'), play(zero, lambda c: [attempt(c, 'ring', lie=2)], square),
     ('true squares', calm(zero, 'ring')), 1)

def turned(c): start = len(rows); T = lifted(c['top'], 1); return dict(c, T=T, rows=c['rows'] + rows[start:])
# A false reply moves w1 by 1 or -1 with the lowest top bit. The core is 0 modulo 16, so this bit and the parity of psi' - 16 Gamma J give the side.
topbit = lambda v, psi, z: (((v[0]['w1'] - arc(v[0], psi, z)) % 16 == 15) == (centre(psi - 16 * v[0]['D']) % 2 == 1), z >= 0)
trio('a false reply on the lowest top bit, with no row on it, and releases', play(zero, lambda c: [attempt(turned(c), 'ring')], topbit, 'top bit'), play(zero, lambda c: [attempt(turned(c), 'ring')], topbit),
     ('true replies', play(zero, lambda c: [attempt(c, 'ring')], topbit)), 1)

for top in ('ring', 'binary'):
    a = attempt(cs[0], top); s = attempt(cs[0], top, a['u']); t = attempt(cs[0], top); hit = lambda y: float((((y['view']['W'] - a['view']['W']) % 16) == ((y['kap'] - a['kap']) % 16)).mean())
    check('%s top, two tops on one core show the difference of carries: old dither %.3f, fresh dither %.3f' % (top, hit(s), hit(t)), hit(s) == 1 and hit(t) < 0.09)
def twice(c, old): a = attempt(c, 'binary', clear=True); return [a, attempt(c, 'binary', a['u'] if old else None)]      # the first attempt has no carry, shows its top and is closed
carry = lambda v, psi, z: ((v[1]['W'] - v[0]['W']) % 2 == 0, v[1]['low'] > 0)
trio('an old dither, binary top, and openings', play(zero, lambda c: twice(c, True), carry), None, ('a fresh dither', play(zero, lambda c: twice(c, False), carry)), 1)

cf = core(shift=TIE)[0]; R = [attempt(c, 'ring') for c in cf for _ in range(6)]; lifts = sum(int((a['false'] & opened(a, challenges(n))[1]).sum()) for a in R); want = sum(n * (TIE - a['view']['mean'] - a['view']['Up'] - 16 * BETA) / q for a in R)
check('a tie that is off by 32,000 gives %d false lifts at places that pass the window, %.0f expected, and only rows of kind %s are false' % (lifts, want, ', '.join(failing(R[0]))), abs(lifts - want) < 4 * want ** .5 and failing(R[0]) == ['link'])
tied = sum((near(-TIE, NEAR, shift=TIE) for _ in range(CORES)), []); tie = lambda v, psi, z: ((v[0]['w1'] - arc(v[0], psi, z)) % 16 == 1, z >= 0); true = near(-TIE, NEAR)
trio('a false tie, with no sums of the link, and releases', play(tied, lambda c: [attempt(c, 'binary', clear=True)], tie, 'link', -TIE), play(tied, lambda c: [attempt(c, 'binary', clear=True)], tie, '', -TIE),
     ('a true tie on one core', calm(true, 'binary', clear=True)), 1)

# w1 + psi' - U' modulo 16 is 0 where psi' + 16 c s2 is the lift, and 1 or 15 at a wrap.
wide = sum((near(0, 5000) for _ in range(3)), []); stat = {}
for holders in (C, (0,) + C):
    sure = right = wraps = sure_right = inside = passing = 0
    for c, h in wide:
        a = attempt(c, 'binary', holders=holders, clear=True); v = a['view']; psi, ins, _ = opened(a, h); t = (v['w1'] + psi - v['U']) % 16; wr = (t == 1) | (t == 15)
        good = np.where(t == 1, h @ s2 > 0, h @ s2 < 0); far = wr & np.where(t == 1, psi < q - v['Up'], psi >= v['Lo']) & ((t == 1) == (psi > q // 2))
        wraps += wr.sum(); right += (wr & good).sum(); sure += far.sum(); sure_right += (far & good).sum(); inside += (wr & ins).sum(); passing += ins.sum()
    stat[len(holders)] = (wraps, right / wraps, sure, sure_right / sure, inside, passing)
check('a known dither shows the sign of c s2: %d wraps, %.3f right; %d of them beyond the range of the cut, %.3f right; %d among the %d places that pass the window' % stat[f], stat[f][3] == 1 and stat[f][1] > .95 and stat[f][4] == 0 < stat[f][5])
check('   control, f + 1 holders of dithers: %d places read as wraps, %.3f right; %d beyond the range, %.3f right' % stat[f + 1][:4], abs(stat[f + 1][1] - .5) < .1 and abs(stat[f + 1][3] - .5) < .12)
dith = lambda v, psi, z: ((v[0]['U'] - v[0]['w1'] - centre(psi)) % 2 == 0, v[0]['low'] == 0)
trio('a known dither, with f holders, all corrupt, and openings', play(zero, lambda c: [attempt(c, 'binary', holders=C, clear=True)], dith), None,
     ('f + 1 holders', play(zero, lambda c: [attempt(c, 'binary', holders=(0,) + C, clear=True)], dith)), 0)

def picked(dealers, distinct):      # the coordinator names the dealers, and one opening under one challenge follows
    if distinct and len(set(dealers)) < len(dealers): return 'refused'      # the test of row A7 at a join
    c = core(dealers)[0][0]; a = attempt(c, 'binary'); ch = challenges(1)[0]; h = np.zeros((n, 256), np.int8); h[:256] = [np.r_[ch[i::-1], -ch[:i:-1]] for i in range(256)]
    psi = opened(a, h)[0]; assert passes(a)
    return int((np.rint(np.linalg.solve(h[:256].astype(float), centre(c['guess'] + 16 * a['view']['D'] - psi)[:256] / 16)) == s2).sum())
got = picked((0, 1, 5, 6, 7, 8, 5), False), picked((0, 1, 5, 6, 7, 8, 5), True), picked((0, 1, 5, 6, 7, 8, 2), True)
check('dealers from the request, with no test that they are distinct, and a corrupt one in two columns of a line: %d of 256 coefficients of s2 from one opening; control, this test: %s; control, the best list of distinct dealers: %d' % got, got[0] == 256 and got[1] == 'refused' and got[2] < 10)

print('Part 3, a point off its polynomial, f = 3 among 9')
# Wires are whole elements, and dealings are ideal. The row is c = a y for a carried wire a and a new wire y, whose mask is off by 1 at honest party 0.
# Each place has a check of its own. A batch has one check for all rows, whose gap is one form of 260 bits on the points of party 0 (seed_dealt_toy.py runs such a check on real dealings).
C3, T2 = (6, 7, 8), X[1]; W2 = {}
def at0(pts, S):
    if S not in W2: W2[S] = {j: w % 2 for j, w in weights(S).items()}
    return sum(M2(w, pts[j]) for j, w in W2[S].items()) % 2
def share():
    out, co = [], rng.integers(0, 2, (4, n, 5))
    for j in range(N): out.append((M2((M2((M2(co[3], X[j]) + co[2]) % 2, X[j]) + co[1]) % 2, X[j]) + co[0]) % 2)
    return np.array(out)
fits = lambda pts: all((at0(pts, (0, 1, 2, 3)) == at0(pts, (1, 2, 3, j))).all() for j in range(4, N))
def over(a): s = M2(a, a); t = M2(s, s); u = M2(t, t); return M2(M2(s, t), M2(u, M2(u, u)))      # a^30
def level(off, first, second, form):
    a, my, zc, z1, z2, x0, y0 = (share() for _ in range(7)); my[0] = (my[0] + off * one) % 2; y = (my + rng.integers(0, 2, (n, 5))) % 2
    shown = lambda phi, mask, panel: (mask + at0((phi + mask) % 2, panel)) % 2
    c = shown(M2(a, y), zc, first)
    if form:      # eight sums with weights in GF(32), each under a blind, stand for one with weights of 260 bits
        for _ in range(8):
            if not fits((share()[:, 0] + sum(M2(rng.integers(0, 2, (n, 5)), s).sum(1) for s in (my, zc, z1, z2, x0, y0))) % 2): return None
    line = lambda u, v, t: (M2((t + one) % 2, u) + M2(t, v)) % 2
    h1, h2 = shown(M2(x0, y0), z1, second), shown(M2(line(a, x0, T2), line(y, y0, T2)), z2, second)
    z = (rng.integers(3, 32, n)[:, None] >> np.arange(5)) & 1; z1_, z2_, t1 = (z + one) % 2, (z + T2) % 2, (T2 + one) % 2
    mu = M2(M2(z1_, z2_), over(T2)), M2(M2(z, z2_), over(t1)), M2(M2(z, z1_), over(M2(T2, t1)))
    F, G, H = line(a, x0, z), line(y, y0, z), (M2(mu[0], c) + M2(mu[1], h1) + M2(mu[2], h2)) % 2
    good = fits(F) and fits(G) and fits(H) and (M2(at0(F, (0, 1, 2, 3)), at0(G, (0, 1, 2, 3))) == at0(H, (0, 1, 2, 3))).all()
    # The reader has the last lists, the coin and the points of parties 6 to 8.
    S = (1,) + C3; rest = (M2(at0(F, S), at0(G, S)) + at0(H, S) + M2(W2[second][0], M2(z1_, F[0]))) % 2
    pts = {j: a[j] for j in C3}; pts[0] = M2(rest, over(M2(mu[0], (W2[first][0] + W2[second][0]) % 2)))
    return good, float((at0(pts, (0,) + C3) == at0(a, (0, 1, 2, 3))).all(1).mean()), float((rest == 0).all(1).mean())
P1, P2 = (0, 1, 2, 3, 4, 5, 6), (8, 0, 1, 2, 3, 4, 5)
g = level(0, P1, P2, True); check('points that fit pass the test of form and the check, and the reader finds the carried wire at %.3f of the places' % g[1], g[0] and g[1] < .06)
g = level(1, P1, P2, False); check('with no test of form, on two panels of seven: the batch fails at its check, and the last lists give the carried wire at %.3f of the places, each with a check of its own' % g[1], not g[0] and g[1] == 1)
check('   control, the test of form first: no last list leaves', level(1, P1, P2, True) is None)
g = level(1, P1, P1, False); check('   control, one panel for all Shows, as among 2f + 1: the gap follows from the lists at %.3f of the places, and the wire is read at %.3f' % (g[2], g[1]), g[2] == 1 and g[1] < .06)
sys.exit(1 if fails else 0)
