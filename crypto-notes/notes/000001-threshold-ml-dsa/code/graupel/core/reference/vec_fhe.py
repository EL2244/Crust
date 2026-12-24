"""The lines of fhe/vectors/parts.txt and fhe/vectors/readouts.txt."""
import numpy as np
from params import *
import table, block
from ring import *
from table import *
from ops import *
from block import *
from appendix import Weights
from vec_common import *
U = np.uint64
class Rng:
    def __init__(s, seed): s.s = seed % 2**64
    def words(s, n):
        with np.errstate(over='ignore'):
            z = U(s.s) + np.arange(1, n + 1, dtype=U) * U(0x9E3779B97F4A7C15); s.s = (s.s + n * 0x9E3779B97F4A7C15) % 2**64
            z = (z ^ (z >> U(30))) * U(0xBF58476D1CE4E5B9); z = (z ^ (z >> U(27))) * U(0x94D049BB133111EB)
            return z ^ (z >> U(31))
    def below(s, m, n):
        w = s.words(n)
        if m < 2**32: return (((w >> U(32)) * U(m) + (((w & U(2**32 - 1)) * U(m)) >> U(32))) >> U(32)).astype(np.int64)
        return np.array([int(x) * m >> 64 for x in w], dtype=np.int64)
    def small(s, b, n): return s.below(2 * b + 1, n) - b
    def ternary(s, m, n): v = s.below(m, n); return np.where(v == 0, 1, np.where(v == 1, -1, 0))
    def error(s, n): c = np.bitwise_count(s.words(2 * n) >> U(23)).astype(np.int64); return c[0::2] - c[1::2]
vecQ = lambda x: np.array([x.below(p, 15360).reshape(60, 256) for p in QS[:6]])
ctb = lambda c: r4(co6(c[0])) + r4(co6(c[1]))

def parts():
    got = {}
    r = Rng(5); sec = dict(sk=r.ternary(32, 61440).reshape(240, 256), ok=r.ternary(4, 15360).reshape(60, 256))
    sec['s'] = np.concatenate([r.small(15, 1280), r.small(3, 1536)]).reshape(11, 256)
    sec['g'] = r.ternary(4, 4800).reshape(5, 960); sec['Gamma'] = list(r.small(2**30, 128))
    def err(name, n):
        h = n
        for c in name.encode(): h = (257 * h + c) % 2**64
        x = Rng(h); k = entries_of(name)
        return (x.small(492, k) if name == 'seed' else x.error(k)).reshape(-1, 256)
    def row(name, n, rng):
        halves = {i: rng.below(QS[i], entries_of(name)).reshape(-1, 256) for i in primes_of(name)}
        table.half = lambda seed, nm, rr, i: halves[i]
        return make_row(None, name, n, sec, err(name, n)), [halves[i] for i in primes_of(name)]
    got['shapes'] = dg(''.join('%s %d %s;' % (nm, n, [QS[i] for i in primes_of(nm)]) for nm, cnt, *_ in ROWS if nm != 'zero' for n in range(cnt)).encode())
    ctr = lambda s: (lambda x: (vecQ(x), vecQ(x)))(Rng(s))
    a, b = ctr(11), ctr(12); ae, be = tuple(map(ev6, a)), tuple(map(ev6, b))
    got['evaluation form'] = dg(r4(ae[0]))
    v = np.zeros(15360, dtype=np.int64); v[:1000] = Rng(13).small(2**61, 1000); got['integers'] = dg(r4([v % p for p in QS[:6]]))
    got['product'] = dg(r4(co6(ae[0] * be[0] % MODS)))
    got['combination'] = dg(r4((3 * a[0] + 2**27 * b[0]) % MODS))
    got['fractions'] = dg(f16(fractions(a[0][:, :5].reshape(6, 1280))))
    cst = Const(123456789012); got['scaled'] = str([int(x) for x in cst[0][:, 0, 0]])
    ae = add(ae, cst); got['constant'] = dg(ctb(ae))
    got['times polynomial'] = dg(ctb(pmul(np.arange(256) % 3 - 1, ae)))
    got['lock row 7'] = dg(r4(row('lock', 7, Rng(15))[0]))
    x = Rng(14); lock = []
    for n in range(20):
        c0, c1 = row('lock', n, x); lock.append(tuple(np.array([eval_R2(h[k], i) for k, i in enumerate(LOCKP)]) for h in (c0, c1)))
    pr = lock_products(ae, be, lock)
    got['lock products'] = dg(b''.join(ctb(c) for c in pr))
    okev = ev6(np.broadcast_to(sec['ok'], (6, 60, 256)))
    y = np.array([Share(1, [1], okev, c)[:, :, :16].reshape(6, 960) for c in pr])
    got['lock coefficients'] = dg(r4(y))
    Bm = Rng(16).small(384, 2 * 20 * 256).reshape(2, 5, 4, 256)
    got['lock mask'] = dg(f16(fractions(to_rns(LockShare(1, [1], okev, pr, [Bm[:, j] for j in range(5)], n=512), range(6)))))
    for nm in ('to-opening', 'invert-zeta5', 'conjugate-key', 'gamma'): got[nm] = dg(r4(row(nm, KIND[nm][1] - 1, Rng(17))[0]))
    t = Rng(18).small(1000, 4 * 5120).reshape(4, 20, 256)
    n0, n1 = mix(t[0], t[1]); n2, n3 = mix(t[2], t[3]); got['mixer'] = dg(i8([n0 + n2, n1 + n3, n0 - n2, n1 - n3]))
    pv = Rng(19).below(769, 3072 * 512).reshape(8, 8, 48, 512)
    block.residues = lambda bid, i, g, rr: pv[i, g, rr]
    B = block_clear(b'', slots_mod_P(np.array([err('seed', n) for n in range(3)])))
    got['residues'] = dg(r4(B['phi'] % P))
    for k, A in enumerate(B['attempts']): got['nonce %d' % k] = dg(i8(A['x']))
    got['masked exponentials'] = str([int(A['E'] + A['r'] - TUNED['E0']) for A in B['attempts']])
    got['cells'] = str([A['cell'] for A in B['attempts']])
    return got

def readouts():
    got = {}
    got['weights'] = dg(i8([Weights(k, j) for k in range(7) for j in range(11)]))
    r = Rng(21); big = [[np.array([coef_R1(r.below(p, 61440).reshape(240, 256), i) for i, p in enumerate(QS[:6])]) for h in range(2)] for c in range(2)]
    pts = [tuple(ev6(h[:, 60 * a:60 * a + 60]) for h in c) for c in big for a in range(4)]
    r = Rng(22); ct = lambda: (ev6(vecQ(r)), ev6(vecQ(r)))
    u = [ct() for _ in range(16)]; hot = [ct() for _ in range(16)]; heads = ct(); UG = [ct() for _ in range(16)]
    share = ev6(vecQ(Rng(23)))
    for first in (False, True):
        S = [co6((c[1] * share + (c[0] if first else 0)) % MODS) for c in pts]
        out = to_rns(np.concatenate([ReadOut(S, k) for k in range(7)]), range(6))
        got['read-out, first ' + str(first).lower()] = dg(r4(out))
    c = np.arange(256) % 3 - 1; e = np.arange(128) % 25 - 12; rf = (np.arange(32) % 3 == 0).astype(np.int64)
    B = dict(u=[u] * 7, hot=hot, heads=heads)
    for k in (0, 3, 6):                              # the numbers in the names of the lines
        got['statistic %d' % k] = dg(ctb(ct_v_bare(B, k, c, e, UG))); got['reject bit %d' % k] = dg(ctb(ct_b_of(B, k, rf)))
    got['words of gamma'] = dg(r4([[c[0], c[1]] for c in UG]))
    got['words of the nonce ciphertexts'] = dg(b''.join(ctb(c) for c in pts))
    B = dict(x=pts, u=[[ct() for _ in range(16)] for _ in range(7)], hot=hot, heads=heads)
    got['words of the other ciphertexts'] = dg(b''.join(r4(c) for c, form in block_list(B) if form == 'eval'))
    return got
