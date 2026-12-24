"""The lines of core/vectors/run.txt, on the README's engine in the clear."""
import struct, numpy as np
from params import *
from refdealer import *
from hashes import kmacxof256, enc_args, Stream, Hash
from ring import slots_mod_P, crt, to_rns
from block import *
from ops import *
from protocol import *
from vec_common import *

class Clear:
    def __init__(s, sec): s.sec = sec; s.key = sec['tseed']; s.ok = ev6(np.broadcast_to(sec['ok'], (6, 60, 256))); s.seed = slots_mod_P(sec['e_seed']); s.cache = {}
    def st(s, lab, *parts):
        x = Stream(kmacxof256(s.key, enc_args(parts), lab.encode())); x.again = lambda: s.st(lab, *parts)
        return x
    def noise(s, st, b, n): x = st.read(16 * n); return np.array([int.from_bytes(x[16 * t:16 * t + 16], 'little', signed=True) >> (127 - b) for t in range(n)], dtype=object)
    def enc(s, st, ph, b):
        ph = to_rns(ph + s.noise(st, b, 15360), range(6)).reshape(6, 60, 256)
        c1 = ev6(np.array([uniform_np(st, p, 15360).reshape(60, 256) for p in QS[:6]]))
        return ((ev6(ph) - c1 * s.ok) % MODS, c1)
    def gamma_strands(s): return None
    def Eval(s, bid):
        if bid in s.cache: return s.cache[bid]
        pv = b''.join(residues(bid, i, g, r).astype('<u2').tobytes() for i in range(8) for g in range(8) for r in range(48))
        B = dict(name=sh(pv, 48), clear=block_clear(bid, s.seed)); A = B['clear']['attempts']
        m = [int(v) * 32876 * (6 if j < 5 else 1) % P4 for a in A for j in range(11) for v in a['x'][j]]
        ph = np.array([(2 * Q * x + P4) // (2 * P4) for x in m] + [0] * (30720 - len(m)), dtype=object); st = s.st('test/clear-x', B['name'])
        B['x'] = [s.enc(st, ph[:15360], 30), s.enc(st, ph[15360:], 30)]
        B['bounds'] = [[struct.unpack('<Q', struct.pack('<d', x))[0] for x in [2.4e-32, 1.3e-37, 6.6e-38] + [5.8e-38] * 11] for _ in range(7)]
        hd = np.zeros(256, dtype=object); hot = np.zeros(256, dtype=np.int64); st = s.st('test/clear-heads', B['name'])
        for k in range(8): hd[32 * k + 16] = int.from_bytes(st.read(8), 'little') % P4
        for k, a in enumerate(A): hd[32 * k] = (a['E'] + a['r'] - EXP_OFFSET - MASK_OFFSET) % P4; hot[32 * k + a['cell']] = 1
        B['hd'], B['hotp'] = hd, hot; s.cache[bid] = B
        return B
    def hash_of(s, B): return Hash('ciphertexts', b''.join(CtHash(c) for c in B['x']), b''.join(struct.pack('<Q', b) for a in B['bounds'] for b in a))
    def readout(s, shs, k): return crt(np.concatenate([x.reshape(6, -1) for x in shs], axis=1)[:, 2816 * k:2816 * (k + 1)], range(6))
    def dot(s, st, vals, den, b):
        n = s.noise(st, b, 16); ph = np.zeros((60, 256), dtype=object)
        for t in range(16): ph[:, 16 * t] = (2 * Q * (int(vals[16 * t]) % den) + den) // (2 * den) + n[t]
        return s.enc(st, ph.ravel(), 22)
    def ct_v(s, B, k, c, UG):
        e = e_of(c); u = u_of(B['clear']['attempts'][k]['x'], s.sec['s'])
        v = xpow(B['hd'], -32 * k) - 40 * negmul(u, star(c)).astype(object) - negmul(as_poly(s.sec['Gamma']), star(as_poly(e))).astype(object)
        v[0] += EXP_OFFSET
        return add(s.dot(s.st('test/clear-dot', B['name'], k, i8(c) + i8(e)), v, P4, 50), Const(MASK_OFFSET))
    def ct_b(s, B, k, vp):
        rf = refused(vp); v = negmul(B['hotp'], star(xpow(as_poly(rf), 32 * k)))
        return s.dot(s.st('test/clear-dot', B['name'], k, bytes(rf.tolist())), v, P, 34)
EXP_OFFSET, MASK_OFFSET = TUNED['E0'], TUNED['E0p']

def lines(g=None):
    g = {} if g is None else g
    sec = secrets(seed('run dealer', 64))
    tb = small_rows(sec) + sec['tseed'] + i8(sec['s']) + i8(sec['Gamma']) + i8(sec['ok']) + sec['e_seed'].astype('<i2').tobytes()
    group, keys = shares(sec, 2, 3, tb); g['group key'] = dg(group); g['table'] = dg(tb)
    for i in keys: g['stored share of party %d' % i] = dg(stored_share(keys[i]))
    L = Loaded(tb, Clear(sec)); S = [1, 3]; ps = {i: Party(keys[i], L, rand=lambda n, i=i: seed('run fresh', n, i)) for i in S}; co = Coordinator(group)
    each = lambda f: {i: f(p) for i, p in ps.items()}
    def msgs(pre, m):
        for n, i in enumerate(S): g['%s: signer at place %d, %d bytes' % (pre, n, len(m[i]))] = dg(m[i])
    task = co.task(2, S); g['task'] = task.hex()
    m = each(lambda p: p.P1(task)); msgs('round 1', m); l = co.relay(m)
    m = each(lambda p: p.P2(l)); msgs('round 2', m); l = co.relay(m)
    m = each(lambda p: p.P3(l)); msgs('round 3', m); rep = co.after_P3(m); g['reply of round 3'] = dg(rep); each(lambda p: p.End(rep))
    M, ctx = b'a message of the vectors', b'ctx'
    for J in ([0], [1, 13], list(range(2, 10))):     # the numbers in the names of the lines
        t = 'attempts %s' % J; req = co.start(J, ctx, M); g[t + ': request'] = req.hex()
        m = each(lambda p: p.R1(req, ctx, M)); msgs(t + ': online round 1', m); l = co.after_R1(m); g[t + ': openers'] = dg(l)
        m = each(lambda p: p.R2(l)); msgs(t + ': online round 2', m); vp = co.after_R2(m); g[t + ': returned values'] = co.v_list(vp).hex()
        m = each(lambda p: p.R3(co.v_list(vp))); msgs(t + ': online round 3', m)
        sg = [x for x in (co.Finish(j, m) for j in vp) if x]; g[t + ': signatures'] = str(len(sg))
        for n, x in enumerate(sg): g[t + ': signature %d' % n] = dg(x)
    return g
