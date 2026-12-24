"""Section 12: parties and coordinator, on byte strings."""
import os
import numpy as np
from params import *
from hashes import G, PRF, Hash, num
import mldsa
from ring import crt
from table import pack_np, unpack_np, uniform_np, table_hash, load_small
from samplers import Noisy, rd, Picker, offset
from ops import *

NONE = bytes(64)
class Refuse(Exception): pass
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b))
def split(b, n): return [b[o:o + n] for o in range(0, len(b), n)]
def parse_group(g):
    if len(g) != 2082: raise Refuse('group key')
    return dict(handle=g[:64], T=g[64], N=g[65], pk=g[66:2018], th=g[2018:], kid=Hash('key', g))
_PICK = {}
def picker(pk):
    if pk[:32] not in _PICK: _PICK[pk[:32]] = Picker(pk[:32])
    return _PICK[pk[:32]]
def open_w(bid, j, S, body, ops):
    return (body - sum(uniform_np(G('hide-w', bid, j, i, ops[i]), W_MOD, 1536) for i in S)) % W_MOD

class Loaded:
    """What Load gives: the rows in R2, the strands of Gamma and an evaluator."""
    def __init__(self, table, evaluator):
        self.hash = table_hash(table); self.rows = load_small(table); self.ev = evaluator; self.UG = evaluator.gamma_strands()

class Party:
    def __init__(self, key, loaded, approve=lambda kid, S, ctx, M: True, rand=os.urandom):
        self.g = parse_group(key['group']); self.i = key['i']; self.ck = key['ck']; self.pair = key['pair']
        sh = key['share']; n = 53760
        self.ok = ev6(np.array([unpack_np(sh[n * p:n * (p + 1)], QS[p], 15360).reshape(60, 256) for p in range(6)]))
        self.L = loaded; self.approve = approve; self.rand = rand; self.b = None
        self.Ahat = mldsa.expand_a(self.g['pk'][:32]); self.trace = {}
    def fail(self, why): self.b = None; raise Refuse(why)
    def stage(self, *want):
        if self.b is None: raise Refuse('no batch')
        if self.b['stage'] not in want: raise Refuse('order of steps')
    def c0(self):
        if self.L.hash != self.g['th']: self.fail('C0')
    def Draw(self, purpose, j, view, src): return PRF(self.ck, 'draw', self.i, self.b['fresh'], purpose, j, view, src)
    def Pad(self, label, view, j, src, M, n):
        acc = np.zeros(n, dtype=np.int64)
        for o in self.b['S']:
            if o == self.i: continue
            u = uniform_np(PRF(self.pair[o - 1], label, min(o, self.i), max(o, self.i), view, j, src), M, n)
            acc = (acc + (u if self.i < o else -u)) % M
        return acc
    def view_key(self, o, view1, l): return PRF(self.pair[o - 1], 'view-key', min(o, self.i), max(o, self.i), view1, l).read(32)
    def vkey(self, view1):
        k = bytes(32)
        for o in self.b['S']:
            if o != self.i: k = xor(k, self.view_key(o, view1, self.i))
        return k
    def P1(self, task):
        self.c0()
        if len(task) < 66: self.fail('length')
        kid, blocks, S = task[:64], task[64], list(task[65:])
        if kid != self.g['kid'] or not 1 <= blocks <= MAX_BLOCKS or any(a >= b for a, b in zip(S, S[1:])) \
           or S[0] < 1 or S[-1] > self.g['N'] or len(S) < self.g['T'] or self.i not in S: self.fail('C1')
        b = self.b = dict(stage='P2', S=S, blocks=blocks, tid=Hash('task', task), fresh=self.rand(48), pos=S.index(self.i))
        b['op'] = self.Draw('coin', 0, b['tid'], NONE).read(48)
        b['cm'] = G('commit-coin', b['tid'], self.i, b['op']).read(64)
        return b['cm']
    def P2(self, cms):
        self.stage('P2'); b = self.b
        if len(cms) != 64 * len(b['S']): self.fail('length')
        if split(cms, 64)[b['pos']] != b['cm']: self.fail('C2')
        b['cms'] = cms; b['stage'] = 'P3'
        return b['op']
    def P3(self, ops):
        self.stage('P3'); b = self.b; S = b['S']; self.c0()
        if len(ops) != 48 * len(S): self.fail('length')
        ol = split(ops, 48)
        if ol[b['pos']] != b['op'] or any(G('commit-coin', b['tid'], i, o).read(64) != c for i, o, c in zip(S, ol, split(b['cms'], 64))): self.fail('C3')
        pieces = b''.join(G('coin-piece', b['tid'], i, o).read(64) for i, o in zip(S, ol))
        coin = G('coin', b['tid'], bytes(S), b['cms'], pieces).read(64)
        blk = [self.L.ev.Eval(G('block', coin, n).read(48)) for n in range(b['blocks'])]
        if not all(block_passes(x['bounds']) for x in blk): self.fail('C4')
        sid = Hash('session', b['tid'], bytes(S), b['cms'], coin)
        bid = b['bid'] = Hash('batch', sid, *[self.L.ev.hash_of(x) for x in blk])
        b['stage'] = 'End'; b['blk'] = blk; b['att'] = {}; cm = []; bodies = []
        for n, B in enumerate(blk):
            sh = [Share(self.i, S, self.ok, c) for c in B['x']]
            for k in range(7):
                j = 7 * n + k; X = self.L.ev.readout(sh, k)
                y = np.array(Noisy(self.Draw('y', j, bid, NONE), 'y', X[:1280])).reshape(5, 256)
                yp = np.array(Noisy(self.Draw('y-prime', j, bid, NONE), 'y-prime', X[1280:]))
                w = (mldsa.intt(mldsa.matvec_ntt(self.Ahat, mldsa.ntt(y))).ravel() + yp + self.Pad('pad-w', bid, j, NONE, q, 1536)) % q
                op = self.Draw('opener', j, bid, NONE).read(48); cm.append(G('commit-w', bid, j, self.i, op).read(64))
                bodies.append(pack_np((rd(w) + uniform_np(G('hide-w', bid, j, self.i, op), W_MOD, 1536)) % W_MOD, W_MOD))
                b['att'][j] = dict(y=y.ravel(), op=op, used=False); self.trace['y', j] = (y.ravel(), yp)
        b['own'] = b''.join(cm)
        return bid + b['own'] + b''.join(bodies)
    def End(self, reply):
        self.stage('End'); b = self.b; a = 7 * b['blocks']; n = len(b['S'])
        if len(reply) != (64 * n + 2688) * a: self.fail('length')
        cms = split(reply[:64 * n * a], 64 * a)
        if cms[b['pos']] != b['own']: self.fail('C6')
        b['cmw'] = {i: split(c, 64) for i, c in zip(b['S'], cms)}
        b['body'] = [unpack_np(x, W_MOD, 1536) for x in split(reply[64 * n * a:], 2688)]
        b['view0'] = Hash('view-bodies', b['bid'], bytes(b['S']), reply); b['stage'] = 'R1'
    def R1(self, req, ctx, M):
        self.stage('R1'); b = self.b; J = req[64:]
        if len(ctx) > 255 or not self.approve(self.g['kid'], b['S'], ctx, M): raise Refuse('C7')
        Jl = list(J)
        if req[:64] != b['bid'] or not Jl or any(x >= y for x, y in zip(Jl, Jl[1:])) or any(j not in b['att'] or b['att'][j]['used'] for j in Jl): raise Refuse('C8')
        for j in Jl: b['att'][j]['used'] = True
        mu = mldsa.mu_of(self.g['pk'], mldsa.format_message(M, ctx))
        v1 = Hash('opening-view', b['view0'], J, mu); i = self.i
        others = [o for o in b['S'] if o != i]; kap = self.vkey(v1)
        b['ses'] = dict(J=Jl, mu=mu, view1=v1); b['stage'] = 'R2'
        return b''.join(xor(b['att'][j]['op'], G('view-mask', v1, i, kap, j).read(48)) for j in Jl) + b''.join(self.view_key(o, v1, o) for o in others)
    def R2(self, lst):
        self.stage('R2'); b = self.b; s = b['ses']; J = s['J']; S = b['S']; self.c0()
        if len(lst) != 48 * len(J) * len(S): self.fail('length')
        ops = {i: split(x, 48) for i, x in zip(S, split(lst, 48 * len(J)))}
        if ops[self.i] != [b['att'][j]['op'] for j in J] or \
           any(G('commit-w', b['bid'], j, i, ops[i][n]).read(64) != b['cmw'][i][j] for i in S for n, j in enumerate(J)): self.fail('C9')
        v2 = s['view2'] = Hash('view-openers', s['view1'], bytes(J), bytes(S), lst); s['live'] = []; out = b''
        for n, j in enumerate(J):
            r = picker(self.g['pk']).pick(s['mu'], open_w(b['bid'], j, S, b['body'][j], {i: ops[i][n] for i in S}))
            if r is None: del b['att'][j]; continue
            A = b['att'][j]; A['ct'], A['c'] = r[2], r[3]
            cv = A['cv'] = self.L.ev.ct_v(b['blk'][j // 7], j % 7, r[3], self.L.UG); h = A['hv'] = CtHash(cv)
            val = crt(Share(self.i, S, self.ok, cv)[:, 0, :1], range(6))
            out += pack_np((np.array(Noisy(self.Draw('v', j, v2, h), 'v', val)) + self.Pad('pad-v', v2, j, h, V_MOD, 1)) % V_MOD, V_MOD)
            s['live'].append(j)
        b['stage'] = 'R3'
        return out
    def R3(self, lst):
        self.stage('R3'); b = self.b; s = b['ses']; S = b['S']; self.c0()
        if len(lst) != 5 * len(s['live']): self.fail('length')
        vs = [int.from_bytes(x, 'little') for x in split(lst, 5)]
        if any(v >= P4 for v in vs): self.fail('C10')
        v3 = Hash('view-values', s['view2'], bytes(s['live']), lst); out = b''; nb, nc = lock_shape(len(S))
        for j, vp in zip(s['live'], vs):
            A = b['att'][j]
            cts = lock_products(ct_delta(A['cv'], vp), self.L.ev.ct_b(b['blk'][j // 7], j % 7, vp), self.L.rows['lock'])
            h = LockHash(A['hv'], cts)
            uk = self.Draw('unlock', j, v3, h).read(32); self.trace['uk', j] = uk
            B = lock_matrices(b['bid'], j, A['ct'], vp, len(S))
            ls = LockShare(self.i, S, self.ok, cts, B)
            m1 = (np.array(Noisy(self.Draw('lock', j, v3, h), 'lock', ls)) + Encode(b['pos'], len(S), uk) + self.Pad('pad-lock', v3, j, h, LOCK_MOD, nc * len(S))) % LOCK_MOD
            cz = ct_z(A['c'], self.L.rows['signing-key'][0]); hz = CtHash(cz)
            zs = crt(Share(self.i, S, self.ok, cz)[:, :5].reshape(6, 1280), range(6))
            m2 = (256 * A['y'] + np.array(Noisy(self.Draw('z', j, v3, hz), 'z', zs)) + self.Pad('pad-z', v3, j, hz, Z_MOD, 1280)
                  + uniform_np(G('mask-z', b['bid'], j, self.i, uk), Z_MOD, 1280)) % Z_MOD
            out += pack_np(m1, LOCK_MOD) + pack_np(m2, Z_MOD); del b['att'][j]
        b['stage'] = 'R1'; del b['ses']
        return out

class Coordinator:
    def __init__(self, group): self.g = parse_group(group); self.rho, self.t1 = mldsa.pk_decode(self.g['pk']); self.Ahat = mldsa.expand_a(self.rho)
    def task(self, blocks, S): self.S = list(S); self.a = 7 * blocks; return self.g['kid'] + bytes([blocks]) + bytes(S)
    def relay(self, msgs): return b''.join(msgs[i] for i in self.S)
    def after_P3(self, msgs):
        a = self.a; self.bid = msgs[self.S[0]][:64]
        if any(msgs[i][:64] != self.bid for i in self.S): raise Refuse('bid differs')
        msgs = {i: m[64:] for i, m in msgs.items()}
        self.body = [sum(unpack_np(msgs[i][64 * a + 2688 * j:64 * a + 2688 * (j + 1)], W_MOD, 1536) for i in self.S) % W_MOD for j in range(a)]
        self.reply = b''.join(msgs[i][:64 * a] for i in self.S) + b''.join(pack_np(x, W_MOD) for x in self.body)
        return self.reply
    def start(self, J, ctx, M):
        self.J = list(J); self.Mp = mldsa.format_message(M, ctx); self.mu = mldsa.mu_of(self.g['pk'], self.Mp)
        return self.bid + bytes(J)
    def after_R1(self, msgs):
        S, J = self.S, self.J
        v1 = Hash('opening-view', Hash('view-bodies', self.bid, bytes(S), self.reply), bytes(J), self.mu)
        kap = {i: bytes(32) for i in S}
        for i in S:
            for o, e in zip([o for o in S if o != i], split(msgs[i][48 * len(J):], 32)): kap[o] = xor(kap[o], e)
        ops = {i: [xor(x, G('view-mask', v1, i, kap[i], j).read(48)) for x, j in zip(split(msgs[i][:48 * len(J)], 48), J)] for i in S}
        self.pick = {}
        for n, j in enumerate(J):
            r = picker(self.g['pk']).pick(self.mu, open_w(self.bid, j, S, self.body[j], {i: ops[i][n] for i in S}))
            if r is not None: self.pick[j] = r
        return b''.join(b''.join(ops[i]) for i in S)
    def after_R2(self, msgs):
        self.vp = {}
        for n, j in enumerate(self.pick):
            t = sum(int(unpack_np(msgs[i][6 * n:6 * n + 6], V_MOD, 1)[0]) for i in self.S) % V_MOD
            self.vp[j] = (t + 128) // 256 % P4
        return self.vp
    @staticmethod
    def v_list(vp): return b''.join(v.to_bytes(5, 'little') for v in vp.values())
    def Finish(self, j, msgs):
        n = len(self.S); nb, nc = lock_shape(n); l1 = (11 * nc * n + 7) // 8; o = list(self.pick).index(j) * (l1 + 4960)
        uk = self.uk = Decode(sum(unpack_np(msgs[i][o:o + l1], LOCK_MOD, nc * n) for i in self.S) % LOCK_MOD, n)
        d = (sum(unpack_np(msgs[i][o + l1:o + l1 + 4960], Z_MOD, 1280) for i in self.S)
             - sum(uniform_np(G('mask-z', self.bid, j, i, u), Z_MOD, 1280) for i, u in zip(self.S, uk))) % Z_MOD
        k, w1, ct, c = self.pick[j]
        z = mldsa.mod_pm(((d + 128) // 256).reshape(5, 256) + offset(k), q)
        wa = mldsa.intt((mldsa.matvec_ntt(self.Ahat, mldsa.ntt(z)) - mldsa.ntt(c)[None] * mldsa.ntt(self.t1 * 2**13) % q) % q)
        h = (mldsa.high_bits(wa) != w1).astype(np.int64); self.last = dict(hints=int(h.sum()), zmax=int(np.abs(z).max()), z=z)
        if h.sum() > 55 or z.min() <= -2**19 or z.max() > 2**19: return None
        sig = mldsa.sig_encode(ct, z, h)
        return sig if mldsa.verify_internal(self.g['pk'], self.Mp, sig) else None

def committee_hash(T, order, keys):
    """graupel-keygen.md, section 2."""
    return Hash('committee', T, len(keys), num(order, 8), *keys)
def report_hash(report): return Hash('report', report)
def key_file_form(report): return b'\xff' + report_hash(report)
def stored_share(k, order=0, committee=None, origin=bytes(64), mark=1):
    """Section 12.1. A dealer with no committee: the hash of T, size 0, order 0 and no keys."""
    if committee is None: committee = committee_hash(k['group'][64], 0, [])
    return k['group'] + bytes([k['i']]) + k['share'] + b''.join(k['pair']) + k['ck'] + num(order, 8) + committee + origin + bytes([mark])
