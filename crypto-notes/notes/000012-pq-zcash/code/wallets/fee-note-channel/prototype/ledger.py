# ledger.py: the recursive design's ledger on bytes: tagged hashes, body codec, blocks. Proofs and signatures are ideal: the ledger checks witnesses.
from blake3 import blake3
import struct
T = dict(ow=1, nk=2, pk=3, k=4, cm=5, mk=6, nf=7, pad=9, sp=10, out=11, f=12, rk=13, B=14, L=15, A=16, m=21, mm=22, u=23, rng=30, key=31, r=34, ta=37, tm=38, wc=59, wt=60, wb=61, hdr=62, wtx=63, au=192, hv=210)
Z = bytes(32); MAX = 21 * 10**14
class P: C = 4; E = 4096; L = 512; net = 1; chain = None; dI = 25; dH = 32; branch = 1
_tb = {}
chain_id = lambda: blake3(struct.pack('<4Q', 0x00687361682d7170, 2, 0, P.net) + Z + struct.pack('<8Q', 0, P.E.bit_length() - 1, P.dI, P.dH, MAX, 0, 0, 0)).digest()      # the chain identifier: a tag block, then pid (0 in tests), lgE, dI, dH, MAX, filled to two words
def H(t, *w):
    if t not in _tb: P.chain = P.chain or chain_id(); _tb[t] = blake3(struct.pack('<4Q', 0x00687361682d7170, 0, T[t], P.net) + P.chain)
    h = _tb[t].copy(); h.update(b''.join(w)); return h.digest()
N = lambda a, b=0, c=0, d=0: a.to_bytes(32, 'little') if a >> 64 > 0 else struct.pack('<4Q', a % 2**64, b, c, d)
ep = lambda t: t // P.E
ix = lambda h: max(h - P.L, 0) // P.E      # index of the anchor at height h
exp = lambda x: (x + 2) * P.E - 1
ow = lambda au, bl: H('ow', au, bl)
nh = lambda nk: H('nk', nk)
cm = lambda k, psi, v: H('cm', k, psi, N(v))
Nf = lambda mk, x: H('nf', mk, Z, N(x))
def tree(t, xs):      # levels, leaves first; padded with zero words
    lv = [list(xs) or [Z]]
    while len(lv[-1]) > 1:
        a = lv[-1] + [Z] * (len(lv[-1]) & 1); lv.append([H(t, a[i], a[i + 1]) for i in range(0, len(a), 2)])
    return lv
def mproof(lv, ix):      # the nodes that the leaves ix need, bottom up
    o = []
    for l in lv[:-1]: o += [l[i ^ 1] if i ^ 1 < len(l) else Z for i in sorted(ix) if i ^ 1 not in ix]; ix = {i >> 1 for i in ix}
    return b''.join(o)
def mroot(t, n, x, take):      # n leaves, x = {place: leaf}, take() gives the next node
    if min(x) < 0 or max(x) >= n: raise ValueError
    for _ in range(max(n - 1, 0).bit_length()): x.update({i ^ 1: take() for i in sorted(x) if i ^ 1 not in x}); x = {i >> 1: H(t, x[i], x[i + 1]) for i in x if not i & 1}
    return x[0]
# note = (v, nk, bl, rcm, psi) under au
ncm = lambda au, n: cm(H('k', n[3], H('pk', ow(au, n[2]), nh(n[1]))), n[4], n[0])
nmk = lambda au, n: H('mk', n[1], ow(au, n[2]), n[3], n[4])
# plan: au, acts (wire order), tr, gr, kF, w, cap, vbal, coin, x1, co (balance mask), ze (a coin a cell), fb (blinds of empty places), memo.  act = (kind, bl, th, ...): sp note | out v k s
rho = lambda p: H('r', p['tr'], p['gr'])
def desc(p, a): return H('sp', a[2], ncm(p['au'], a[3])) if a[0] == 'sp' else H('out', a[2], cm(a[4], H('pad', rho(p), a[5]), a[3]))
labels = None      # descriptors of a plan and whether it balances; set by payment.py
chunks = lambda m: tree('tm', [H('mm', m[i:i + 256]) for i in range(0, len(m), 256)])      # trees under m and wtxid
msg = lambda b, dm=None: H('m', N(b['n'], b['vbal'] % 2**64, b.get('br', P.branch), b.get('till', 0)), N(-(-b['n'] // P.C), (b.get('ml') or len(b['memo'])) // 32), N(b['coin']), b.get('pub', Z), dm or chunks(b['memo'])[-1][0], b.get('dA') or tree('ta', b['A'])[-1][0])
def pair(p, a, x):
    if a[0] == 'sp': k = nmk(p['au'], a[3]); return Nf(k, x), Nf(k, x + 1)
    d = H('pad', rho(p), a[5]); return cm(a[4], d, a[3]), d
def publish(p, x, fee):
    A = labels(p)[0]
    return dict(n=len(p['acts']), vbal=p['vbal'], coin=p['coin'], A=A, memo=p['memo'], x=x, pairs=[pair(p, a, x) for a in p['acts']], fee=fee, cmF=cm(p['kF'], A[-1], p['w'] - fee))
def enc(b):
    return struct.pack('<HBQI', b['n'], bool(b.get('till')) + 2 * (b['coin'] != 0) + 4 * (b.get('pub', Z) != Z), b['vbal'] % 2**64, b.get('br', P.branch)) + struct.pack('<I', b.get('till', 0)) * bool(b.get('till')) + N(b['coin']) * (b['coin'] != 0) + b.get('pub', Z) * (b.get('pub', Z) != Z) + b''.join(b['A']) + struct.pack('<H', len(b['memo']) // 32) + b['memo'] + \
        b['x'].to_bytes(3, 'little') + b''.join(g + h for g, h in b['pairs']) + struct.pack('<Q', b['fee']) + b['cmF']
def dec(s, o=0):      # (body, end) or None
    try:
        n, fl, vb, br = struct.unpack_from('<HBqI', s, o); o += 15; e = []
        for i, w in enumerate((4, 32, 32)): w *= fl >> i & 1; e.append(s[o:o + w]); o += w
        if fl > 7 or not 1 <= n <= 4095 or any(x and not any(x) for x in e): return None
        till, coin = (int.from_bytes(x, 'little') for x in e[:2])
        c = -(-n // P.C); A = [s[o + 32 * i:o + 32 * i + 32] for i in range(c)]; o += 32 * c; m = 32 * struct.unpack_from('<H', s, o)[0]; memo = s[o + 2:o + 2 + m]; o += 2 + m
        x = int.from_bytes(s[o:o + 3], 'little'); o += 3; pr = [(s[o + 64 * i:o + 64 * i + 32], s[o + 64 * i + 32:o + 64 * i + 64]) for i in range(n)]; o += 64 * n
        fee = struct.unpack_from('<Q', s, o)[0]
        return (dict(n=n, vbal=vb, br=br, till=till, coin=coin, pub=e[2] or Z, A=A, memo=memo, x=x, pairs=pr, fee=fee, cmF=s[o + 8:o + 40]), o + 40) if len(s) >= o + 40 else None
    except struct.error: return None
cells = lambda b: tree('wt', [H('wc', *sum(b['pairs'][i:i + P.C], ())) for i in range(0, len(b['pairs']), P.C)])
wtxid = lambda b, dm=None, dp=None: H('wtx', N(b['x'], b['fee']), b['cmF'], Z, msg(b, dm), dp or cells(b)[-1][0])
hdr = lambda par, root, cnt, nonce: H('hdr', par, root, N(cnt, nonce))
class Blk:      # a block with the state of its branch
    def __init__(s, par=None, nonce=0):
        s.par, s.ht, s.raw, s.txs, s.wit = par, par.ht + 1 if par else 0, [], [], []; s.nonce = nonce
        s.leaf, s.S, s.coins = (dict(par.leaf), set(par.S), set(par.coins)) if par else ({}, set(), set()); s.line = (par.line if par else []) + [s]; s.seal()
    def seal(s): s.lv = tree('wb', map(wtxid, s.txs)); s.head = (s.par.hash if s.par else Z, s.lv[-1][0], len(s.raw), s.nonce << 32 | sum(t['n'] for t in s.txs)); s.hash = hdr(*s.head)
    def unspent(s, k, b, x): return not any((w, Nf(k, w)) in s.S for w in range(b, x))
    def holds(s, p, fee):      # the relation at anchor s
        x = ix(s.ht)
        if not (labels(p)[1] and 0 <= fee <= p['cap'] <= p['w'] <= MAX and x <= p['x1'] and (p['vbal'] >= 0 or p['coin'])): return False
        for a in p['acts']:
            if a[0] == 'sp':
                c = ncm(p['au'], a[3])
                if a[1] != a[3][2] or c not in s.leaf or not s.unspent(nmk(p['au'], a[3]), ep(s.leaf[c]), x): return False
            elif not 0 <= a[3] <= MAX: return False
        return True
    def add(s, v, sigs):      # v = (plan, anchor block, fee, epoch, body)
        p, an, fee, x, b = v; ws = [g for q in b['pairs'] for g in q] + [b['cmF']]
        if not (an.ht < s.ht <= exp(x) and s.line[an.ht] is an and x == ix(an.ht) and (p['au'], msg(b)) in sigs and b['coin'] not in s.coins and len(set(ws)) == len(ws)): return False
        if any((x, g) in s.S or (x + 1, h) in s.S for g, h in b['pairs']) or b != publish(p, x, fee) or not an.holds(p, fee): return False
        s.force(b, v); return True
    def force(s, b, v=None):
        for q in b['pairs']: s.S.add((ep(s.ht), q[ep(s.ht) - b['x']])); s.leaf.setdefault(q[0], s.ht)
        s.leaf.setdefault(b['cmF'], s.ht)
        if b['coin']: s.coins.add(b['coin'])
        s.raw.append(enc(b)); s.txs.append(b); s.wit.append(v); s.seal()
