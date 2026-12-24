"""dsa.py CASES DRIVER: the printed procedures of ML-DSA and Keccak (drivers: build.sh) on a file of test cases in the format of code/common/mldsa/vectors.
The programs hold no whole KeyGen, Sign or Verify. This script joins their procedures into the three algorithms and supplies the rest. Each signature with a known
message also goes through the entry j_asm. A valid one must come back byte for byte, and any other reply must be empty or pass a verifier in Python."""
import collections, hashlib, os, random, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import impl
Q, R, d = 8380417, random.Random(1), impl.Driver([sys.argv[2]])
u32 = lambda n: np.zeros(n, '<u4'); raw = lambda a: a if isinstance(a, bytes) else a.tobytes()
def ask(name, *a):
    """Numbers, then arrays. Returns the value and the arrays that the procedure writes, or None on a fault."""
    o = d.ask(' '.join(['proc', name, *(f'{x:x}' if isinstance(x, int) else impl.hx(raw(x)) for x in a)]))[-1]
    return (int(o[1], 16), *map(impl.un, o[2:])) if o[0] == 'out' else None
vec = lambda name, *a: np.frombuffer(ask(name, *a)[1], '<u4')
SETS = {'44': (4, 4, 2, 78, 18, 88, 80, 32), '65': (6, 5, 4, 196, 20, 32, 55, 48), '87': (8, 7, 2, 120, 20, 32, 75, 64)}
SET = next(s for s, p in SETS.items() if ask('expandA', u32(256 * p[0] * p[1]), bytes(32)))
K, L, ETA, BETA, ZB, G, OMEGA, CT = SETS[SET]; G1, G2, EB = 1 << ZB - 1, (Q - 1) // G, ETA.bit_length() + 1; CELLS = G // 2; WB = (CELLS - 1).bit_length()
sys.path.insert(0, f'{sys.path[0]}/../{"chained" if SET == "44" else "quorum"}-{SET}/moulin/ref'); import mldsa as ref
H = lambda a, b, n: ask('shake256_2', a, b, bytes(n))[1]
pack = lambda c, a: ask('pack', c, bytes(len(a) * c // 8), a)[1]
unpack = lambda c, b: vec('unpack', c, u32(len(b) * 8 // c), b)
below = lambda x, a: vec('vfrom', x, a)                                    # x - a mod q
ntts = lambda a: vec('ntts', a); cmul = lambda c, s: vec('cmul', u32(len(s)), s, c)
ball = lambda ct: vec('ballt', u32(256), ct.ljust(48, b'\0'))              # SampleInBall, then NTT
expand = lambda rho: vec('expandA', u32(256 * K * L), rho)
three = lambda a: np.frombuffer(raw(a), 'u1').reshape(-1, 4)[:, :3].tobytes()
size = lambda a: np.minimum(a, Q - a).max()
def decompose(r):
    r = r.astype(np.int64); r0 = r % (2 * G2); r0 -= 2 * G2 * (r0 > G2); top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * G2)).astype('<u4'), r0 - top
def bounded(seed, i):
    s = np.frombuffer(hashlib.shake_256(seed + i.to_bytes(2, 'little')).digest(1024), 'u1'); z = np.stack([s & 15, s >> 4], 1).ravel().astype(np.int64)
    return ((2 - z[z < 15] % 5 if ETA == 2 else 4 - z[z < 9])[:256] % Q).astype('<u4')
def public(rho, s): A = expand(rho); t = vec('abar', u32(256 * K), A, s); return A, t, ask('j_pkof', bytes(32 + 320 * K), rho, three(t))[1]
def keygen(seed):
    x = H(seed, bytes([K, L]), 128); s = np.concatenate([bounded(x[32:96], i) for i in range(L + K)]); _, t, pk = public(x[:32], s)
    t0 = vec('vsub', t, unpack(10, pk[32:]) << 13)
    return pk, x[:32] + x[96:] + ask('shake256_1', pk, bytes(64))[1] + pack(EB, below(ETA, s)) + pack(13, below(4096, t0))
def unshift(z):
    """Because the programs add a public shift k to z before they assemble, the test removes a random one."""
    k = R.randrange(8192); z = z.astype(np.int64); z[k & 255] -= -1 if k & 256 else 1; z[256 + (k >> 9)] -= 1
    return k, (z % Q).astype('<u4')
def assemble(A, pk, ct, z, w1):
    k, z = unshift(z); ok, sig, _ = ask('assemble', k, bytes(CT + 32 * ZB * L + OMEGA + K), z, A, pk, ct.ljust(48, b'\0'), ball(ct), w1)
    return sig if ok else None
def entry(A, pk, m, z, w1):
    """j_asm reads w in steps of 1/1024 of a cell, before the shift. The test puts each at an edge of its cell or inside it."""
    k, z = unshift(z); e = np.frombuffer(ask('offsets', np.zeros(1536 * K, '<u2'), A)[1], '<u2').astype(np.int64)
    at = (768 * np.arange(K)[:, None] + np.arange(256) + 512).ravel(); inside = np.array([R.choice([0, 1023, R.randrange(1024)]) for _ in at])
    w = (1024 * w1.astype(np.int64) + inside - 512 - e[at - (k & 511)] - e[at + 768 * K - (k >> 9)]) % (1024 * CELLS)
    return dict(d.call('j_asm', (b'', b''), (pk + k.to_bytes(2, 'little') + w.astype('<u2').tobytes() + three(z), m, b''), b''))['reply'][0]
def sign(sk, mu, rnd):
    n = 128 + 32 * EB * (L + K); s = below(ETA, unpack(EB, sk[128:n])); t0 = ntts(below(4096, unpack(13, sk[n:])))
    A, _, pk = public(sk[:32], s); s = ntts(s); seed = H(sk[32:64] + rnd, mu, 64)
    for at in range(0, 814 * L, L):
        y = below(G1, unpack(ZB, b''.join(H(seed, (at + i).to_bytes(2, 'little'), 32 * ZB) for i in range(L))))
        w = vec('amul', u32(256 * K), A, y); w1 = decompose(w)[0]; ct = H(mu, pack(WB, w1), CT); c = ball(ct); cs = cmul(c, s)
        if abs(decompose(vec('vsub', w, cs[256 * L:]))[1]).max() >= G2 - BETA or size(cmul(c, t0)) >= G2: continue
        z = vec('vadd', y, cs[:256 * L]); sig = assemble(A, pk, ct, z, w1)
        if sig: return sig, (A, pk, z, w1)
def hint(sig):
    """The hint is read with no test. A signature passes only if its parts, put together again, give its bytes."""
    y = sig[-OMEGA - K:]; h = np.zeros(256 * K, bool); ends = [0, *y[OMEGA:]]
    for i in range(K): h[[256 * i + j for j in y[ends[i]:min(ends[i + 1], OMEGA)]]] = True
    return h
def plain(pk, mu, sig):
    """Verify on the second implementation in Python, with no printed procedure."""
    if len(sig) != CT + 32 * ZB * L + OMEGA + K: return False
    z, h = G1 - ref.unpack(ZB, sig[CT:-OMEGA - K]), hint(sig)
    w1 = ref.use_hint(h, (ref.mul_a(pk[:32], z) - ref.mul_c(ref.sample_in_ball(sig), ref.unpack(10, pk[32:]) << 13)) % Q)
    return abs(z).max() < G1 - BETA and h.sum() <= OMEGA and ref.sig_encode(ref.H(mu + ref.pack(WB, w1), CT), z, h) == sig
def verify(pk, mu, sig):
    """Also gives three forms of w1 with one cell that no hint reaches: the wrong neighbour on each side, and two cells away."""
    A, z, h = expand(pk[:32]), below(G1, unpack(ZB, sig[CT:-OMEGA - K])), hint(sig)
    r1, r0 = decompose(vec('back', u32(256 * K), A, z, ball(sig[:CT]), unpack(10, pk[32:]) << 13))
    w1 = ((r1.astype(np.int64) + h * np.where(r0 > 0, 1, -1)) % CELLS).astype('<u4')
    far = []
    for places, step in ((r0 > 0, -1), (r0 <= 0, 1), (r0 > -Q, 2)):
        if places.any(): i = R.choice(np.flatnonzero(places)); far.append(w1.copy()); far[-1][i] = (int(r1[i]) + step) % CELLS
    return assemble(A, pk, H(mu, pack(WB, w1), CT), z, w1) == sig, (A, z, w1, far)
def sponge(rate, dom, m, n):
    p, st = ask('sponge_absorb', 0, rate, bytes(200), m); return ask('sponge_squeeze', p, rate, dom, st, bytes(n))[2]
def padded(s):
    enc = lambda n: bytes([max(1, (n.bit_length() + 7) // 8)]) + n.to_bytes(max(1, (n.bit_length() + 7) // 8), 'big')
    x = enc(136) + enc(0) + enc(8 * len(s)) + s; return x + bytes(-len(x) % 136)

names, count, bad = {}, collections.Counter(), []
b = lambda f: names[f[1:]] if f[0] == '@' else impl.un(f)
meets = lambda got, want: want == '*' or (hashlib.sha3_256(got).hexdigest() == want[1:] if want[0] == '#' else got == b(want))
def note(what, name, ok): count[what] += 1; bad.extend([] if ok else [f'{what} {name}'])
def message(kind, f):
    """M' of Algorithms 2 to 5, from the fields after the key; None where the case gives mu."""
    if kind.endswith('mu'): return None
    if kind.endswith('int'): return b(f[0])
    ctx = b(f[0]); oid = bytes([6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2]) + b(f[1]) if kind[0] == 'h' else b''
    return bytes([kind[0] == 'h', len(ctx) % 256]) + ctx + oid + b(f[2 if oid else 1])
KINDS = {'sha3': ('28', '32', '48', '64'), 'shake': ('128', '256'), 'cshake': ('256',), **dict.fromkeys(
    ('keygen', 'sign', 'hashsign', 'signint', 'signmu', 'verify', 'hashverify', 'verifyint', 'verifymu'), SETS)}
cases = 0
for line in open(sys.argv[1]):
    if line[0] == '#': continue
    kind, sz, name, *f = line.split()
    if kind == 'key': names[sz] = bytes.fromhex(name); continue
    cases += 1
    if sz not in KINDS.get(kind, ()): note('not read', name, False)
    elif kind == 'sha3': note(kind, name, meets(sponge(200 - 2 * int(sz), 6, b(f[0]), int(sz)), f[1]))
    elif kind == 'shake': m = b(f[0]); i = R.randrange(len(m) + 1); note(kind, name, meets(ask(f'shake{sz}_2', m[:i], m[i:], bytes(int(f[1])))[1], f[2]))
    elif kind == 'cshake':
        s, m, n = b(f[0]), b(f[1]), int(f[2]); note(kind, name, meets(sponge(136, 4, padded(s) + m, n) if s else H(m, b'', n), f[3]))
        note('cshake with the string of the program', name, ask('cshake256_2', s, m, bytes(n))[1] == sponge(136, 4, padded(b'pair ML-DSA-%s v1' % SET.encode()) + s + m, n))
    elif sz != SET: count['of other sets'] += 1
    elif kind == 'keygen': pk, sk = keygen(b(f[0])); note(kind, name, meets(pk, f[1]) and meets(sk, f[2]))
    elif 'sign' in kind:
        if f[-1] == '!': count['left out for their lengths'] += 1; continue
        sk = keygen(b(f[0][2:]))[1] if f[0][:2] == 's:' else b(f[0]); m = message(kind, f[1:])
        sig, (A, pk, z, w1) = sign(sk, b(f[1]) if m is None else H(sk[64:128], m, 64), b(f[-2]) or bytes(32)) or (b'', [None] * 4)
        note(kind, name, meets(sig, f[-1]))
        if m and sig: note('j_asm on ' + kind, name, meets(entry(A, pk, m, z, w1), f[-1]))
    else:
        pk, sig, m, want = b(f[0]), b(f[-2]), message(kind, f[1:]), f[-1] == '1'
        if len(pk) != 32 + 320 * K or len(sig) != CT + 32 * ZB * L + OMEGA + K or kind[-6:] == 'verify' and len(b(f[1])) > 255:
            count['left out for their lengths'] += 1; bad.extend([f'lengths {name}'] * want); continue
        mu = b(f[1]) if m is None else H(ask('shake256_1', pk, bytes(64))[1], m, 64); ok, (A, z, w1, far) = verify(pk, mu, sig)
        note(kind, name, ok == want); mu = mu if m is None else ref.H(ref.H(pk, 64) + m, 64); note('verifier in Python', name, plain(pk, mu, sig) == want)
        sound = lambda out: out == b'' or plain(pk, mu, out)
        if m: out = entry(A, pk, m, z, w1); note('j_asm on ' + kind, name, out == sig if want else sound(out)); count['other valid signatures from j_asm'] += out not in (b'', sig)
        for w in far if want else []:
            note('cells out of reach', name, assemble(A, pk, sig[:CT], z, w) is None)
            if m: note('j_asm on cells out of reach', name, sound(entry(A, pk, m, z, w)))
    if bad and os.environ.get('FIRST'): break
if not bad: bad += [f'no case of {k}' for k in [*KINDS, 'j_asm on sign', 'j_asm on verify', 'j_asm on cells out of reach'] if not count[k]]
print(f'{d.name}, ML-DSA-{SET}, {cases} cases:', ', '.join(f'{n} {k}' for k, n in sorted(count.items()) if n) + f'; {len(bad)} fail', *bad[:8])
sys.exit(bool(bad))
