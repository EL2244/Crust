"""The lines of core/vectors/parts.txt and core/vectors/table.txt, each on one reading."""
import math, numpy as np
from params import *
import mldsa, samplers, ring, protocol, refdealer
from hashes import *
from table import *
from ops import *
from block import *
from samplers import *
from vec_common import *

def lines():
    g = {}
    a, b, c = (seed('digest ' + x, 64) for x in 'abc'); op = seed('opener', 48); none = bytes(64)
    g['parts of "", "ab", the number 513 and 40 bytes of 7'] = enc_args([b'', b'ab', 513, bytes([7]) * 40]).hex()
    for M in (3, 2048, 16384, q, P4, V_MOD): g['5 values of "written" below %d, packed' % M] = pack_np(values('written', M, 5), M).hex()
    g['2 values of "residues" below each prime of Q, packed'] = b''.join(pack_np(values('residues', p, 2), p) for k, p in enumerate(QS[:6])).hex()
    g['Lagrange weight of 40 at 0 among 2, 40, 128'] = nums(lagrange(40, [2, 40, 128]) % p for p in QS[:6])
    g['the message "m" under the context "ctx"'] = mldsa.format_message(b'm', b'ctx').hex()
    g['key id of "key"'] = Hash('key', 'key').hex()
    for nm, n in (('100', 100), ('2^20 + 100', 2**20 + 100)): g['table of %s bytes' % nm] = table_hash(bytes((7 * np.arange(n) % 251).astype(np.uint8))).hex()
    g['task of "task"'] = Hash('task', 'task').hex()
    g['session of a, [1, 3], "list", b'] = Hash('session', a, bytes([1, 3]), 'list', b).hex()
    g['batch of a, [b, c]'] = Hash('batch', a, b, c).hex()
    g['view bodies of a, [1, 3], "reply"'] = Hash('view-bodies', a, bytes([1, 3]), 'reply').hex()
    g['opening view of a, [1, 4], b'] = Hash('opening-view', a, bytes([1, 4]), b).hex()
    g['view openers of a, [1, 4], [1, 3], "openers"'] = Hash('view-openers', a, bytes([1, 4]), bytes([1, 3]), 'openers').hex()
    g['view values of a, [4], "values"'] = Hash('view-values', a, bytes([4]), 'values').hex()
    g['ciphertext of "c0", "c1"'] = Hash('ciphertext', 'c0', 'c1').hex()
    g['ciphertexts of a, "bounds"'] = Hash('ciphertexts', a, 'bounds').hex()
    g['committee of 2, order 9, keys "x", "y"'] = protocol.committee_hash(2, 9, [b'x', b'y']).hex()
    g['report of "report"'] = protocol.report_hash(b'report').hex()
    g['key file form of "report"'] = protocol.key_file_form(b'report').hex()
    g['mark under the first half of c, of a, b, 3'] = PRF(c[:32], 'mark', a, b, 3).read(32).hex()
    g['sealed "record"'] = (b'record' + Hash('stored', 'record')[:32]).hex()
    g['commit coin of a, 3, opener'] = G('commit-coin', a, 3, op).read(64).hex()
    g['coin piece of a, 3, opener'] = G('coin-piece', a, 3, op).read(64).hex()
    g['coin of a, [1, 3], b, c'] = G('coin', a, bytes([1, 3]), b, c).read(64).hex()
    g['block id of a, 5'] = G('block', a, 5).read(48).hex()
    g['commit w of a, 9, 2, opener'] = G('commit-w', a, 9, 2, op).read(64).hex()
    h = uniform_np(G('hide-w', a, 9, 2, op), W_MOD, 1536); g['hiding values, first 8'] = nums(h[:8]); g['hiding values, all 1,536'] = dg(i8(h))
    g['uniform half of a, "zero", 1, first prime, 16 values'] = nums(half(a, 'zero', 1, 0).ravel()[:16])
    lm = lambda *t: uniform_np(G('lock', a, 9, op, *t), P, 1024)
    m = lm(2, 700); g['lock matrix of a, 9, opener, 2, digit 700, first 8'] = nums(m[:8]); g['lock matrix, all 1,024'] = dg(i8(m))
    g['lock matrix of a, 9, opener, 4, no digit, all 1,024'] = dg(i8(lm(4)))
    m = uniform_np(G('mask-z', a, 9, 2, bytes([5]) * 32), Z_MOD, 1280); g['mask z of a, 9, 2, [5; 32], first 8'] = nums(m[:8]); g['mask z, all 1,280'] = dg(i8(m))
    g['view mask of a, 2, [6; 32], 9'] = G('view-mask', a, 2, bytes([6]) * 32, 9).read(48).hex()
    st = np.concatenate([residues(seed('block id', 48), i, 0, r) for i in range(2) for r in range(2)])
    g['streams of a block id, 2 outputs, 1 step, 2 rows, first 8'] = nums(st[:8]); g['streams, all 2,048'] = dg(st.astype('<u2').tobytes())
    ck, fr, pk_ = seed('coin key', 32), seed('fresh', 48), seed('pair key', 32)
    p = protocol.Party.__new__(protocol.Party); p.i = 3; p.ck = ck; p.b = dict(fresh=fr)
    g['draw of 3, fresh, "y", 9, a, none, 48 bytes'] = p.Draw('y', 9, a, protocol.NONE).read(48).hex()
    g['draw of 3, fresh, "v", 9, a, b, 48 bytes'] = p.Draw('v', 9, a, b).read(48).hex()
    p.i = 1; p.b = dict(S=[1, 3]); p.pair = [None, None, pk_]
    for nm, src, s, M, t in (('w', none, 'none', q, 'q'), ('lock', b, 'b', LOCK_MOD, '2^11'), ('v', b, 'b', V_MOD, '2^8 p^4'), ('z', b, 'b', Z_MOD, '2^8 q')):
        g['pad %s of 1, 3, a, 9, %s, 8 values below %s' % (nm, s, t)] = nums(p.Pad('pad-' + nm, a, 9, src, M, 8))
    g['view key of 1, 3, a, to 3'] = p.view_key(3, a, 3).hex()
    for i in (1, 2, 4):
        p.i = i; p.b = dict(S=[1, 2, 4]); p.pair = [seed('pair', 32, 16 * min(i, j) + max(i, j)) for j in range(1, 5)]
        g['all pads w of party %d on a, 9, none, 4 values' % i] = nums(p.Pad('pad-w', a, 9, none, q, 4)); g['gate key of party %d on a' % i] = p.vkey(a).hex()
    g['gaussian table, entries'] = str(len(TAIL))
    g['gaussian table, first entry'] = f16(TAIL[:1]).hex(); g['gaussian table, last entry'] = f16(TAIL[-1:]).hex(); g['gaussian table, all entries'] = dg(f16(TAIL))
    g['draws on "gauss" at the indexes 0 to 15'] = nums(gauss_from(int.from_bytes(seed('gauss', 16, i), 'little')) for i in range(16))
    fs = [0, 1, 2**127, 2**128 - 1] + [int.from_bytes(seed('fraction', 16, i), 'little') for i in range(4, 2048)]
    class Buf:
        def __init__(s, x): s.x = x
        def read(s, n): assert n == len(s.x); return s.x
    for nm, use in (('dither y', 'y'), ("dither y'", 'y-prime'), ('flood v', 'v'), ('flood z', 'z'), ('lock', 'lock')):
        r = Noisy(Buf(b''.join(seed(nm, 320, k) for k in range(2048))), use, fs, den=2**128)
        g[nm + ': noisy rounding, first 8'] = nums(r[:8]); g[nm + ': noisy rounding, all'] = dg(i8(r))
    d = refdealer.secrets(seed('dealer', 64, 92)); key, s = d['key'], d['s']
    g['stock key, the first xi, whose key fails the test'] = d['xis'][0].hex() if len(d['xis']) > 1 else 'the first key passes'
    g['stock key, xi'] = d['xis'][-1].hex()
    g['stock key, public key'] = dg(key['pk']); g['stock key, s1 and s2'] = dg(i8(s)); g['key test of the stock key'] = tf(key_test(s))
    sg = np.sign
    def first_fail(s0, lo):
        for n in range(1, 1281):
            t = s0.copy().ravel(); t[lo:lo + n] = 4 * sg(t[lo:lo + n])
            if not key_test(t.reshape(11, 256)): return n
    n = first_fail(s, 1280); t = s.copy().ravel(); t[1280:1280 + n - 1] = 4 * sg(t[1280:1280 + n - 1])
    g['key test: the first count of values of s2, set to 4 times their sign, that fails'] = str(n)
    g['key test: with one value of s2 fewer, the first such count of values of s1 that fails'] = str(first_fail(t, 0))
    A = key_a(s); g['weighted autocorrelation G_0 to G_3'] = nums(A[:4]); g['weighted autocorrelation, 256 values'] = dg(i8(A))
    fl = [math.floor(x) for x in gamma_bar(s)]; g['centres of Gamma, rounded down, first 8'] = nums(fl[:8]); g['centres of Gamma, rounded down, 128 values'] = dg(i8(fl))
    g['Gamma, first 8'] = nums(d['Gamma'][:8]); g['Gamma, 128 values'] = dg(i8(d['Gamma']))
    g['evaluation key'] = dg(i8(d['sk'])); g['opening key'] = dg(i8(d['ok'])); g['lock keys'] = dg(i8(d['g']))
    g['values of the seed rows'] = dg(i8(d['e_seed']))
    g['rounded w at 0, 255, 256, 767, 768, q - 257, q - 256, q - 1'] = nums(rd(np.array([0, 255, 256, 767, 768, q - 257, q - 256, q - 1])))
    pk = Picker(key['rho'])
    for k in (0, 1, 232, 233):                       # the numbers in the names of the lines
        o, w1, ct, ch = pk.pick(seed('mu', 64, k), values('rounded w %d' % k, W_MOD, 1536))
        g['pick %d: offset' % k] = str(o); g['pick %d: commitment hash' % k] = ct.hex(); g['pick %d: w1' % k] = dg(i8(w1))
        g['pick %d: challenge' % k] = dg(i8(ch)); g['pick %d: shift of z' % k] = dg(i8(offset(o)))
    chal = lambda i: mldsa.sample_in_ball(seed('challenge', 48, i))
    g['verdicts on the challenges 333,393 and 398,183'] = tf(Filters(chal(333393)), Filters(chal(398183)))
    g['weights on Gamma for challenge 0'] = dg(i8(e_of(chal(0))))
    cs = [chal(i) for i in range(4096)]; vd = [Filters(x) for x in cs]
    g['challenges admitted'] = str(sum(vd)); g['verdict on each challenge, one byte each'] = dg(bytes(vd))
    import samplers; g['the 512 cosines of the test on the peak'] = dg(i8(samplers.COS))
    f1, f2, f3 = TUNED['filters']; cnt = [0, 0, 0]
    for x, ok in zip(cs, vd):
        cc = ccstar(x)[1:128]; e, l = int((cc * cc).sum()) > f1, int(np.abs(cc).max()) > f2
        cnt[0] += e and not l; cnt[1] += l and not e; cnt[2] += not e and not l and not ok
    g['challenges over the energy alone, the largest value alone, and the peak alone'] = nums(cnt)
    bits = lambda v: sum(int(x) << i for i, x in enumerate(refused(v)))
    for v in (0, 454756608, 11368915224, 11368915225, 123456789012, 349707832320): g['range and refused cells (bit i for cell i) at %d' % v] = '%d %08x' % (range_of(v), bits(v))
    g['refused cells at each top digit, 4 bytes each'] = dg(b''.join(bits(t * P**3).to_bytes(4, 'little') for t in range(P)))
    others = [0] * 14
    for i, x in ((0, 0x3969fdf8bcce533d), (1, 0x3866a09e667f3bcc), (2, 0x3840000000000000), (13, 0x3856a09e667f3bc0)):
        f = lambda v: block_passes([[v if t == i else others[t] for t in range(14)]])
        g['bound %d with the bits %016x, and with one more' % (i, x)] = tf(f(x), f(x + 1))
    for n in (2, 8, 9, 32, 33, 128): g['lock coordinates for %d signers' % n] = str(lock_shape(n)[1] * n)
    place1 = 1
    for n in (3, 9, 33):
        g['the unlock key at place 1 of %d on zero coordinates' % n] = dg(i8(Encode(place1, n, seed('unlock key', 32))))
        g['the key at place 1 of %d, read from values of "lock sum"' % n] = Decode(values('lock sum', LOCK_MOD, lock_shape(n)[1] * n), n)[place1].hex()
    vp = 123456789012; bid, ct = seed('batch', 64), seed('c tilde', 48)
    g['lock matrices for two rows'] = dg(i8(np.array(lock_matrices(bid, 9, ct, vp, lines=2)).transpose(1, 0, 2, 3)))
    vec = lambda nm: ev6(np.array([values('%s %d' % (nm, i), QS[i], 15360).reshape(60, 256) for i in range(6)]))
    share = vec('share'); cth = lambda nm: (vec(nm + ' c0'), vec(nm + ' c1')); stat = cth('statistic')
    g['phase share of party 2 of [1, 2, 3]'] = dg(pack_modQ(Share(2, [1, 2, 3], share, stat)))
    g['phase share of party 1 of [1, 2, 3], which adds c0'] = dg(pack_modQ(Share(1, [1, 2, 3], share, stat)))
    g["hash of that ciphertext less v'/p^4"] = CtHash(ct_delta(stat, vp)).hex()
    ls = LockShare(2, [1, 2, 3], share, [cth('product %d' % j) for j in range(5)], lock_matrices(bid, 9, ct, vp, lines=4), n=774)
    g['lock share of party 2 on 774 coordinates'] = dg(f16(fractions(ring.to_rns(ls, range(6)))))
    ts = seed('table seed', SEED_BYTES)
    g['uniform half of zero row 1'] = dg(pack_modQ(np.array([half(ts, 'zero', 1, i) for i in range(6)])))
    hv = [half(ts, 'lock', 3, i).ravel()[:16] for i in (0, 5)]; rowb = pack_np(hv[0], QS[0]) + pack_np(hv[1], QS[5])
    g['uniform half of a lock row 3 on two primes, 16 values each'] = nums(np.concatenate(hv))
    g['the same values written as a row'] = rowb.hex(); g['table hash of those bytes'] = table_hash(rowb).hex()
    ln = ['%s %d %d %s' % (nm, n, entries_of(nm), [QS[i] for i in primes_of(nm)]) for nm, cnt, *_ in ROWS for n in range(cnt)]
    g['rows of the table, a line each'] = dg(''.join(x + '\n' for x in ln).encode())
    g['rows and bytes of the table'] = '%d %d' % (len(ln), table_size())
    g['last weight and grid for errors, seed values and Gamma'] = nums(CHAIN['error'] + CHAIN['seed'] + CHAIN['gamma'])
    g['weight of Gamma, times 2^64'] = str(refdealer.GAMMA0_64)
    limbs = np.array([values('block limb %d' % t, QS[t % 6], 15360) for t in range(12)]).reshape(2, 6, 60, 256)
    cts = [tuple((h + n) % MODS for h in limbs) for n in range(137)]
    B = dict(x=[tuple(map(ev6, c)) for c in cts[:8]], u=[cts[8 + 16 * k:24 + 16 * k] for k in range(7)], hot=cts[120:136], heads=cts[136])
    B['bounds'] = values('block bounds', 2**62, 98).reshape(7, 14).tolist()
    g['block hash of 137 ciphertexts and 98 bounds'] = BlockHash(B).hex()
    return g

def whole_table():
    """The lines of core/vectors/table.txt."""
    d = refdealer.secrets(seed('dealer', 64, 92)); ts = d['tseed']; g = {'seed of the table': ts.hex()}; data = bytearray(ts)
    for nm, cnt, *_ in ROWS:
        at = len(data)
        for n in range(cnt): data += row_bytes(nm, make_row(ts, nm, n, d, refdealer.row_err(d, nm, n)))
        g['all rows ' + nm] = dg(memoryview(data)[at:])
    g['hash of the table'] = table_hash(memoryview(data)).hex()
    return g
