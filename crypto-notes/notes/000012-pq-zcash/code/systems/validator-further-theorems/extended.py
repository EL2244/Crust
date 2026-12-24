"""The prototype with the rules that the extended validator adds: caps in the genesis record, tests of records on loading, announcements, the stop,
and no mint or deposit beyond the capacity. A Net is a genesis record with its branches; install() makes it the prototype's."""
import atexit, chain, glob, os, shutil, types
from hostile import *
NOCAP, NEVER = 2**128, 2**64
cdiv = lambda a, b: -(-a // b)

class Net:
    def __init__(s, brs, cap=NOCAP, dear=None, flow=NOCAP, notice=0, stop=NEVER):      # brs: dicts with t0, K, rules
        s.brs, s.cap, s.flow, s.notice, s.stop = [], cap, flow, notice, stop; s.dear = 16 * brs[0]['rules']['PRC'] if dear is None else dear
        s.brs = s.named(brs)
    def named(s, new, kept=()):      # the branches with their names, each chained to the one before
        o = list(kept)
        for b in new:
            b = dict(b, stage='Q'); f0, n0 = map(bytes.fromhex, pf.tables(b) or ['00' * 32] * 2); b.setdefault('f0', f0.hex()); b['n0'] = n0.hex()
            b['bd'] = s.name(b, o[-1]['bd'] if o else None); b.setdefault('told', dict(rs=b['rules']['RS'], sub=b['rules']['SUB'], K=b['K'][-1], price=b['rules']['PRC'])); o.append(b)
        return o
    def name(s, b, before):
        ext = le(s.cap) + le(s.dear) + le(s.flow) + le(s.notice, 4) if before is None and s.cap < 2**64 else b''
        return Gr('br', P0 + (bytes.fromhex(before) if before else Z32) + le(b['t0'], 4) + bytes([1, len(b['K'])]) + J(le(k, 2) for k in b['K']) +
                  J(le(b['rules'][k]) for k in RN) + bytes.fromhex(b['f0'] + b['n0']) + ext).hex()
    def load(s, new, stop, height):      # new records in place of those not yet announced
        n = copy.copy(s); n.brs = [b for b in s.brs[:1]] + [b for b in s.brs[1:] if b['t0'] < height + s.notice] + new; n.stop = stop; return n
    def may_load(s, new, stop, height):
        return all(b['t0'] >= height + s.notice for b in new) and (stop == s.stop or height + max(1, s.notice) <= min(stop, s.stop))
    def word(s, t):
        u = t + s.notice
        return b'' if not s.notice else b'\1' if u == s.stop else next((b'\2' + bytes.fromhex(b['bd']) for b in s.brs[1:] if b['t0'] == u), b'\0')
    def issue(s):
        h = min(s.stop, 2**32); ends = [b['t0'] for b in s.brs[1:]] + [h]
        return sum(b['told']['sub'] * max(min(e, h) - b['t0'], 0) for b, e in zip(s.brs, ends))
    def room(s, b, L=172000):      # actions and bytes that a lone payment may have after any chain, beside a block proof of L bytes
        r = types.SimpleNamespace(**b['rules']); T = 342 * b['K'][-1]; fix = r.UL + cdiv(2**14 * E * (r.NC + r.NZ), 1000 * LAG)
        if not (r.NSEAL and r.ROOM > 1024 and r.BCAP >= 85300 and fix <= r.TCAP): return 0, 0
        one = r.UG + r.UA + r.UB + r.US + r.UT + r.UE + cdiv(T, r.DS) + cdiv(T, r.DE) + cdiv(T, r.DT)
        return min(r.ROOM - 1025, 2 * min(r.GROUPS, r.SLOW, r.NIT, 2047, (r.TCAP - fix) // one if one else 0)), min(2**27, max(r.BCAP - 85300 - L, 0))
    def refused(s):      # the reason why these records do not load, or ''
        B = s.brs; R = [b['rules'] for b in B]; told = [b['told'] for b in B]
        tests = dict(
            order=B[0]['t0'] == 0 and all(a['t0'] < b['t0'] < 2**32 for a, b in zip(B, B[1:])),
            names=all(b['bd'] == s.name(b, a) for a, b in zip([None] + [x['bd'] for x in B], B)) and len({b['bd'] for b in B}) == len(B),
            told=all(t == dict(rs=r['RS'], sub=r['SUB'], K=b['K'][-1], price=r['PRC']) for t, r, b in zip(told, R, B)),
            timing=all([r[k] for k in RN[:4]] == [E, LAG, LA, MD] for r in R),
            ranges=all(sorted(set(b['K'])) == b['K'] and 0 < len(b['K']) <= 2 and b['K'][-1] < 1023 and min(r[k] for k in 'PRC RS DS DE DT DN'.split()) > 0 and
                       all(r[k] <= v for k, v in dict(RS=16, ROOM=2**14, BCAP=2**28, NIT=2**13, RIPE=2**15, BURN=2**12).items()) for b, r in zip(B, R)),
            caps=(s.flow < 2**64 and s.notice < 2**32 if s.cap < 2**64 else (s.cap, s.flow, s.notice, s.dear) == (NOCAP, NOCAP, 0, 16 * told[0]['price'])) and
                 s.dear < 2**32 and s.notice <= min(E, s.stop) and s.issue() <= s.cap,
            each=all(0 < t['price'] <= s.dear and t['sub'] <= s.flow and b['t0'] < s.stop and (b['t0'] == 0 or s.notice <= b['t0']) for t, b in zip(told, B)),
            rising=all(a['K'] <= b['K'] for a, b in zip(told, told[1:])))
        bad = [k for k, v in tests.items() if not v]
        return bad[0] if bad else '' if all(n >= 32 and z >= 2**16 for n, z in map(s.room, B)) else 'room'

NOW = [None]
def install(net):      # the stop is entered as a switch of stage, since the block before it sends no digest of the state either
    NOW[0] = net; B = net.brs + [dict(net.brs[-1], t0=net.stop, stage='M', bd='00' * 32)] * (net.stop < 2**32)
    NET['BR'][:] = B; BR[:] = [(b['t0'], i + 1, b['stage'], b['K'][-1], *b['K']) for i, b in enumerate(B)]
    RU[:] = [types.SimpleNamespace(**b['rules']) for b in B]; BD[:] = [bytes.fromhex(b['bd']) for b in B]; lg.word = net.word; lg.lib.cache_clear()
LIBS = {}; plain_lib, plain_valid = lg.libk.__wrapped__, lg.valid
def libk(br, k):      # libraries are kept by the branch's name, since numbers change with the records
    if RE and NOW[0] and br > len(NOW[0].brs): br -= 1      # blocks from the stop on are made with the last branch's libraries
    key = BD[br - 1], k
    if key not in LIBS: LIBS[key] = plain_lib(br, k)
    LIBS[key].br = br; return LIBS[key]
def valid(S, raw):
    t = S.t; need('x.stop', t < NOW[0].stop); B = Blk(raw); opens = lambda u: ix(u) <= brat(t)[3] and alive(u)
    need('x.mint', not B.mint or opens(t + MD + 1)); need('x.deposit', all(f.vbal >= 0 for f in B.fs) or opens(t + 1)); return plain_valid(S, raw)
def so(name, s):      # a copy of the proof libraries for each name
    s.d = d = '%s/b%s-%d' % (LD, s.bd.hex()[:16], os.getpid())
    if not os.path.isdir(d): os.makedirs(d); atexit.register(shutil.rmtree, d); [shutil.copy(f, d) for k in s.ks for f in glob.glob(LD + '/*Q_%d.*' % k) + glob.glob(LD + '/libap*') + glob.glob(LD + '/libseal*')]
    return C.CDLL(d + '/' + name)
lg.libk, lg.valid = libk, valid
if RE: import real_proofs; pf.so = real_proofs.so = so
def replay(blocks):      # the state after all blocks, from the start; None if one is refused
    S = Full(); Full.G0.clear()
    try: [S.add(b) for b in blocks]
    except Bad: return None
    return S
