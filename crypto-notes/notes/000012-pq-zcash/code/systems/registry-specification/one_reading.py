#!/usr/bin/env python3
"""Rules D1 to D5 of the registry design, computed in one reading of the request.

whole() applies the rules to a request held in memory. Device reads the same
request as a stream of items, each once. Between two items it keeps nothing but
the byte strings in its RAM and running hash states, and we record the peak.
The hashes, the KEM and the seals are stand-ins with the specified lengths.
"""
import hashlib, random, struct

T = (2, 3, 4, 6, 8, 12, 16, 24, 32); UNIT = 500; DUST = 500; OFF = 1 << 62
CLASSES = (0, 80, 528); EK = CT = 1568; Z_LEN = 2048; SMALL = 16
B2_STATE = 216            # chaining value, counter, buffer and its length
SCRATCH = 1024            # a Keccak state, a compression, or the rows of one ladder layer
HANDSHAKE = 1616 + 120    # a handshake blob with ML-KEM-1024, and its token
SIGNER = 8764             # the firmware in signing/ladder-hypertree-signatures/device
ZERO = bytes(32)

def enc(*f): return b''.join(struct.pack('<I', len(x)) + x for x in (y if isinstance(y, bytes) else y.encode() if isinstance(y, str) else (y % (1 << 128)).to_bytes(16, 'little') for y in f))
def H2(*f, n=32): return hashlib.shake_256(enc(*f)).digest(n)
def B2(p): return hashlib.blake2b(digest_size=32, person=p.encode())
def b2(p, x): h = B2(p); h.update(x); return h.digest()
def H(dom, *f): return hashlib.blake2s(enc(*f), key=dom.encode()).digest()
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b))
def seal(k, ad, x): t = H2('mac', k, ad, x, n=16); return t + xor(x, H2('pad', k, t, n=len(x)))
def unseal(k, ad, c):
    x = xor(c[16:], H2('pad', k, c[:16], n=len(c) - 16)); need(H2('mac', k, ad, x, n=16) == c[:16]); return x
def u(x, n): return (x % (1 << 8 * n)).to_bytes(n, 'little')
def i(b): return int.from_bytes(b, 'little')
def s(b): return int.from_bytes(b, 'little', signed=True)
class Refuse(Exception): pass
def need(c):
    if not c: raise Refuse

# Functions of one account, one note or one output. Both programs use them.
def blob_key(seed, ix): return H2('blob', H2('dev', seed, ix))
def tok_key(seed, ix): return H2('tok', H2('dev', seed, ix))
def script(seed, n): return b2('script', H2('xpub', seed, n))
def account(seed, it):                      # ACC, and the record that later steps use
    _, ix, rng, blob, ak, tag = it; z = unseal(blob_key(seed, ix), b'', blob)
    name, ru, bit, vs, uw = z[:16], z[16:20], z[20:21], z[21:53], z[53:85]; pol = H('pol', z[21:])
    words = H2('words', H2('dev', seed, ix), pol, n=9)
    return pol + vs + uw + ak + tag + name + words + u(ix, 2) + ru + bit + u(rng, 1) + b'\0', ('ACC', name, ix, i(ru), words, H('leaves', z[85:]))
A = dict(pol=(0, 32), vs=(32, 64), uw=(64, 96), name=(160, 176), words=(176, 185), ix=(185, 187), ru=(187, 191), bit=(191, 192), rng=(192, 193))
def f(a, k): return a[A[k][0]:A[k][1]]
def tree(a, t, e): return H2(t, f(a, 'vs'), e)
def address(a, nks): nk = H2('nk', nks, f(a, 'pol'), f(a, 'uw')); return nk, H('pk', nk, f(a, 'pol'))
def cm(a, v, rcm, pk): return H('cm', a, v, rcm, pk, ZERO)
def note(k, t, chk, pk, a, v, cls):
    need(0 <= v < 1 << 51); hdr = t + xor(chk + u(v << 3 | cls, 8)[:6], bytes(2) + H2('w', k, t, n=6)); return hdr, cm(a, v, H2('rcm', k, hdr, pk, a, v), pk)
def slot(a, it):                            # leaf, note key, asset, effective value, position
    _, mode, path, asset, v, rcm, amt, pos, rest, c, _ = it; nk, pk = address(a, tree(a, 'nt', path)); need(amt <= v < 1 << 51)
    lam = H('leaf', cm(asset, v, rcm, pk), amt, pos, rest); return lam, H('mk', nk, rcm, lam), asset, v - amt, pos
def link(salt, a, u0, u1): need(0 <= u0 < 1 << 63 and 0 <= u1 < 1 << 63); return H('lk', salt, a, u0, u1)
def handshake(kp, j, body):
    nu = H2('open', kp, j, H2('G', body)); ct = H2('ct', body[64:], nu, n=CT); K = H2('K', nu, ct, H2('key', body[64:], nu))
    return K, nu + ct + H2('conf', body[32:64], K, nu, ct, n=16)
def output(seed, a, e, kp, cls, j, it, ck):  # hdr, x, record, kind, asset, value, shown, tail
    kind, ix = it[1], i(f(a, 'ix'))
    if kind == 'own':
        _, _, t, asset, v, _ = it; need(j == 0 or asset or v == 0 or v >= DUST)
        hdr, x = note(H2('k', tree(a, 'chg', e), t), t, H2('c', tree(a, 'det', e), t, n=2), address(a, H2('n', tree(a, 'own', e), t))[1], asset, v, cls)
        return hdr, x, bytes(65), kind, asset, v, None, None
    need(j > 0)
    if kind == 'pay':
        _, _, body, tok, lane, ctr, asset, v, name, _ = it; eta, pk = H2('G', body), body[:32]
        if type(tok) is bytes: z = unseal(tok_key(seed, ix), f(a, 'pol'), tok); need(z[:32] == eta and z[64:96] == pk); K = z[32:64]
        else: K = handshake(H2('kp', tree(a, 'log', tok[0]), tok[1]), tok[2], body)[0]      # from the carrier's part key
        need(v > 0 and ctr < 1 << 16 and lane < 16); k = H2('view', K, e, lane, ctr); d = H2('det', K, e, lane, ctr)
        hdr, x = note(k, d[:8], d[8:10], pk, asset, v, cls); return hdr, x, b'\1' + k + pk, kind, asset, v, eta + name + u(v, 8) + u(asset > 0, 1) + b'C', None
    hdr, x = H2('dh', kp, j, n=16), cm(0, 0, H2('dr', kp, j), H2('dp', kp, j))
    if kind == 'ck': need(ck is not None); return hdr, H('prf', ck[:32], ck[32:], H2('ctr', kp, j, n=11)), b'\2' + bytes(64), kind, 0, 0, None, None
    if kind == 'pad': return hdr, x, b'\3' + bytes(64), kind, 0, 0, None, None
    if kind == 'box': return hdr, x, b'\5' + it[2], kind, 0, 0, None, None                 # a mailbox checkpoint
    _, _, body, box, given = it; K, blob = handshake(kp, j, body); eta = H2('G', body); t = H2('box', body[32:64], e, box, n=8)
    tok = given or seal(tok_key(seed, ix), f(a, 'pol'), eta + K + body[:32] + bytes(8))      # given, if there are co-signers
    return t + H2('chk', body[32:64], e, t, x, n=8), x, b'\4' + K + body[:32], kind, 0, 0, eta, blob + tok
def coordinate(it, asset, astar):           # rule B's bit, the last field of a spend, an own output or a payment
    b = it[-1] if it[1] in ('spend', 'own', 'pay') else 0; need(b in (0, 1) and asset == (astar if b else 0)); return b
def test_ranges(rs, m): need(len(rs) <= 4 and all(lo <= hi < m for lo, hi in rs) and all(x[1] < y[0] or y[1] < x[0] for n, x in enumerate(rs) for y in rs[:n]))
def foot(words, theta, pol, pins, k):
    w = H('E', words, theta, pol, pins)
    for j in reversed(range(k)): w = H('lad', j, w)
    return w
def memo(kp, rec, x, w0, j, text, cls):
    need(len(text) == CLASSES[cls] - 16); return seal(rec[1:33] if rec[0] == 1 else H2('memo', kp, j), x + w0 + u(j, 1), text)
def outflow(lk, sign): return [(a, sign * (c - OFF)) for a, c in ((0, lk[1]), (lk[0], lk[2])) if sign * (c - OFF) > 0]
def closing(e, ranges, accts, tot, pub, payer, outside):
    pages = []
    for (n, asset), (inp, own, pay, caps, cnt) in sorted(tot.items()):
        a = accts[n]; gain = own + pay > inp; need(not gain or 0 < i(f(a, 'ru')) >= e)
        pages.append(('total', f(a, 'name'), f(a, 'words'), asset, inp, own, cnt, caps, inp - own + caps, gain and f(a, 'bit')))
    for r in range(len(ranges)):
        q = payer[2 * r:2 * r + 2]; pages.append(('range', r, max(0, pub[r] + sum(p[0] - p[1] for p in q)), [(p[0] - p[2], p[4]) for p in q if p[3] and not p[4] & outside]))
    return pages + [('approve', e)]
def digests(branch, e, effs, prev, amts, outs, idx, ranges, accts, xin):
    sh = b2('sighash', u(branch, 4) + u(e, 4) + effs + prev + amts + outs + idx)
    return sh, [H('msg', sh, *ranges[i(f(a, 'rng'))]) for a in accts], [(pos, b2('xsig', sh + name + u(v, 8) + scr)) for pos, name, v, scr in xin]

def whole(seed, q):
    """The rules, on a request that is all in memory."""
    e, m, ranges = q['e'], len(q['parts']), q['ranges']; accts, pages = zip(*(account(seed, a) for a in q['accts'])); pages = list(pages)
    test_ranges(ranges, m); need(len({f(a, 'pol') for a in accts}) == len(accts))
    inside = {p: r for r, (lo, hi) in enumerate(ranges) for p in range(lo, hi + 1)}; tot, pub, effs, toks, last = {}, [0] * len(ranges), [], [], None
    for n, p in enumerate(q['parts']):
        if n not in inside: effs.append(b2('eff', p['head'] + (p['link'] or b'') + p['memo'] + p['w0'])); last = p['link']; continue
        r = inside[n]; lo, hi = ranges[r]; _, an, sg, om, pb, base, k, cls, d, astar, lin, lout = p['hd']; a = accts[an]; need(i(f(a, 'rng')) == r and k <= 8 and d < 256 and abs(pb) < 1 << 51)
        kp = H2('kp', tree(a, 'log', e), p['outs'][0][2]); sl = [slot(a, x) if x[1] != 'dummy' else None for x in p['slots']]; md = [x[1] for x in p['slots']]
        o = [output(seed, a, e, kp, cls, j, x, sl[j][1] + u(p['slots'][j][9], 4) if j < sg and md[j] == 'ck' else None) for j, x in enumerate(p['outs'])]
        need((lin is None) == (last is None) and (lin is None or link(lin[0], astar, *lin[1:]) == last))
        last = link(H2('salt', kp), astar, *lout) if lout else None; cap = base * UNIT * T[k]; need(o[0][3] == 'own' and p['outs'][0][-1] == 0 and cap <= o[0][5])
        vals = [('spend', x[2], x[3], coordinate(it, x[2], astar)) for x, it in zip(sl, p['slots']) if it[1] == 'spend'] + [(x[3], x[4], x[5], coordinate(it, x[4], astar)) for x, it in zip(o, p['outs'])]
        for c in (0, 1):
            need(sum(v if kd == 'spend' else -v for kd, _, v, b in vals if b == c) + (lin[1 + c] if lin else OFF) == (lout[c] if lout else OFF) + (pb if c == 0 else 0))
        for asset in {0} | {x[1] for x in vals}:
            inp, own, pay = (sum(v for kd, x, v, _ in vals if kd == w and x == asset) for w in ('spend', 'own', 'pay')); cnt = sum(kd == 'own' and x == asset for kd, x, _, _ in vals)
            tot[an, asset] = [x + y for x, y in zip(tot.get((an, asset), [0] * 5), (inp, own, pay, cap * (asset == 0), cnt))]
        if d >> 4: pages.append(('claim', n, d >> 4, d & 15))                                # flags, then the device number
        pins = b''.join(x[0] if y == 'spend' else ZERO for x, y in zip(sl, md)); kinds = sum(1 << l for l, y in enumerate(md) if y == 'spend')
        log = u(k | lo << 4 | hi << 14 | d << 24, 4) + b''.join(u(x[4], 8) if y == 'spend' else b'\xff' * 8 for x, y in zip(sl, md)) + b''.join(x[2] for x in o[1:])
        theta = H2('theta', kp, b2('theta', bytes([sg, om]) + b''.join(x[0] for x in o) + pins + (last or b'') + log))
        w0 = foot(bytes([0, sg, om, k, kinds]) + u(lo, 2) + u(hi, 2), theta, f(a, 'pol'), pins, k)
        mm = seal(H2('logkey', kp), w0, log) + b''.join(memo(kp, o[j][2], o[j][1], w0, j, p['texts'][j - 1], cls) for j in range(1, om) if cls) + b''.join(x[7] or b'' for x in o)
        effs.append(b2('eff', bytes([bool(lout), sg, om]) + u(pb, 8) + u(base, 2) + b''.join(x[1] + x[0] for x in o) + (last or b'') + u(len(mm), 2) + mm + w0))
        pub[r] += pb; toks += [x[7][-120:] for x in o if x[7]]
        pages += [('payee', n, j, x[6], p['texts'][j - 1] if cls else b'') for j, x in enumerate(o) if x[3] == 'pay'] + [('channel', n, x[6]) for x in o if x[7]]
        whose = lambda j: q['parts'][j]['hd'][1] if j in inside else None
        if n == lo and lin: pages.append(('link', n, outflow((astar, *lin[1:]), -1), whose(n - 1)))
        if n == hi and lout: pages.append(('link', n, outflow((astar, *lout), 1), whose(n + 1)))
    need(last is None); Q = {x: 2 * r + c for r, (lo, _) in enumerate(ranges) for c, x in enumerate((lo, m + lo))}; mine = {script(seed, n): n for n in range(SMALL)}
    payer = [[sum(x[2] for x in q['xin'] if x[4] == p), sum(x[1] for x in q['xout'] if x[3] == p), sum(x[1] for x in q['xout'] if x[3] == p and x[2] in mine),
              all(x[3] in mine for x in q['xin'] if x[4] == p), sum({1 << mine[x[3]] for x in q['xin'] if x[4] == p and x[3] in mine})] for p in Q]
    need(all(max(y[:2]) < 1 << 51 for y in payer) and all(x[-3] >= 0 for x in q['xin'] + q['xout'] if x[-1] in Q))
    outside = sum({1 << mine[x[-2]] for x in q['xin'] + q['xout'] if x[-1] not in Q and x[-2] in mine})
    pages += [('transparent', x[3], x[1], x[2]) for x in q['xout'] if x[3] in Q] + closing(e, ranges, accts, tot, pub, payer, outside)
    xin = [(n, x[1], x[2], x[3]) for n, x in enumerate(q['xin']) if x[4] in Q and payer[Q[x[4]]][3] and not payer[Q[x[4]]][4] & outside]
    cat = lambda p, g: b2(p, b''.join(g))
    return pages, digests(q['branch'], e, cat('effs', [u(m, 2)] + effs), cat('prev', (x[1] for x in q['xin'])), cat('amts', (u(x[2], 8) + x[3] for x in q['xin'])),
                          cat('outs', (u(x[1], 8) + x[2] for x in q['xout'])), cat('idx', (u(x[-1], 2) for x in q['xin'] + q['xout'])), ranges, accts, xin), toks

def items(q):
    """The order of reading."""
    yield ('head', q['branch'], q['e'], len(q['parts']), q['ranges'], len(q['accts']), len(q['xin']), len(q['xout']))
    yield from q['accts']
    for p in q['parts']:
        if 'hd' not in p:
            for n in range(0, len(p['head']), 512): yield ('bytes', p['head'][n:n + 512])
            yield ('flink', p['link'])
            for n in range(0, len(p['memo']), 512): yield ('bytes', p['memo'][n:n + 512])
            yield ('fend', p['w0'])
        else:
            yield p['hd'] + (p['outs'][0][2],); yield from p['slots']; yield from p['outs']
            for t in p['texts']: yield ('text', t)
    yield from q['xin']; yield from q['xout']; yield ('end',)
def size(it): return sum(len(x) if isinstance(x, bytes) else sum(map(size, [x])) if isinstance(x, (tuple, list)) else 1 if isinstance(x, str) or x is None else 8 for x in it)

class Device:
    """Each method handles one item. Only self.m (bytes) and self.h (hash states) outlive it."""
    def __init__(self, seed): self.seed, self.m, self.h, self.pages, self.peak, self.item = seed, {}, {}, [], 0, 0
    def ram(self): return sum(map(len, self.m.values())) + B2_STATE * len(self.h)
    def run(self, stream):
        for it in stream:
            out = getattr(self, it[0])(it); assert all(type(x) is bytes for x in self.m.values()); self.item = max(self.item, size(it)); self.peak = max(self.peak, self.ram())
        return out
    def hd(self):
        x = self.m['head']; return i(x[:4]), i(x[4:8]), i(x[8:10]), [(i(x[n:n + 2]), i(x[n + 2:n + 4])) for n in range(17, len(x), 4)]
    def rng(self, n): return next((r for r, (lo, hi) in enumerate(self.hd()[3]) if lo <= n <= hi), None)
    def add(self, key, vals, w=9): old = self.m.get(key, bytes(w * len(vals))); self.m[key] = b''.join(u(s(old[w * n:w * n + w]) + x, w) for n, x in enumerate(vals))
    def get(self, key, w=9): x = self.m[key]; return [s(x[n:n + w]) for n in range(0, len(x), w)]
    def keys(self, kind): return [k for k in self.m if type(k) is tuple and k[0] == kind]
    def close(self, name): self.m['d', name] = self.h.pop(name).digest()
    def head(self, it):
        _, br, e, m, rs, na, ni, no = it; test_ranges(rs, m); self.m['head'] = u(br, 4) + u(e, 4) + u(m, 2) + u(na, 1) + u(ni, 3) + u(no, 3) + b''.join(u(a, 2) + u(b, 2) for a, b in rs)
        self.m['at'] = u(0, 2); self.m['last'] = b''; self.h['effs'] = B2('effs'); self.h['effs'].update(u(m, 2))
        for r in range(len(rs)): self.add(('pub', r), [0])
    def acct(self, it):
        a, page = account(self.seed, it); need(all(f(self.m[k], 'pol') != f(a, 'pol') for k in self.keys('a'))); self.m['a', len(self.keys('a'))] = a; self.pages.append(page)
    def bytes(self, it): self.h.setdefault('eff', B2('eff')).update(it[1])
    def flink(self, it): self.m['last'] = it[1] or b''; self.h['eff'].update(self.m['last'])
    def fend(self, it): self.h['eff'].update(it[1]); self.h['effs'].update(self.h.pop('eff').digest()); self.m['at'] = u(i(self.m['at']) + 1, 2)
    def part(self, it):
        _, an, sg, om, pb, base, k, cls, d, astar, lin, lout, t0 = it; m = self.m; n = i(m['at']); r = self.rng(n); a = m['a', an]; e, (lo, hi) = self.hd()[1], self.hd()[3][r]
        need(i(f(a, 'rng')) == r and k <= 8 and d < 256 and abs(pb) < 1 << 51 and (lin is None) == (not m['last']) and (lin is None or link(lin[0], astar, *lin[1:]) == m['last']))
        m['kp'] = kp = H2('kp', tree(a, 'log', e), t0); m['last'] = link(H2('salt', kp), astar, *lout) if lout else b''
        m['p'] = bytes([an, sg, om, k, cls, 0, 0, 0]) + u(astar, 8) + u(base * UNIT * T[k], 8) + t0; m['log'] = u(k | lo << 4 | hi << 14 | d << 24, 4); m['tail'] = b''
        self.add('bal', [(lin[1] if lin else OFF) - (lout[0] if lout else OFF) - pb, (lin[2] if lin else OFF) - (lout[1] if lout else OFF)])
        self.add(('pub', r), [pb]); self.row(an, 0, [0, 0, 0, base * UNIT * T[k], 0])
        self.h['eff'] = B2('eff'); self.h['eff'].update(bytes([bool(lout), sg, om]) + u(pb, 8) + u(base, 2)); self.h['theta'] = B2('theta'); self.h['theta'].update(bytes([sg, om]))
        if d >> 4: self.pages.append(('claim', n, d >> 4, d & 15))
        if n in (lo, hi): m['edge', n] = u(n, 2) + u(an, 1)
        if n == lo and lin: m['flow', n, -1] = b''.join(u(x, 8) for x in (astar, *lin[1:]))
        if n == hi and lout: m['flow', n, 1] = b''.join(u(x, 8) for x in (astar, *lout))
    def row(self, an, asset, vals): self.m['key', an, asset] = u(an, 1) + u(asset, 8); self.add(('t', an, asset), vals)
    def count(self, it, asset, v): b = coordinate(it, asset, i(self.m['p'][8:16])); self.add('bal', [v * (1 - b), v * b])
    def bump(self, pos, by=1): p = bytearray(self.m['p']); p[pos] += by; self.m['p'] = bytes(p); return p[pos] - by
    def slot(self, it):
        m = self.m; an = m['p'][0]; l = self.bump(5); m['s', l], pos = ZERO + b'd', b'\xff' * 8
        if it[1] != 'dummy':
            lam, mk, asset, v, at = slot(m['a', an], it)
            if it[1] == 'ck': m['s', l] = mk + u(it[9], 4) + b'c'
            else: m['s', l], pos = lam + b's', u(at, 8); self.bump(7, 1 << l); self.count(it, asset, v); self.row(an, asset, [v, 0, 0, 0, 0])
        m['log'] += pos
    def out(self, it):
        m = self.m; an, sg, om, k, cls = m['p'][:5]; j = self.bump(6); sl = m.get(('s', j), b'd'); n, e = i(m['at']), self.hd()[1]
        hdr, x, rec, kind, asset, v, shown, tail = output(self.seed, m['a', an], e, m['kp'], cls, j, it, sl[:36] if sl[-1:] == b'c' else None)
        if j == 0: need(kind == 'own' and it[-1] == 0 and it[2] == m['p'][24:32] and i(m['p'][16:24]) <= v)
        else: m['log'] += rec; m['x', j] = x
        self.h['eff'].update(x + hdr); self.h['theta'].update(hdr); self.count(it, asset, -v)
        if kind == 'own': self.row(an, asset, [0, v, 0, 0, 1])
        if kind == 'pay': self.row(an, asset, [0, 0, v, 0, 0]); m['pay', j] = shown
        if tail: m['tail'] += tail; m['tok', n, j] = tail[-120:]; self.pages.append(('channel', n, shown))
        if j < om - 1: return
        need(self.get('bal') == [0, 0]); del m['bal']; lo, hi = self.hd()[3][self.rng(n)]
        pins = b''.join(x[:32] if x[-1:] == b's' else ZERO for x in (m.pop(('s', l)) for l in range(sg))); h = self.h.pop('theta'); h.update(pins + m['last'] + m['log'])
        m['w0'] = foot(bytes([0, sg, om, k, m['p'][7]]) + u(lo, 2) + u(hi, 2), H2('theta', m['kp'], h.digest()), f(m['a', an], 'pol'), pins, k)
        self.h['eff'].update(m['last'] + u(16 + len(m['log']) + CLASSES[cls] * (om - 1) + len(m['tail']), 2) + seal(H2('logkey', m['kp']), m['w0'], m['log'])); self.bump(6, 1 - om)
        if not cls:
            for j in range(1, om): self.text(('text', b''))
    def text(self, it):
        m = self.m; an, sg, om, k, cls = m['p'][:5]; j = self.bump(6); n = i(m['at']); x = m.pop(('x', j)); at = 4 + 8 * sg + 65 * (j - 1)
        if cls: self.h['eff'].update(memo(m['kp'], m['log'][at:at + 65], x, m['w0'], j, it[1], cls))
        if ('pay', j) in m: self.pages.append(('payee', n, j, m.pop(('pay', j)), it[1]))
        if j == om - 1:
            self.h['eff'].update(m.pop('tail')); self.fend((0, m.pop('w0')))
            for key in ('p', 'kp', 'log'): del m[key]
    def phase(self, to):                    # parts, then inputs, then outputs
        m, at = self.m, self.m.get('phase', b'\0')[0]
        if at == 0 < to:
            need(not m.pop('last')); self.close('effs'); m['mine'] = b''.join(script(self.seed, n) for n in range(SMALL)); m['outside'] = u(0, 2); m['at'] = u(0, 2)
            for n in ('prev', 'amts', 'idx'): self.h[n] = B2(n)
            for r in range(2 * len(self.hd()[3])): m['q', r] = bytes(24) + b'\1' + bytes(2)
        if at < 2 <= to: self.close('prev'); self.close('amts'); self.h['outs'] = B2('outs')
        m['phase'] = bytes([to])
    def payer(self, ix, scr, inp, outp):
        m, (_, _, mm, rs) = self.m, self.hd(); self.h['idx'].update(u(ix, 2)); key = next((n for n in range(SMALL) if m['mine'][32 * n:32 * n + 32] == scr), None)
        r = next((2 * r + c for r, (lo, _) in enumerate(rs) for c in (0, 1) if ix == lo + c * mm), None)
        if r is None:
            if key is not None: m['outside'] = u(i(m['outside']) | 1 << key, 2)
            return None, None
        q = m['q', r]; own = key is not None; is_in = inp is not None
        need(min(inp or 0, outp) >= 0 and max(i(q[:8]) + (inp or 0), i(q[8:16]) + outp) < 1 << 51)
        m['q', r] = u(i(q[:8]) + (inp or 0), 8) + u(i(q[8:16]) + outp, 8) + u(i(q[16:24]) + outp * own, 8) + bytes([q[24] and (own or not is_in)]) + u(i(q[25:]) | (1 << key if own and is_in else 0), 2)
        return r, key
    def xin(self, it):
        self.phase(1); _, name, v, scr, ix = it; n = i(self.m['at']); self.m['at'] = u(n + 1, 2); self.h['prev'].update(name); self.h['amts'].update(u(v, 8) + scr); r, key = self.payer(ix, scr, v, 0)
        if key is not None: self.m['i', n] = u(n, 2) + name + u(v, 8) + bytes([key << 3 | r])
    def xout(self, it):
        self.phase(2); _, v, scr, ix = it; self.h['outs'].update(u(v, 8) + scr)
        if self.payer(ix, scr, None, v)[0] is not None: self.pages.append(('transparent', ix, v, scr))
    def end(self, it):
        self.phase(2); self.close('outs'); self.close('idx'); m = self.m; br, e, _, rs = self.hd(); out = i(m['outside'])
        accts = [m[k] for k in self.keys('a')]; payer = [[i(q[:8]), i(q[8:16]), i(q[16:24]), bool(q[24]), i(q[25:])] for q in (m['q', r] for r in range(2 * len(rs)))]
        self.pages += [('link', n, outflow([i(m[k][j:j + 8]) for j in (0, 8, 16)], sg), m['edge', n + sg][2] if ('edge', n + sg) in m else None) for k in self.keys('flow') for _, n, sg in [k]]
        self.pages += closing(e, rs, accts, {k[1:]: self.get(k) for k in self.keys('t')}, [self.get(('pub', r))[0] for r in range(len(rs))], payer, out)
        xin = [(i(x[:2]), x[2:38], i(x[38:46]), m['mine'][32 * (x[46] >> 3):32 * (x[46] >> 3) + 32]) for x in (m[k] for k in self.keys('i')) if payer[x[46] & 7][3] and not payer[x[46] & 7][4] & out]
        return self.pages, digests(br, e, *(m['d', n] for n in ('effs', 'prev', 'amts', 'outs', 'idx')), rs, accts, xin), [m[k] for k in self.keys('tok')]

def request(seed, g, layout, na, shapes, cls, kinds, ni, no, assets=(7,), mine=0.7):
    """layout lists, for each part, its range or None."""
    R = g.randbytes; e = 40; nr = len({r for r in layout if r is not None}); ranges = [(layout.index(r), len(layout) - 1 - layout[::-1].index(r)) for r in range(nr)]
    accts = [('acct', ix, ix % nr, seal(blob_key(seed, ix), b'', R(16) + u(99, 4) + u(g.random() < .3, 1) + R(Z_LEN)), R(32), R(32)) for ix in range(na)]
    parts, carry, used = [], None, 0
    for n, r in enumerate(layout):
        more = n + 1 < len(layout) and g.random() < .6
        if r is None:
            carry = (R(32), g.choice(assets), OFF + g.randrange(-9999, 9999), OFF + g.choice((0, g.randrange(DUST, 9999)))) if more else None
            parts.append(dict(head=R(13 + 48 * g.choice((2, 4))), link=carry and link(*carry), memo=R(g.randrange(100, 3000)), w0=R(32))); continue
        c = [x for x in range(na) if x % nr == r]; an = c[used % len(c)]; used += 1; a = account(seed, accts[an])[0]; sg, om = g.choice(shapes); astar = carry[1] if carry else g.choice(assets)
        sl = [('slot', 'spend' if l == 0 else g.choice(('spend', 'spend', 'ck', 'dummy')), g.randrange(99), astar * b, (1 << 40) + g.randrange(1 << 40), R(32), g.randrange(999), g.randrange(1 << 40), R(65), g.randrange(e), b) for l in range(sg) for b in [l and g.randrange(2)]]
        sl = [x if x[1] != 'dummy' else x[:2] for x in sl]; bal = [sum(x[4] - x[6] for x in sl if x[1] == 'spend' and x[-1] == c) + (carry[2 + c] - OFF if carry else 0) for c in (0, 1)]
        ks = [g.choice(kinds) for _ in range(1, om)]; outs = []
        if 'open' in ks: j = ks.index('open'); ks = ['open' if x == j else 'pad' if y in ('pay', 'open') else y for x, y in enumerate(ks)]
        if bal[1] and not more: ks[-1] = 'rest'
        for j, kd in enumerate(ks, 1):
            body = R(64 + EK)
            if kd == 'pay': v = g.randrange(1, 1 << 30); bal[0] -= v; outs.append(('out', 'pay', body, seal(tok_key(seed, an), f(a, 'pol'), H2('G', body) + R(32) + body[:32] + bytes(8)) if g.random() < .8 else (g.randrange(e), R(8), g.randrange(1, 32)), g.randrange(16), g.randrange(99), 0, v, R(16), 0))
            elif kd == 'own': v = g.randrange(DUST, 1 << 30); bal[0] -= v; outs.append(('out', 'own', R(8), 0, v, 0))
            elif kd == 'rest': outs.append(('out', 'own', R(8), astar, bal[1], 1)); bal[1] = 0
            elif kd == 'open': outs.append(('out', 'open', body, g.randrange(4), g.choice((None, R(120)))))
            elif kd == 'box': outs.append(('out', 'box', R(64)))
            else: outs.append(('out', 'ck' if j < sg and sl[j][1] == 'ck' else 'pad'))
        pb = g.randrange(-9999, 9999); lout = (OFF + g.randrange(-9999, 9999), OFF + bal[1]) if more else None; t0 = R(8)
        outs.insert(0, ('out', 'own', t0, 0, bal[0] - pb - (lout[0] - OFF if lout else 0), 0))
        parts.append(dict(hd=('part', an, sg, om, pb, g.randrange(1, 9), g.randrange(9), cls, g.randrange(16) | g.choice((0, 0, 0, 16, 32)), astar, carry and (carry[0],) + carry[2:], lout), slots=sl, outs=outs, texts=[R(CLASSES[cls] - 16) for _ in ks] if cls else []))
        carry = (H2('salt', H2('kp', tree(a, 'log', e), t0)), astar) + lout if lout else None
    m = len(layout); ix = lambda: g.choice([x for lo, _ in ranges for x in (lo, m + lo)] + [2 * m] * (mine < 1)); sc = lambda: script(seed, g.randrange(SMALL)) if g.random() < mine else R(32)
    return dict(branch=1, e=e, ranges=ranges, accts=accts, parts=parts, xin=[('xin', R(36), g.randrange(1 << 40), sc(), ix()) for _ in range(ni)], xout=[('xout', g.randrange(1 << 30), sc(), ix()) for _ in range(no)])

def same(seed, q):
    d = Device(seed); a, b = d.run(items(q)), whole(seed, q); assert sorted(map(repr, a[0])) == sorted(map(repr, b[0])) and a[0][-1][0] == 'approve' and a[1:] == b[1:]; return d

def refuses(run):
    try: run(); return False
    except Refuse: return True

if __name__ == '__main__':
    g = random.Random(1); seed = g.randbytes(32); ALL = [(a, b) for a in (2, 4, 8) for b in (2, 4, 8, 32)]; K = ('pay', 'own', 'pad', 'open', 'box'); refused = 0
    for _ in range(300):
        lay = []
        for r in range(g.randrange(1, 5)): lay += [None] * g.randrange(3) + [r] * g.randrange(1, 4)
        q = request(seed, g, lay + [None] * g.randrange(2), max(x or 0 for x in lay) + g.randrange(1, 4), ALL, g.randrange(3), K, g.randrange(6), g.randrange(6), (0, 7, 8)); same(seed, q)
        for bad in (dict(q, accts=q['accts'] + q['accts'][:1]), dict(q, ranges=q['ranges'] + q['ranges'][:1]), dict(q, ranges=[(0, len(q['parts']))] + q['ranges'][1:])):
            assert refuses(lambda: Device(seed).run(items(bad))) and refuses(lambda: whole(seed, bad))
        p = g.choice([p for p in q['parts'] if 'hd' in p]); w = g.choice(('hd', 'slots', 'outs'))      # change one number
        l, n = (p, w) if w == 'hd' else (p[w], g.randrange(len(p[w]))); c = [j for j, x in enumerate(l[n]) if type(x) is int and (w != 'hd' or j in (4, 5, 6, 8, 9))]
        if c: j = g.choice(c); l[n] = l[n][:j] + (l[n][j] + 1,) + l[n][j + 1:]
        r = [refuses(lambda: Device(seed).run(items(q))), refuses(lambda: whole(seed, q))]; assert r[0] == r[1]; refused += r[0]
        if not r[0]: same(seed, q)
    h = random.Random(2); q = next(q for _ in range(99) for q in [request(seed, h, [None, 0, None], 1, [(2, 2)], 0, ('pay',), 0, 0)] if all(q['parts'][1]['hd'][10:])); same(seed, q)
    *hd, astar, lin, lout = q['parts'][1]['hd']; lin, lout = (lin[0], lin[1] + 2 * OFF, lin[2]), (lout[0] + 2 * OFF, lout[1])      # balanced, with carries above 2^63
    q['parts'][1]['hd'] = (*hd, astar, lin, lout); q['parts'][0]['link'] = H('lk', lin[0], astar, *lin[1:]); assert refuses(lambda: Device(seed).run(items(q))) and refuses(lambda: whole(seed, q))
    q = request(seed, h, [0], 1, [(2, 2)], 0, ('pay',), 0, 0); same(seed, q); q['xin'] = [('xin', h.randbytes(36), 1 << 50, script(seed, 0), 0) for _ in range(1 << 14)]
    assert refuses(lambda: Device(seed).run(items(q))) and refuses(lambda: whole(seed, q))      # own transparent inputs that add up to 2^64
    print('300 random requests: the same pages, sighash, messages, signature digests and tokens in one reading')
    print('each with a second blob for one policy, a repeated range, or a range past the last part: both refuse')
    print(f'each with one number changed: both refuse {refused}, and agree on the other {300 - refused}')
    print('bytes of RAM: kept between items, largest item, handshake, scratch, total for the review; kept for signing plus the signer')
    for name, args in (('a (2,2) payment, one account', ([0], 1, [(2, 2)], 0, ('pay',), 0, 0)),
                       ('an (8,32) part, 30 or 31 payees, 528-byte memos', ([0], 1, [(8, 32)], 2, ('pay',), 0, 0)),
                       ('64 such parts among 1,024, 8 accounts, 64 own transparent inputs', (([None] * 240 + [0] * 16 + [None] * 240 + [1] * 16 + [None] * 240 + [2] * 16 + [None] * 240 + [3] * 16), 8, [(8, 32)], 2, ('pay',), 64, 64, (7,), 1))):
        d = max((same(seed, request(seed, g, *args)) for _ in range(3)), key=lambda d: d.peak); hs = HANDSHAKE
        print(f'{name}: {d.peak}, {d.item}, {hs}, {SCRATCH}, {d.peak + d.item + hs + SCRATCH}; {d.ram() + SIGNER}')
