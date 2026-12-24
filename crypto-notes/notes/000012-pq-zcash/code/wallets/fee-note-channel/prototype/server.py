# server.py: Index, and a server with ideal private reads that may lie
from wallet import *
def hdb(t, ch): m = t['memo']; return struct.pack(HF, t['n'], t['vbal'], t.get('br', K.P.branch), t.get('till', 0), N(t['coin']), t.get('pub', Z), len(m) // 32) + t['A'][-1] + K.mproof(K.tree('ta', t['A']), {len(t['A']) - 1}) + b''.join(m[256 * i:256 * i + 256] for i in sorted(ch)) + (K.mproof(K.chunks(m), ch) if m else b'')
def item(t, e0): m = t['memo']; k = front(m, len(m)); x = K.enc(dict(t, memo=m[:256 * len(k)])); return struct.pack('<HIH', len(m) // 32, e0, len(x) % 65536) + x + (K.mproof(K.chunks(m), k) if m else b'')
def rows(ht, txs, lv, s0, e0, h0, solo=False):      # S rows, ent rows with their list rows, heads of wide bundles, (place, wide) a body
    S, En, Hd, pl = [], [], [], []; a = 0; pa = lambda ix: K.mproof(lv, ix) if max(ix) < len(lv[0]) else b''; G = [geo(t['memo'], len(t['memo']), t['n']) or (0, 0, 0) for t in txs]; E0 = np.cumsum([e0] + [g[2] for g in G]).tolist()
    while a < len(txs):
        t = txs[a]; x = item(t, E0[a])
        if not solo and a % 2 == 0 and a + 1 < min(len(txs), len(lv[0])) and len(r := rh(ht, a, 2) + x + item(txs[a + 1], E0[a + 1]) + pa({a, a + 1})) <= RW: pl += [(s0 + len(S), 0)] * 2; S.append(r); a += 2; continue
        r = [rh(ht, a, 1) + x + pa({a})]; wide = len(r[0]) > RW or has('wide') and t['n'] > 4
        if wide:
            c = K.cells(t); tx = K.msg(t); r = [rh(ht, a, 3) + struct.pack('<HHIIQ32s32s', j, t['n'], h0 + len(Hd), t['x'], t['fee'], t['cmF'], tx) + b''.join(sum(t['pairs'][4 * j:4 * j + 4], ())) + K.mproof(c, {j}) + pa({a}) for j in range(len(c[0]))]
            Hd.append(num(E0[a], 4) + hdb(t, front(t['memo'], len(t['memo'])))); assert len(Hd[-1]) <= RW
        pl.append((s0 + len(S), int(wide))); S += r; a += 1
    for a, (t, g) in enumerate(zip(txs, G)):
        for r in range(1, g[2] + 1): x = rh(ht, a, 0) + struct.pack('<HIBIQ32s32s', r, *pl[a], t['x'], t['fee'], t['cmF'], K.cells(t)[-1][0]) + hdb(t, span(g, r)) + pa({a}); assert len(x) <= 3 * RW; En.append((x, c8(nn(t['A'][-1], r)), t['memo'][64 + g[0] + (r - 1) * g[1]:][:8], t))
    return S, En, Hd, pl
words = lambda t, m, p: [(q[m - t['x']], p[0] + p[1] * (i // 4)) for i, q in enumerate(t['pairs']) if 0 <= m - t['x'] < 2]
lead = lambda t, m: c8(t['pairs'][0][m - t['x']]) if t['n'] >= 3 and 0 <= m - t['x'] < 2 else b''
cols = lambda ta: [ta[i::8] for i in range(8)]
class Srv:      # drop (A's), add (bodies shown in the tip block), fake (list rows), spoil (words: rows of their bundles, and their looks), at (a height: spoil rows there only), only (a table), shift, fail, D, below (drop spares the tip block), swap (coins: true rows of near places)
    def __init__(s, tip, drop=(), add=(), fake=(), spoil=(), at=None, only=None, shift=0, fail=None, D=None, solo=False, below=False, swap=None):
        s.below, s.swap = below, swap; s.line, s.drop, s.add, s.fake, s.spoil, s.at, s.only, s.shift, s.fail, s.Dz, s.solo, s.M, s.r = tip.line, set(drop), list(add), list(fake), set(spoil), at, only, shift, fail, D, solo, {}, 0
    def tab(s, m):
        if m not in s.M:
            S, En, Hd, lk, wl = [], [], [], {}, {}; on = lambda x: s.only in (None, x)
            for h in range(m * K.P.E, min(len(s.line), (m + 1) * K.P.E)):
                b = s.line[h]; last = h == len(s.line) - 1; ts = b.txs + s.add * last; key = (len(S), len(En), len(Hd), s.solo, Q.mu, len(ts)); c = b.__dict__.setdefault('rc', {}) if len(ts) == len(b.txs) else {}
                if key not in c: c[key] = rows(h, ts, b.lv if b.txs else [[]], *key[:4])
                x, y, z, pl = c[key]; bad = lambda t: not s.solo and s.spoil & set(sum(t['pairs'], ())) and s.at in (None, h); w = wl.setdefault(h // Q.g, [len(En), b'', b'', len(S), []]); w[4] += [b''] * len(x); S += x; Hd += z
                for r, nu, ta, t in y + [(b'', *f, None) for f in s.fake * last]:
                    out = t and t['A'][-1] in s.drop and not (s.below and last); En.append(b'' if out and on('ent') or t and bad(t) and on('ent') else r); w[1] += bytes(8) if out and on('lst') else nu; w[2] += ta
                for t, p in zip(ts, pl):
                    out = t['A'][-1] in s.drop and not (s.below and last)
                    for z in words(t, m, p) * (not (out and on('look'))): lk.setdefault(*z)
                    w[4][p[0] - w[3]] += lead(t, m) * (not (out and on('lst')))
                    if (out or bad(t)) and on('row'): S[p[0]] = b''
            s.M[m] = S, En, Hd, lk, wl
        return s.M[m]
    win = lambda s, w: s.tab(ep(w * Q.g))[4][w]
    prt = lambda s, w: (s.win(w)[3], bytes(len(x) // 8 for x in s.win(w)[4]), b''.join(s.win(w)[4]))
    def one(s, q):
        if q[0] == 'prt': return list(map(s.prt, q[1]))
        if q[0] == 'hdr': return [b.head + (b.hash,) for b in s.line]
        if q[0] in ('D', 'digs'): d = [ldig(s.win(w)[1], cols(s.win(w)[2]), Z, pdig(s.prt(w)) * Q.clear) for w in range(q[1])]; return d if q[0] == 'digs' else s.Dz or chain(d)
        if q[0] == 'lst': return [(x[0], x[1], cols(x[2])[:q[2]], ldig(None, cols(x[2])[q[2]:]), pdig(s.prt(w)) * Q.clear) for w in q[1] for x in [s.win(w)]]
        sp = lambda g: g in s.spoil and s.at is None and s.only in (None, q[0])
        if q[0] == 'file': return [None if sp(g) else (q[1], g) in s.line[min(len(s.line) - 1, (q[1] + 1) * K.P.E - 1)].S for g in q[2]]
        t = s.tab(q[1]); sh = s.shift * (s.only in (None, q[0]))
        if q[0] == 'look': return [-1 if sp(g) or g not in t[3] else t[3][g] + sh for g in q[2]]
        t = t[dict(row=0, ent=1, hd=2, run=0)[q[0]]]; return [t[(p + sh + (s.swap.choice([0, 0, 0, 1, -1, 2, -2]) if s.swap and s.only in (None, q[0]) else 0)) % len(t)] if t else None for p in q[2]]
    def ask(s, qs):
        s.r += 1
        if s.fail is not None and s.r > s.fail: raise Fail('down')
        return [s.one(q) for q in qs]
def run(gen, srv, tr=None):
    a = None
    try:
        while True:
            q = gen.send(a); a = srv.ask(q)
            if tr is not None: tr.append([x[:2] + x[3:] if len(x) > 3 else x for x in q])
    except StopIteration as e: return e.value
