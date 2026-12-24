"""python3 run_day.py RATE: syncs on synthetic traffic with real private reads. Bytes go to standard output and times to standard error.
Part 1 runs one session of each stateless wallet, with its own payment, a first receipt and a later receipt planted in the traffic.
Part 2 makes every pass of the days of wallets.py on tables of full size, and adds up the bytes on the wire."""
import bisect, ctypes as C, os, random, sys
import numpy as np
from blake3 import blake3
from Crypto.Cipher import AES
import wallets as W
from tables import *
from real_reads import Long, Short, HERE, clock
rate = float(sys.argv[1]); rnd = random.Random(1); rng = np.random.default_rng(1); U = rnd.randbytes; places = random.Random(2)
H = lambda *x: blake3(b''.join(x)).digest(); I = lambda b: int.from_bytes(b, 'big'); B = lambda n, k: int(n).to_bytes(k, 'big')
pad = lambda data, R, w, m: data + rng.bytes(max(m, -(-len(data) // (R * w))) * R * w - len(data))   # random blocks, so that a scan does not fit in the cache
ids = iter(range(60))


def merkle(lv):   # binary, the last node repeated
    t = [lv]
    while len(t[-1]) > 1: x = t[-1]; t.append([H(x[i], x[min(i + 1, len(x) - 1)]) for i in range(0, len(x), 2)])
    return t
path = lambda t, i: b''.join(l[min(i >> h ^ 1, len(l) - 1)] for h, l in enumerate(t[:-1]))
def climb(x, i, p):
    for h in range(len(p) // 32): y = p[32 * h:32 * h + 32]; x = H(y, x) if i >> h & 1 else H(x, y)
    return x
def table(T, data): return Long(T.R, 0, pad(data, T.R, 1638, 8), next(ids)) if T.form == 'long' else Short(T.R, 64, pad(data, T.R, 192, 64), next(ids))
def show(t, T, fill): t.grow(max(t.m, T.blocks(fill))); return t


class Index:
    """Block 0 is real. A word gives a block, one of 24 columns and three rows, whose cells sum bytewise to its position and a mask."""
    def __init__(s, T, items):
        s.T, R = T, T.R; items = items + [(U(32), rnd.getrandbits(32)) for _ in range(int(LOAD * 24 * R) - len(items))]
        for s.salt in range(256):
            cells = np.zeros((R, 24, 8), np.uint8); cols = [[] for _ in range(24)]
            for w, p in items: c, rows, m = s.place(w); cols[c].append((rows, np.frombuffer(B(m ^ p, 8), np.uint8)))
            if all(s.solve(k, cells[:, c]) for c, k in enumerate(cols)): break
        s.t = table(T, cells.tobytes())
    def place(s, w): h = H(w, B(s.salt, 1)); n = s.T.R // 3; return h[0] * 24 >> 8, [i * n + I(h[1 + 4 * i:5 + 4 * i]) % n for i in range(3)], I(h[16:24])
    def solve(s, keys, cells):
        at = {}; order = []
        for i, (rows, _) in enumerate(keys):
            for r in rows: at.setdefault(r, set()).add(i)
        todo = [r for r, k in at.items() if len(k) == 1]
        while todo:
            r = todo.pop()
            if len(at[r]) != 1: continue
            i = at[r].pop(); order.append((i, r))
            for q in keys[i][0]:
                at[q].discard(i)
                if len(at[q]) == 1: todo.append(q)
        if len(order) < len(keys): return False
        for i, r in reversed(order): cells[r] = keys[i][1] - sum(cells[q] for q in keys[i][0] if q != r)
        return True
    def look(s, words):   # a position or None
        q = [s.place(w) for w in words]; out = s.t.read([(I(w[:8]) * s.t.nb >> 64, x[1]) for w, x in zip(words, q)])[0]
        v = [I(e[8 * c:8 * c + 8]) ^ m for e, (c, _, m) in zip(out, q)]; return [x if x < 2 ** 32 else None for x in v]
low = lambda: bytes(3) + U(29)   # a word that falls in block 0


class Bundles:
    """Blocks of random bundles, two to a record if they fit, with a path to the block's root. A first payment's bundle holds the hash of its ciphertext."""
    def __init__(s, L, later, first):
        n = int(BLOCK * rate); s.roots, s.body, s.rec, recs, cts = [], [], [], [], []
        while len(recs) < 2 * L.bundles.R:
            x = [U(first if rnd.random() < L.s else later) for _ in range(n)]
            for i, b in enumerate(x):
                if len(b) == first: c = U(1568); x[i] = H(c) + b[32:]; cts.append((c, len(s.body) + i))
            t = merkle([H(b) for b in x]); i = 0
            while i < n:
                p = path(t, i); two = i % 2 == 0 and i + 1 < n and len(x[i]) + len(x[i + 1]) + len(p) - 16 <= 1638
                y = x[i:i + 1 + two]; s.rec += [len(recs)] * len(y)
                recs.append((B(len(s.roots), 4) + B(i, 4) + B(len(y[0]), 2) + B(len(y[1]) if two else 0, 2) + B(len(p) // 32 - two, 4) + b''.join(y) + p[32 * two:]).ljust(1638, b'\0')); i += len(y)
            s.roots.append(t[-1][0]); s.body += x
        print('records per payment %.3f (model %.3f)' % (len(recs) / len(s.body), records(rate, L.s, later, first)))
        s.firsts = [j for _, j in cts]; s.t = table(L.bundles, b''.join(recs)); s.c = table(L.cts, b''.join((c + B(s.rec[j], 5)).ljust(1638, b'\0') for c, j in cts))
    def get(s, recs):
        out = []
        for r in s.t.read(recs)[0]:
            h, i, a, b, d = I(r[:4]), I(r[4:8]), I(r[8:10]), I(r[10:12]), I(r[12:16]); y = [r[16:16 + a]] + [r[16 + a:16 + a + b]] * (b > 0)
            assert climb(H(H(y[0]), H(y[1])) if b else H(y[0]), i >> (b > 0), r[16 + a + b:16 + a + b + 32 * d]) == s.roots[h]; out.append(y)
        return out
    def first(s, k): r = s.c.read([k])[0][0]; y = s.get([I(r[1568:1573])] * 2); return any(b[:32] == H(r[:1568]) for b in y[0])   # ciphertext, bundle, pair


class RealTree:
    """The first node of height 9 is real: 4^9 leaves of four words, neighbours sharing one."""
    def __init__(s, T):
        s.T = T; n = 3 * 4 ** 9 + 1; s.top = int(2 ** 256 * min(1, n / T.words)); a = np.sort(rng.integers(0, s.top >> 192, n, dtype=np.uint64)); tail = rng.bytes(24 * n)
        w = [B(x, 8) + tail[24 * i:24 * i + 24] for i, x in enumerate(a.tolist())]; s.lo, s.hi = w[0], w[-1]; lv = [[H(*w[i:i + 4]) for i in range(0, n - 1, 3)]]
        while len(lv[-1]) > 1: lv.append([H(*lv[-1][i:i + 4]) for i in range(0, len(lv[-1]), 4)])
        s.root = lv[9][0]; rows = [b''.join(w[24 * r:24 * r + 25] + lv[1][(2 * r ^ 2):(2 * r ^ 2) + 2] + [lv[h][(r >> 2 * h - 3) ^ j] for h in range(2, 9) for j in (1, 2, 3)]).ljust(1638, b'\0') for r in range(4 ** 9 // 8)]
        s.rows = table(T.rows, b''.join(rows)); s.clear = [I(w[24 * r][:5]) for r in range(len(rows))]; s.nbk = ceil(T.router.rows); ent = {}
        for r in range(len(rows)): k, f = s.bucket(w[24 * r]); ent.setdefault(k, [r, []])[1].append(f)
        e, nxt = [], 0
        for k in range(max(ent) + 1): r, f = ent.get(k, [nxt, []]); assert len(f) <= 37; nxt = r + len(f); e.append((B(r, 4) + B(len(f), 3) + b''.join(B(x, 5) for x in f)).ljust(192, b'\0'))
        s.router = table(T.router, b''.join(e))
    def bucket(s, w): x = I(w) * s.nbk; return x >> 256, x >> 216 & 2 ** 40 - 1
    def word(s): return B(rnd.randrange(I(s.lo) + 1, I(s.hi)), 32)
    def absent(s, words):
        if len(s.T.passes(len(words))) == 3:
            q = [s.bucket(w) for w in words]; e = s.router.read([divmod(k, s.T.router.R)[:1] + ([k % s.T.router.R],) for k, _ in q])[0]
            at = [I(x[:4]) + bisect.bisect([I(x[7 + 5 * i:12 + 5 * i]) for i in range(I(x[4:7]))], f) - 1 for x, (_, f) in zip(e, q)]
        else: at = [bisect.bisect(s.clear, I(w[:5])) - 1 for w in words]
        ok = 0
        for w, r, x in zip(words, at, s.rows.read(at)[0]):
            k = [x[32 * i:32 * i + 32] for i in range(48)]; lf = [H(*k[3 * i:3 * i + 4]) for i in range(8)]; a = [H(*lf[:4]), H(*lf[4:])]; y = H(*(k[25:27] + a if r & 1 else a + k[25:27]))
            for h in range(2, 9): p = r >> 2 * h - 3 & 3; c = {p: y, **{p ^ j: k[20 + 3 * h + j] for j in (1, 2, 3)}}; y = H(c[0], c[1], c[2], c[3])
            ok += y == s.root and k[0] < w < k[24] and w not in k[:25]
        return ok


class World:
    def __init__(s, L, later, first):
        s.L, s.b = L, Bundles(L, W.body(later, 64), W.cut(first)); s.mine = rnd.randrange(len(s.b.body)); s.spent = [low(), low()]
        s.i, s.tree = Index(L.index, [(w, s.b.rec[s.mine]) for w in s.spent]), RealTree(L.tree); print('index: salt', s.i.salt)
        s.real = {L.index: s.i.t, L.bundles: s.b.t, L.cts: s.b.c, L.tree.rows: s.tree.rows, L.tree.router: s.tree.router}
    def fixed(s, trees):   # the part of a session that all wallets share
        for T in (s.L.index, s.L.bundles, s.L.cts): show(s.real[T], T, W.FILLS[0])
        for T in (s.L.tree.rows, s.L.tree.router): show(s.real[T], T, 1)
        hit = [p for p in s.i.look(s.spent + [U(32) for _ in range(14)]) if p is not None]; y = s.b.get(hit + hit[:1]); more = s.i.look([U(32), U(32)])
        print('own spend: %d hits, bundle found %s, new notes unspent %s; absence proofs %d of %d' % (len(hit), s.b.body[s.mine] in y[0], more == [None, None], s.tree.absent([s.tree.word() for _ in range(trees)]), trees))


def rice(v, width):   # sorted values: gaps, with quotients in unary and remainders in k bits, as two strings
    g = np.diff(v, prepend=np.uint64(0)); k = min(range(max(0, width - int(log2(len(v))) - 3), width + 1)[:5], key=lambda k: len(v) * k + int((g >> np.uint64(k)).sum()))
    q = (g >> np.uint64(k)).astype(np.int64); u = np.ones(int(q.sum()) + len(v), np.uint8); u[np.cumsum(q + 1) - 1] = 0
    r = np.unpackbits((g & np.uint64(2 ** k - 1)).astype('>u8').view(np.uint8).reshape(-1, 8), axis=1)[:, 64 - k:]
    return k, len(v), np.packbits(u).tobytes(), np.packbits(r).tobytes()
def unrice(k, n, u, r):
    q = np.diff(np.flatnonzero(np.unpackbits(np.frombuffer(u, np.uint8)) == 0)[:n], prepend=-1) - 1; x = np.zeros((n, 64), np.uint8); x[:, 64 - k:] = np.unpackbits(np.frombuffer(r, np.uint8))[:n * k].reshape(n, k)
    return np.cumsum((q.astype(np.uint64) << np.uint64(k)) + np.packbits(x, axis=1).view('>u8')[:, 0].astype(np.uint64))
def mix(x): x = (x ^ x >> np.uint64(30)) * np.uint64(0xbf58476d1ce4e5b9); x = (x ^ x >> np.uint64(27)) * np.uint64(0x94d049bb133111eb); return x ^ x >> np.uint64(31)   # SplitMix64, for the keyed hash of labels


def two_action(w, sessions=4):
    """Coded lists over aligned windows, trials of labels and slots, and padded reads of pointers with paths to each list's root."""
    x, T = W.two_action.lists, W.two_action.ptr; span = DAY // 3; size = [0, 0]; u64 = np.uint64; top = lambda h, b: I(h[:8]) >> 64 - b
    for ses in range(sessions):
        L = []; recs = []
        for win in W.tile(rnd.randrange(EPOCH), span, W.fam(2, 1)):
            for share in (1 - W.STALE, W.STALE):
                for kind, n, b in ((0, x['no'], x['wo']), (1, x['ns'], x['ws'])):
                    m = rng.poisson(n * share * win / span); L.append(dict(kind=kind, old=share < .5, salt=U(16), v=[rng.integers(0, 2 ** min(b, 64), m, dtype=u64, endpoint=False) if b < 64 else rng.integers(0, 2 ** 64 - 1, m, dtype=u64)], b=min(b, 64), more=max(0, b - 64), true={}))
        names = [B(c, 2) + B(i, 1) for c in range(30) for i in range(1, 8)]; key = u64(rnd.getrandbits(64)); tb = lambda l: l['b'] - 27 - x['check']
        a = max((l for l in L if l['kind']), key=lambda l: len(l['v'][0])); h = H(a['salt'], names[2]); a['true'][top(h, a['b'])] = h[8:16] + B(w.b.rec[7], 5)
        o = max((l for l in L if not l['kind']), key=lambda l: len(l['v'][0])); r, d = rnd.getrandbits(27), rnd.randrange(128); ck = lambda r, d: mix(key + (r << u64(7)) + u64(d)) >> u64(64 - x['check'])
        h = H(o['salt'], B(r, 4), B(d, 1)); o['true'][(r << x['check'] | int(ck(np.array([r], u64), d)[0])) << tb(o) | top(h, tb(o))] = h[8:16] + B(3, 5)
        for l in L:
            v = np.sort(np.concatenate(l['v'] + [np.array(list(l['true']), u64)])); l['first'] = len(recs)
            if not len(v): l['v'] = v; continue
            c = rice(v, l['b']); size[l['kind']] += len(c[2]) + len(c[3]) + 6 + (len(v) * l['more'] + 7) // 8; l['v'] = unrice(*c); assert (l['v'] == v).all()
            if ses: continue
            p = bytearray(rng.bytes(13 * len(v)))
            for t, y in l['true'].items(): i = int(np.searchsorted(v, u64(t))); p[13 * i:13 * i + 13] = y
            ch = [bytes(p[i:i + 1300]).ljust(1300, b'\0') for i in range(0, len(p), 1300)]; t = merkle([H(y) for y in ch]); l['t'] = t; recs += [(y + path(t, i)[:320]).ljust(1638, b'\0') for i, y in enumerate(ch)]
        need = [[], []]
        for l in L:
            v = l['v']
            if l['kind']: cand = [(top(h, l['b']), h) for h in (H(l['salt'], bytes([l['old']]) * l['old'], n) for n in names)]
            else:
                rr, cc = v >> u64(l['b'] - 27), v >> u64(tb(l)) & u64(2 ** x['check'] - 1); cand = []
                for d in range(128):
                    for i in np.flatnonzero(ck(rr, d) == cc): h = H(l['salt'], B(rr[i], 4), B(d, 1)); cand.append((int(v[i]) >> tb(l) << tb(l) | top(h, tb(l)), h))
            for t, h in cand: i = int(np.searchsorted(v, u64(t))); need[l['kind']] += [(l, i, h)] * bool(i < len(v) and v[i] == t)
        print('matches %d and %d, padded to %d and %d' % (len(need[0]), len(need[1]), x['ko'], x['ks']))
        if ses: continue
        t = w.real[T] = show(table(T, b''.join(recs)), T, W.FILLS[0]); q = need[0] + need[1]; at = [l['first'] + i // 100 for l, i, _ in q]; hits = []
        for (l, i, h), y in zip(q, t.read(at + [rnd.randrange(len(recs)) for _ in range(x['ko'] + x['ks'] - len(q))])[0]):
            d = min(10, len(l['t']) - 1); assert climb(H(y[:1300]), i // 100, y[1300:1300 + 32 * d]) == l['t'][d][i // 100 >> d]
            e = y[13 * (i % 100):13 * (i % 100) + 13]; hits += [(l['kind'], I(e[8:]))] * (e[:8] == h[8:16])
        print('opening found', [w.b.first(p) for k, p in hits if not k], 'later payment found', [w.b.body[7] in w.b.get([p, p])[0] for k, p in hits if k])
    return {'openings': size[0] / sessions, 'steps': size[1] / sessions}


def fee_note(w):
    """The two lists in chain order: 4,097 keys are tried on the entry list, and 73 watched nullifiers on the other."""
    lib = C.CDLL(os.path.join(HERE, '../../wallets/fee-note-channel/prototype/libtrial.so')); lib.trial.restype = C.c_long
    n = int(rate * 86400 / 3); m = int(n * w.L.s); keys = U(32 * 4097); ks = C.create_string_buffer(240 * 4097); lib.expand_all(keys, 4097, ks)
    nu, tg, nf = (rng.integers(0, 2 ** 63, k, dtype=np.uint64) for k in (m, m, n)); watch = rng.integers(0, 2 ** 63, 73, dtype=np.uint64); nf[7] = watch[5]
    tg[3] = np.frombuffer(AES.new(keys[32 * 77:32 * 78], AES.MODE_ECB).encrypt(nu[3].tobytes() + bytes(8))[:8], np.uint64)[0]; o = np.zeros(64, np.int64); t = clock()
    h = lib.trial(ks, 4097, nu.tobytes(), tg.tobytes(), C.c_long(m), C.c_uint64(2 ** 64 - 1), C.c_void_p(o.ctypes.data), C.c_long(32)); at = np.flatnonzero(np.isin(nf, watch)); t = clock() - t
    print('long payment found', [w.b.first(int(o[2 * i])) for i in range(h)], 'short payment found', [w.b.body[i] in w.b.get([w.b.rec[i]] * 2)[0] for i in at])
    print('trials on the lists: %.1f s a day' % (3 * t), file=sys.stderr); return 3 * t


def meter(name, w, days, lists={}, trials=0):
    """Makes each pass at its table's fill: alone, and among 64 requests."""
    seen = {}; steps = sorted({(x[2], id(x[0]), ceil(x[1]), x[3], x[0]) for d in days.values() for _, _, s in d for x in s if isinstance(x, tuple)}, key=lambda x: x[:4])
    for fill, _, k, cover, T in steps:
        if T not in w.real: w.real[T] = table(T, b'')
        t = w.real[T]; t.grow(T.blocks(fill)); ask = lambda k: [places.randrange(T.R) if T.form == 'long' else (places.randrange(t.nb), [1, 2, 3]) for _ in range(k)]
        _, b, c, s = t.read(ask(k), cover)
        if (T, fill, cover) not in seen: seen[T, fill, cover] = t.read(ask(64), cover)[3] / 64
        seen[T, fill, cover, k] = (b / k, t.offer + t.nb * (T.form == 'index'), c / k, s / k)
    for nm, d in days.items():
        b = c = s = g = 0
        for m, part, ses in d:
            if part in lists: b += m * (lists[part] + 48 * W.ladder(DAY // 3)[0] * (part == 'openings')); continue
            offers = {}
            for x in ses:
                if not isinstance(x, tuple): b += m * x; continue
                T, k, fill, cover, *old = x; y = seen[T, fill, cover, ceil(k)]; b += m * k * y[0]; c += m * k * y[2]; s += m * k * y[3]; g += m * k * seen[T, fill, cover]
                if old != [False]: offers[T, fill] = (offers.get((T, fill), (0,))[0] + k, y[1])
            b += m * sum(min(1, k) * o for k, o in offers.values())
        print('%s %s: %.2f MB a day on the wire, %.2f computed' % (name, nm, b / 1e6, W.MB(d)), flush=True)
        print('%s %s: client %.1f s, server %.1f s alone, %.1f s among 64 requests (%.1f computed)' % (name, nm, c + trials, s, g, W.total(d)[1]), file=sys.stderr, flush=True)
    for t in w.real.values(): t.free()


print('payments per second', sys.argv[1])
d = W.two_action(rate); w = World(W.two_action.ledger, 4, 5); w.fixed(16); coded = any(p == 'pointers' for _, p, _ in d)
meter('two-action', w, {'lightly padded': d}, two_action(w) if coded else {})
L = W.Ledger(rate, .2, 5, 4); w = World(L, 5, 4); w.fixed(128); t = fee_note(w)
meter('fee note', w, {'lightly padded': W.fee_note(rate, L=L), 'padded': W.fee_note(rate, padded=True, L=L)}, trials=t)
L = W.Ledger(rate, .2, 4, 4); w = World(L, 4, 4); tags = index(L.n)
meter('baseline', w, {'tag index': W.baseline(rate, L=L, tags=tags), 'tag filter': W.baseline(rate, 'filter', L=L, tags=tags)})
