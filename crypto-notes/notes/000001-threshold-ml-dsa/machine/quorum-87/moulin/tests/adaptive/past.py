"""past.py OUT: adaptive corruptions after the fact open what clones sent in past sessions, exactly from the count on."""
from corrupt import *
out = sys.argv[1]
def side(W, d, N, n, bend, run, cases, read, name):
    """all parties are cloned for one changed reply to round n; a case takes the messages of some clones and replays the corrupted parties after the run"""
    rec = {}
    def t(r, m, rep):
        if rep is None and r == n + 1: rec['line'] = opened(dict(enumerate(m)), thOf(W.procs[0]), N)
        if rep is not None: rec[r] = list(rep)
        if rep is not None and r == n:
            rec['bent'] = bend(rep); rec['side'] = {}
            for i in {i for c, _ in cases for i in c}: c = W.procs[i].copy(); rec['side'][i] = c.call('step', rec['bent'][i])[0]; rec['th'] = thOf(c)
    fp = run(t); late = {}
    for i in {i for _, F in cases for i in F}: late[i] = W.replay((d, i), W.sk[d, i], W.acts[d, i], lambda a: a[0] == 'call' and a[3] == rec[n][i])[0][-1].call('step', rec['bent'][i])[0]
    for c, F in cases:
        m = {i: rec['side'][i] for i in c}; before = opened(m, rec['th'], N); o = opened(m | {i: late[i] for i in F}, rec['th'], N); s = '%s, cloned %s, later corruptions %s: ' % (name, c, F)
        if len(set(c + F)) == N: x = len(o) == N and read(rec, o); say(s + 'shut before, key found, forgery accepted', not before and x and forge(fp[64:2656], x))
        else: say(s + 'nothing of an uncorrupted party opens', not before and set(o) <= set(F) and all(m.values()))
def keygen(T, f, N, cases):
    W = Late(out, b'late%d' % N); W.committee(1, T, f, N, N)
    def bend(rep):
        n = struct.unpack('<I', rep[0][:4])[0]; v = dec(rep[0][8:], n)
        for j in [j for j in range(6500) if v[j] == 0][:1]: v[j] = 1
        return [x[:8] + enc(v) + x[8 + lenP(n):] for x in rep]
    def run(t):
        while not isinstance(fp := W.keygen(1, t), bytes): pass
        W.t = np.array([int.from_bytes(fp[2656 + 3 * u:2659 + 3 * u], 'little') for u in range(2048)]); W.rho = fp[64:96]; return fp
    def read(rec, o):
        a, c = ({i: dec(x[i], 3840) for i in x} for x in (rec['line'], o)); df = np.cumsum([0] + [cen(sum(c[i][n] - a[i][n] for i in range(2 * f + 1)) % P) for n in range(3839)])
        return next((list(s0 + df) for s0 in range(-2, 3) if (fips.img(W.rho, s0 + df) == W.t).all()), None)
    side(W, 1, N, 4, bend, run, cases, read, 'key generation, f %d N %d b %d' % (f, N, N))
def vec(x, o): p, q = struct.unpack('<II', x[o:o + 8]); return o + 8 + lenP(p) + 3 * q
def ents(x, o):
    r = {}; n = struct.unpack('<H', x[o:o + 2])[0]; o += 2
    for _ in range(n): e = vec(x, o + 1); r[x[o]] = x[o + 1:e]; o = e
    return r, o
def batch():
    W = Late(out, b'batch'); W.committee(1, 2, 1, 3, 3); fp = W.keygen(1); om = 14924693152
    def bend(rep):      # coefficient 0 of polynomial a of nonce a gains 1, a < 15
        r = []
        for j, x in enumerate(rep):
            v0 = ents(x, vec(x, 0))[1] + 1; o = vec(x, ents(x, ents(x, ents(x, v0)[1])[1])[1]); n = struct.unpack('<I', x[o:o + 4])[0]; v = dec(x[o + 8:], n); us = [u for u in range(122880) if (j - u) % 3 >= 1]
            for a in range(15):
                u = 256 * 16 * a
                if u in us[:n] and n == len(us): k = us.index(u); v[k] = (v[k] + at({0: [1], u % 3 + 1: [0]}, j + 1)[0]) % P
            x = x[:o + 8] + enc(v) + x[o + 8 + lenP(n):-192]; r.append((x, cs(85, b'\100' + x[-64:] + x[v0:-64], 64)))
        return [x + b''.join(h for _, h in r) for x, _ in r]
    def read(rec, o):
        a, c = ({i: dec(x[i], 648 * 15) for i in x} for x in (rec['line'], o)); D = [sum(c[i][n] - a[i][n] for i in range(3)) % P for n in range(648 * 15)]; w = [pow(om, k, P) for k in range(648)]
        sh = [sum(D[648 * i + k] * w[k * m % 648] for k in range(648)) * pow(648, -1, P) % P for i in range(15) for m in range(256)]
        e = {j + 1: dec(y[8:], 1920) for j, y in ents(rec[20][0], vec(rec[20][0], 0))[0].items()}; c0, c1 = at(e, 0), at(e, 1)
        s = [cen((sh[n] + (c0[n // 2] if n % 2 == 0 else c1[n // 2] - c0[n // 2])) % P) for n in range(3840)]; return max(map(abs, s)) <= 2 and s
    side(W, 1, 3, 6, bend, lambda t: W.batch(1, fp, [0, 1, 2], 1, 3, t) and fp, [([0, 1], [2]), ([0], [2]), ([0, 1], [1])], read, 'batch, f 1 w 3 b 3')
def phases():
    """w = 5, t = 4, 2t - w = 3. Each nonce is signed on one request; a second request on it waits at clones and one other holder"""
    W = Late(out, b'phases'); W.committee(1, 3, 1, 5, 3); fp = W.keygen(1); B = Batch(W, 1, fp, W.batch(1, fp, [0, 1, 2, 3, 4], 2, 5))
    def chal(x, F):
        i = next(j for j in x.P if j != F); pub = bytes(x.P[i].store[0][17408:108800]); a = np.frombuffer(pub, np.uint8); ok = np.isin(a, (0, 1, 255))
        c = next(pub[o:o + 512] for o in range(0, len(pub) - 512, 8) if a[o:o + 256].any() and ok[o:o + 512].all() and cs(74, B.key(F, i) + x.th3 + bytes([F, i, 16, 2]) + pub[o:o + 512] + struct.pack('<II', 2, 0) + enc(x.e[2][F]), 32) == x.tag[2][F, i])
        return np.frombuffer(c, np.int8)[256 * x.chal:][:256].astype(np.int64)
    again = {F: W.replay((1, F), W.sk[1, F], W.acts[1, F])[0][-1] for F in (2, 1)}
    for X, F in (([0, 1], 2), ([0], 2), ([0, 1], 1)):
        one = B.fresh(); two = B.fresh(X) | {4: one[4]}; U = [0, 1, 2, 4]; n = 16 if len({F, *X}) == 3 else 3
        wait = [Phase(B, dict(two), b'\0\0o', (a,), a, U) for a in range(n)]; [x.begin() for x in wait]
        done = [Phase(B, {j: one[j] for j in (0, 1, 2, 3)}, b'\0\0m', (a,), a, [0, 1, 2, 3]).whole(False) for a in range(n)]
        before = any(x.unseal() for x in wait); p = lite(again[F]); s = None; name = 'phases, f 1 w 5 b 3, cloned %s, later corruption %d: ' % (X, F)
        for x, y in zip(wait, done):
            x.P = one | x.P | {F: p}; x.begin([j for j in x.P if j == F or j not in x.m1]); x.forge(F)
            if len(x.unseal()) > 1 and x.one(): x.two(); x.rows()
            if x.chal in (0, 1) and y.chal in (0, 1) and s is None:
                z = [np.array(at({l + 1: u.z[l] for l in list(u.z)[:2]}, 0, Q)) for u in (x, y)]; c = fips.ntt(chal(x, F) - chal(y, F))
                s = fips.centred(fips.intt(fips.ntt((z[0] - z[1]).reshape(7, 256)) * np.array([pow(int(v), Q - 2, Q) for v in c]) % Q).reshape(-1), Q)
        if n == 16: say(name + 'shut before, two responses on one nonce, key found, forgery accepted', not before and s is not None and forge(fp[64:2656], s))
        else: say(name + 'no second launch', not before and not any(set(x.sum) - {F} for x in wait) and all(y.sum for y in done))
keygen(2, 1, 3, [([0, 1], [2]), ([0], [2])]); keygen(3, 2, 5, [([0, 1, 2], [3, 4]), ([0, 1], [3, 4]), ([0, 1, 2], [1, 4])]); batch(); phases(); end()
