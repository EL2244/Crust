# part of units.py: the procedures of the online phase, of rounds 18 and 19, and those of the batch check
import struct
u16 = lambda *c: b''.join(struct.pack('<H', x) for x in c); w8 = lambda v: b''.join(x.to_bytes(8, 'little') for x in v); w4 = lambda v: b''.join(x.to_bytes(4, 'little') for x in v)
sh = lambda x, n=64: hashlib.shake_256(x).digest(n); six = lambda v: b''.join(x.to_bytes(5, 'little') for x in v)
def raw(name, sc_, arrs): o = D[0].ask(' '.join(['proc', name] + ['%x' % x for x in sc_] + [impl.hx(a) for a in arrs]))[-1]; return [impl.un(x) for x in o[2:]]
for p in (P, Q):
    for a in E(p): t('j_neg', [a, p], [], -a % p)
for a, b in itertools.product(V(P, 8), V(P, 8)):
    g = raw('j_wmat', [], [bytes(1024), w8([up(x, P) for x in b])])[0]; t('j_wmul', [], [a, g], None, emul(a, b, P))
    g = raw('j_tab3', [], [bytes(128), w8([up(x, P) for x in b])])[0]
    for v in (0, 1, P - 1, 2**17 - 1, 2**17, 2**33, a[3]): t('j_add3', [v], [[2**61 - 1 - x for x in a], g], None, [(2**61 - 1 - x + y*v) % P for x, y in zip(a, b)], mod=(P, 2**61 + 2*P))
for l, g in (([131071]*16, [P - 1]*16), ([0]*16, [P - 1]*16), ([R.randrange(131072) for _ in range(16)], V(P, 16)[3])): t('j_wdot', [], [l, g], sum(x*y for x, y in zip(l, g))*inv(2**22, P) % P)
for n in (1, 2, 3, 44, 2456, 4911, 5120):
    f = [1]
    for k in range(1, n): f.append(f[-1]*k % P)
    t('j_deni', [], [[0]*n, [0]*n], None, [up(inv(f[k]*f[n - 1 - k]*(-1)**(n - 1 - k) % P, P), P) for k in range(n)])
def lagE(xs, y):                                            # weights at y in E of the points xs
    n = len(xs); d = [[(y[0] - x) % P] + y[1:] for x in xs]; pre, suf = [[1] + [0]*7], [[1] + [0]*7]
    for k in range(n): pre.append(emul(pre[-1], d[k], P)); suf.append(emul(suf[-1], d[n - 1 - k], P))
    out = []
    for k in range(n):
        b = 1
        for j in range(n): b = b*(xs[k] - xs[j]) % P if j != k else b
        out += [up(x*inv(b, P), P) for x in emul(pre[k], suf[n - 1 - k], P)]
    return out
for y in V(P, 8)[2:4] + [[1] + [0]*7]:
    for n in (1, 2, 44, 87, 400): t('j_lagi', [], [[0]*(8*n), list(range(5120)), y], None, lagE(list(range(n)), y))
x = [pow(EPS, 2*j, P) for j in range(972)] + [pow(EPS, 2*j + 1, P) for j in range(972)]; y = V(P, 8)[3]
for full in (0, 1):
    n = 1943 if full else 972; o = np.asarray(num.elag(x[:n], np.array(y))); t('j_lagr', [full], [[0]*(8*n), x + [0]*3176, y], None, [up(int(v), P) for v in o.reshape(-1)])
for f in range(1, 64):
    hd = bytearray(608); hd[2], hd[3] = f % 7, f; rid, seed, salt = R.randbytes(64), R.randbytes(64), R.randbytes(64); hd[480:544] = rid; e = moulin.dither(seed, rid, salt, f % 7, f % 40, f)
    for i in (4, 5): t('j_dither', [f % 40, i], [[1]*256, seed, bytes(hd), salt], None, [int(v) % M for v in e[256*i:256*i + 256]])
key = R.randbytes(64); AK = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 9437184]
for i in range(12):
    blk = [cs(bytes([80, 11*(k + 10*(i == 11)) + i % 11, 0]) + key, 4096) for k in range(10)]
    t('j_wide', [i], [[1]*256, key], None, [sum(a*G(int.from_bytes(b[16*n:16*n + 16], 'little')) for a, b in zip(AK, blk)) % M for n in range(256)])
# items
for k in range(300):
    st = [R.choice([0, 1, 1, 1, 2]) if k % 3 else 1 for _ in range(1056)]; pub = bytes(13312) + bytes(st) + bytes(64)
    c = sorted(R.sample(R.choice([range(64), range(1024), [0, 31, 32, 63, 992, 1022, 1023]]), R.randrange(5))) + [R.choice([1023, 1024, 1044, 1055, 1056, 1280, 65535])]
    if k % 7 == 0: R.shuffle(c)
    if k % 11 == 0: c = c[:1] + c
    if k % 13 == 0: c = c + [1055]
    inp = u16(*c)[:-1 if k % 17 == 0 else None]; n = len(c) - 1
    t('j_fresh', [], [pub, inp], int(len(inp) % 2 == 0 and 1 <= n <= 3 and c == sorted(set(c)) and c[-2] < 1024 <= c[-1] < 1056 and all(st[x] == 1 for x in c) and len({x % 32 for x in c[:-1]}) == n))
for c_ in (80, 0, 2, 3, 71, 72, 73, 75, 79, 40):
    fl = [0]*80
    for i in R.sample(range(80), c_): fl[i] = 1
    pub = bytearray(104800); pub[104704:104784] = bytes(fl); pub[104784] = 1; e = bytearray(pub); v = [i for i in range(80) if fl[i]]; n = min(24, len(v)//3)
    e[14368:14368 + len(v)] = bytes(v); e[13312:13344] = b'\1'*32; e[14336:14336 + n] = b'\1'*n; t('j_ready', [32], [bytes(pub)], None, e)
for K in (4, 32):
    px = bytearray(22560) + w4(V(Q, 1536*K)[K % 5]) + bytes(8); z = V(Q, 1536*K)[K//4 % 5]; e = px[:22560] + w4([(x + y) % Q for x, y in zip(struct.unpack('<%dI' % (1536*K), px[22560:-8]), z)]) + bytes(8)
    t('j_addw', [K], [bytes(px), z], None, e)
for v in V(P, 10):
    for c in (254, 255): t('j_six', [c], [b'\7'*52, v], None, bytes([c]) + six(v) + b'\7')
    for u in V(Q, 1280)[:3]:
        s = b''.join(sh(b'\xfe' + six(v) + bytes([c])) for c in range(61)); x = bytes(32) + enc(u, Q); t('j_encResp', [], [R.randbytes(3872), u, v], None, bytes(a ^ b for a, b in zip(x, s)))
rho = R.randbytes(32); A = raw('expandA', [], [bytes(30720), rho])[0]
for w in V(Q, 1536):
    for d in (bytes(64), b'\xff'*64, R.randbytes(64), b'\1' + bytes(62) + b'\x80'):
        y = np.array([0]*512 + [d[n >> 3] >> (n & 7) & 1 for n in range(512)] + [0]*256 + w); r = moulin.abar(rho, y) % Q
        t('j_shifted', [], [[0]*1536, A, w4(w), d], None, [((int(x) << 15) + Q)//(2*Q) % 16384 + 512 for x in r])
def late(key, rid, a, b, blk, n):
    s = cs(bytes([75, blk & 255, blk >> 8]) + key + rid + bytes([min(a, b), max(a, b), 0]), 8*n); return [(int.from_bytes(s[64*j:64*j+64], 'little')*P**i % 2**512)*P >> 512 for j in range(n//8) for i in range(8)]
adm = lambda v, j: LO <= (v - min((j + 1) << 27, P) + 1) % P <= (v - (j << 27)) % P < HI
for m, f, pos, p in ((3, 1, 0, 0), (3, 1, 2, 23), (9, 4, 8, 1), (17, 8, 16, 5), (33, 16, 32, 20), (127, 62, 111, 3), (128, 62, 127, 23), (128, 1, 0, 19)):
    K = 32; S_ = sorted(R.sample(range(128), m)); me = S_[pos]; hd = bytearray(608); hd[1:11] = bytes([4, me, f, f, K, 2, m, 0, 19, pos]); hd[16:16 + m] = bytes(S_); rid = R.randbytes(64); hd[480:544] = rid
    ks = bytearray(R.randbytes(75040)); kk = lambda j: bytes(ks[1312 + 64*j:1376 + 64*j]); T_ = 80; kit = 30720 + 38976*K; ext = kit + 1968*T_; xs_ = 10 + 60*m
    t('j_kitat', [], [bytes(hd)], kit); t('j_extat', [p], [bytes(hd)], ext + 8*xs_*p)
    xi = [sum(x) % P for x in zip(*[late(kk(j), rid, me, j, (512 if me < j else 1024) + 16*p + 15, 64)[:60] for j in S_ if j != me])]; t('j_keys', [p], [[5]*60, bytes(hd), bytes(ks)], None, xi)
    lam = lag([j + 1 for j in S_], pos, 0, P); c = 60*m; pad = [0]*c
    for j in S_:
        if j != me:
            v = sum((late(kk(j), rid, me, j, 16*p + b, 512) for b in range(-(-c//512))), [])[:c]; pad = [(x + (y if me < j else -y)) % P for x, y in zip(pad, v)]
    o = ext + 8*xs_*24; sx = bytearray(o + 40000); al = V(P, xs_)[3*(pos % 2)]; sx[ext + 8*xs_*p:ext + 8*xs_*(p + 1)] = w8(al); nu = V(P, 6)[3*(pos % 2)]
    g = encP([(al[10 + e]*nu[e % 60//10] + pad[e] + (xi[e % 60] if e//60 == pos else 0)) % P for e in range(c)]); e_ = bytearray(sx); e_[o:o + len(g)] = g
    t('j_chalIx', [p, o], [bytes(sx), [up(x, P) for x in nu], xi, bytes(hd), bytes(ks)], None, e_); t('j_seed', [p], [bytes(45), bytes(sx), bytes(hd)], None, encP(al[:10]))
    for n in (1, 2, 3) if m < 20 else (3,):
        e = 14592 + 256*R.choice([0, 23]); d = 22784 + 8*(e - 14592); pub = bytearray(104704); an = R.sample(range(K), n); tn = sorted(R.sample(range(T_ - 1), n)); tn[-1] = T_ - 1; gen = [R.choice([0, 20, 30, 31]) for _ in an]
        pub[e:e + 4] = bytes([2, 0, n, p]); cd = [a + 32*g for a, g in zip(an, gen)]; pub[e + 8:e + 10 + 2*n] = u16(*cd, 1024 + p); pub[e + 24:e + 24 + n] = bytes(an); pub[e + 28:e + 28 + n] = bytes(tn)
        sx = bytearray(o + 24000); cells = {}; ys = {}; us = {}
        for x in tn: cells[x] = V(P, 246)[R.randrange(5)]; sx[kit + 1968*x:kit + 1968*(x + 1)] = w8(cells[x])
        for a in an: ys[a] = V(Q, 1280)[R.randrange(5)]; b = 30720 + 27712*K + 11264*a; sx[b:b + 5120] = w4(ys[a]); us[a] = V(P, 256)[R.randrange(5)]; sx[53248 + 27712*a:55296 + 27712*a] = w8(us[a])
        v = [R.choice([0, P - 1, LO, HI, R.randrange(P), R.randrange(P)]) for _ in range(10)]
        B = [sum(cells[tn[g//2]][123*(g % 2) + 1 + k] for k in range(122) if adm(v[g], k)) % P if g < 2*n else 0 for g in range(6)]; b = [B[2*j] - B[2*j + 1] for j in range(3)]
        t('j_cellsum', [v[1], kit + 1968*tn[0] + 992], [bytes(sx)], B[1])
        t('j_nu', [e], [[0]*6, bytes(sx), bytes(pub), bytes(hd), v], None, [up(lam*(1 + (2*(g % 2) - 1)*b[g//2] + sum(3**(j + 1)*b[j] for j in range(g//2))), P) for g in range(6)])
        s1 = V(Q, 1280)[R.randrange(5)]; ks[69920:75040] = w4(s1); gm = V(P, 128)[R.randrange(5)]; ks[68896:69920] = w8(gm); out = b''; vs = []
        for g in range(2*n):
            ch = R.choice(G_); pub[d + 256*g:d + 256*(g + 1)] = by(ch); cc = aut(ch)
            vs.append((cells[tn[g//2]][123*(g % 2)] - sum(x*y for x, y in zip(ch, us[an[g//2]])) - sum((1 + (k > 0))*cc[k]*gm[k] for k in range(128))) % P)
            if (pos + (m - 1)*(6*p + g)*(f + 1)) % m <= f:
                z = [(y + sum(ch[i]*(s1[256*r + k - i] if i <= k else -s1[256*r + 256 + k - i]) for i in range(256) if ch[i])) % Q for y, (r, k) in zip(ys[an[g//2]], itertools.product(range(5), range(256)))]
                s = b''.join(sh(b'\xfe' + six(xi[10*g:10*g + 10]) + bytes([c_])) for c_ in range(61)); out += bytes(a ^ b_ for a, b_ in zip(bytes(32) + enc(z, Q), s))
        e_ = bytearray(sx); e_[o:o + 9*n] = encP(vs); t('j_formv', [e, d, o], [bytes(sx), bytes(pub), bytes(hd), bytes(ks)], None, e_)
        e_ = bytearray(sx); e_[o:o + len(out)] = out; t('j_encResps', [e, d, o], [bytes(sx), xi, bytes(pub), bytes(hd), bytes(ks)], o + len(out), e_)
        def burn(s, a): s[53248 + 27712*a:55296 + 27712*a] = bytes(2048); b = 30720 + 27712*K + 11264*a; s[b:b + 5120] = bytes(5120)
        for j in range(n):
            pb = bytearray(pub); pb[13312:14368] = bytes(R.choice([0, 0, 0, 1, 2]) for _ in range(1056)); ep, es = bytearray(pb), bytearray(sx)
            for k in range(n):
                if k > j and cd[k] + 32 < 1024 and ep[13312 + cd[k] + 32] == 0: ep[13312 + cd[k] + 32] = 1
                else: burn(es, an[k])
            t('j_return', [e, j], [bytes(pb), bytes(sx), bytes(hd)], None, ep, es)
        sx[ext:o] = b'\1'*(o - ext); es = bytearray(sx); es[ext + 8*xs_*p:ext + 8*xs_*(p + 1)] = bytes(8*xs_)
        for x in tn: es[kit + 1968*x:kit + 1968*(x + 1)] = bytes(1968)
        t('j_spent', [e], [bytes(sx), bytes(pub), bytes(hd)], None, es); [burn(es, a) for a in an]; t('j_erase', [e], [bytes(sx), bytes(pub), bytes(hd)], None, es)
for z in (0, 3):                                            # load: u from the slots of u' and x s~*
    K = 2; st = V(P, 2816)[z]; sx = bytearray(R.randbytes(30720 + 27712*K + 64)); e_ = bytearray(sx); e_[8192:30720] = bytes(22528)
    for a in range(K):
        x, p1, p2 = V(P, 2816)[3 - z], V(P, 256)[3], V(P, 256)[z]; o = 30720 + 27712*a; s1, s2 = slot(p1), slot(p2); sx[o:o + 27712] = w8(x) + w8([s1[k]*s2[-k % 648] % P for k in range(648)])
        u = [sum(c) % P for c in zip(neg(p1, p2), *[neg(x[256*i:256*i + 256], st[256*i:256*i + 256]) for i in range(11)])]; e_[o:o + 27712] = bytes(22528) + w8(u) + bytes(3136)
    t('j_keyin', [K], [bytes(sx), st], None, e_)
cen_ = lambda x: x if x <= P//2 else x - P
for z in range(3):                                          # conversion: shift, t, Tie
    d, dq = V(P, 2865)[(0, 2, 3)[z]], V(Q, 2865)[(0, 2, 3)[z]]; px = bytes(32) + w8(d) + w4(dq) + bytes(200); D_ = [(cen_(x) + y) % Q for x, y in zip(d[:2816], dq)]; t('j_shift', [], [[0]*2816, px], None, D_)
    tt = V(Q, 1536)[z]; t('j_movet', [], [tt, px, rho], None, [(x + int(y)) % Q for x, y in zip(tt, moulin.abar(rho, np.array(D_)))])
    rid, sd = R.randbytes(64), encP(V(P, 12)[3]); Vm = [[x % 16 - 8 for x in cs(bytes([70, 0, 0]) + rid + sd + bytes([l]), 2816)] for l in range(49)]; zq = V(Q, 49)[z]
    zp = [1, 1] + [(d[2816 + l] + (zq[l] + dq[2816 + l] + sum(a*b for a, b in zip(Vm[l], D_))) % Q + Q*R.randrange(-900, 900)) % P for l in range(49)]; t('j_keytie', [], [zp, zq, px, rid, sd], 1)
    for i in (0, 1, 2, 50): y = zp[:]; y[i] = (y[i] + R.choice([1, P - 1])) % P; t('j_keytie', [], [y, zq, px, rid, sd], 0)
    s, u, m_ = V(P, 2816)[z], V(Q, 2865)[z], V(P, 49)[z]; sx = bytearray(56000); sx[8192:30720] = w8(s); sx[44032:44048] = w8([5, P - 1]); sx[44144:44536] = w8(m_); sx[44536:55996] = w4(u)
    t('j_tee', [], [[0]*51, [0]*49, bytes(sx), rid, sd], None, [5, P - 1] + [(sum(a*b for a, b in zip(Vm[l], s)) + m_[l]) % P for l in range(49)], [(sum(a*b for a, b in zip(Vm[l], u)) + u[2816 + l]) % Q for l in range(49)])
for k in range(8):                                          # Sel on whole commitments
    wb = np.array(V(16384, 1536)[k] if k < 2 else [R.randrange(16384) for _ in range(1536)], dtype=np.uint16); mu = R.randbytes(64); pk_ = moulin._pick(rho, mu, wb.tobytes()); et = raw('offsets', [], [bytes(18432), A])[0]
    t('j_pick', [], [bytes(512), et, (wb + 512).astype('<u2').tobytes(), mu], int(bool(pk_)), by(pk_[0][3]) + by(pk_[1][3]) if pk_ else None)
for K in (4, 32):
    b = 30720 + 27712*K; y = V(Q, 2816*K)[2 if K == 4 else 0]; sx = bytes(b) + w4(y) + bytes(4608*K); w = sum(([int(x) for x in moulin.abar(rho, np.array(y[2816*a:2816*(a + 1)])) % Q] for a in range(K)), [])
    t('j_formw', [K, len(sx) - 4608*K], [sx, rho], None, sx[:-4608*K] + enc(w, Q)); s = R.randbytes(b + 11264*K); e = bytearray(s)
    for a in range(K): e[b + 11264*a + 5120:b + 11264*(a + 1)] = bytes(6144)
    t('j_trim', [K], [s], None, e)
for m, f, n, skip in ((3, 1, 1536, 230), (128, 63, 49152, 198), (5, 2, 6144, 4226), (17, 8, 49152, 1409), (3, 1, 49152, 6336), (7, 3, 1, 0), (7, 3, 257, 11)):
    S_ = sorted(R.sample(range(128), m)); hd = bytearray(608); hd[1:11] = bytes([2, S_[0], f, f, 4, 0, m, 0, 19, 0]); hd[16:16 + m] = bytes(S_); g = -(-n//(f + 1)); v = V(Q, n)[R.choice([0, 2, 3])]; vv = np.array(v + [0]*(g*(f + 1) - n)).reshape(g, f + 1)
    inp, ix = b'', [0]*1288
    for j in S_[:f + 1]:
        s = np.zeros(g, np.int64)
        for r in range(f, -1, -1): s = (s*(j + 1) + vv[:, r]) % Q
        ix[8 + j] = len(inp); inp += bytes(skip) + enc([int(x) for x in s], Q)
    t('j_longq', [f, skip], [[0]*n, inp, ix, bytes(hd)], None, v)
