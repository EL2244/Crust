# part of units.py: the procedures of load and phase
import struct
u16 = lambda *c: b''.join(struct.pack('<H', x) for x in c); w8 = lambda v: b''.join(x.to_bytes(8, 'little') for x in v); w4 = lambda v: b''.join(x.to_bytes(4, 'little') for x in v)
sh = lambda x, n=64: hashlib.shake_256(x).digest(n); six = lambda v: b''.join(x.to_bytes(5, 'little') for x in v)
def raw(name, sc_, arrs): o = D[0].ask(' '.join(['proc', name] + ['%x' % x for x in sc_] + [impl.hx(a) for a in arrs]))[-1]; return [impl.un(x) for x in o[2:]]
for p in (P, Q):
    for a in E(p): t('j_neg', [a, p], [], -a % p)
for n in (1, 2, 3, 339, 3367, 6630, 13259, 13312):
    f = [1]
    for k in range(1, n): f.append(f[-1]*k % P)
    t('j_deni', [], [[0]*n, [0]*n], None, [up(inv(f[k]*f[n - 1 - k]*(-1)**(n - 1 - k) % P, P), P) for k in range(n)])
def lagE(xs, y):                                            # weights at y in E of the points xs
    n = len(xs); d = [[(y[0] - x) % P] + y[1:] for x in xs]; pre, suf = [[1] + [0]*11], [[1] + [0]*11]
    for k in range(n): pre.append(emul(pre[-1], d[k], P)); suf.append(emul(suf[-1], d[n - 1 - k], P))
    out = []
    for k in range(n):
        b = 1
        for j in range(n): b = b*(xs[k] - xs[j]) % P if j != k else b
        out += [up(x*inv(b, P), P) for x in emul(pre[k], suf[n - 1 - k], P)]
    return out
for y in V(P, 12)[2:4] + [[1] + [0]*11]:
    for n in (1, 2, 44, 87, 400): t('j_lagi', [], [[0]*(12*n), list(range(13312)), y], None, lagE(list(range(n)), y))
for f in range(1, 64):
    hd = bytearray(608); hd[2], hd[3] = f % 7, f; rid, seed, salt = R.randbytes(64), R.randbytes(64), R.randbytes(64); hd[480:544] = rid; e = moulin.dither(seed, rid, salt, f % 7, f % 40, f)
    for i in (0, 6, 7, 14): t('j_dither', [f % 40, i], [[1]*256, seed, bytes(hd), salt], None, [int(v) % M for v in e[256*i:256*i + 256]])
key = R.randbytes(64); AK = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 9437184]
for i in range(16):
    blk = [cs(bytes([80]) + (15*(k + 10*(i == 15)) + i % 15).to_bytes(2, 'little') + key, 4096) for k in range(10)]
    t('j_wide', [i], [[1]*256, key], None, [sum(a*G(int.from_bytes(b[16*n:16*n + 16], 'little')) for a, b in zip(AK, blk)) % M for n in range(256)])
# items
for k in range(300):
    st = [R.choice([0, 1, 1, 1, 2]) if k % 3 else 1 for _ in range(1056)]; pub = bytes(17408) + bytes(st) + bytes(64)
    c = sorted(R.sample(R.choice([range(64), range(1024), [0, 31, 32, 63, 992, 1022, 1023]]), R.randrange(5))) + [R.choice([1023, 1024, 1044, 1055, 1056, 1280, 65535])]
    if k % 7 == 0: R.shuffle(c)
    if k % 11 == 0: c = c[:1] + c
    if k % 13 == 0: c = c + [1055]
    inp = u16(*c)[:-1 if k % 17 == 0 else None]; n = len(c) - 1
    t('j_fresh', [], [pub, inp], int(len(inp) % 2 == 0 and 1 <= n <= 3 and c == sorted(set(c)) and c[-2] < 1024 <= c[-1] < 1056 and all(st[x] == 1 for x in c) and len({x % 32 for x in c[:-1]}) == n))
for c_ in (80, 0, 2, 3, 71, 72, 73, 75, 79, 40):
    fl = [0]*80
    for i in R.sample(range(80), c_): fl[i] = 1
    pub = bytearray(108896); pub[108800:108880] = bytes(fl); pub[108880] = 1; e = bytearray(pub); v = [i for i in range(80) if fl[i]]; n = min(24, len(v)//3)
    e[18464:18464 + len(v)] = bytes(v); e[17408:17440] = b'\1'*32; e[18432:18432 + n] = b'\1'*n; t('j_ready', [32], [bytes(pub)], None, e)
for K in (4, 32):
    px = bytearray(30752) + w4(V(Q, 2048*K)[K % 5]) + bytes(8); z = V(Q, 2048*K)[K//4 % 5]; e = px[:30752] + w4([(x + y) % Q for x, y in zip(struct.unpack('<%dI' % (2048*K), px[30752:-8]), z)]) + bytes(8)
    t('j_addw', [K], [bytes(px), z], None, e)
for v in V(P, 10):
    for c in (254, 255): t('j_six', [c], [b'\7'*52, v], None, bytes([c]) + six(v) + b'\7')
    for l, a in ((0, 254), (32, 249), (63, 248), (64, 248), (65, 246), (5440, 254), (16384, 248), (16385, 246), (17124, 246), (17152, 248)):
        s = R.randbytes(l); t('j_shut', [a], [s, v], None, bytes(x ^ y for x, y in zip(s, b''.join(sh(bytes([a - c//256]) + six(v) + bytes([c % 256])) for c in range(-(-l//64))))))
for xi in V(P, 60):
    for j, s in itertools.product(range(3), range(3)): t('j_key', [j, s], [[9]*10, xi], None, [((1, -1, 0)[s]*xi[20*j + e] + sum(xi[20*u + 10 + e] for u in range(j + 1))) % P for e in range(10)])
rho = R.randbytes(32); A = raw('expandA', [], [bytes(57344), rho])[0]
for w in V(Q, 2048):
    for d in (bytes(64), b'\xff'*64, R.randbytes(64), b'\1' + bytes(62) + b'\x80'):
        y = np.array([0]*512 + [d[n >> 3] >> (n & 7) & 1 for n in range(512)] + [0]*768 + w); r = moulin.abar(rho, y) % Q
        t('j_shifted', [], [[0]*2048, A, w4(w), d], None, [((int(x) << 15) + Q)//(2*Q) % 16384 + 512 for x in r])
def late(key, rid, a, b, blk, n):
    s = cs(bytes([75, blk & 255, blk >> 8]) + key + rid + bytes([min(a, b), max(a, b), 0]), 8*n); return [(int.from_bytes(s[64*j:64*j+64], 'little')*P**i % 2**512)*P >> 512 for j in range(n//8) for i in range(8)]
mk = lambda l: sum(1 << j for j in set(l)).to_bytes(16, 'little'); adm = lambda v, j: LO <= (v - min((j + 1) << 27, P) + 1) % P <= (v - (j << 27)) % P < HI
for k in range(500):                                        # masks
    w = R.choice([3, 4, 9, 25, 127, 128]); S_ = sorted(R.sample(range(128), w)); f = R.choice([1, (w - 1)//2, R.randint(1, (w - 1)//2)]); T_ = R.choice([f + 1, w, R.randint(f + 1, w)]); n0 = max(T_, 2*f + 1); b = R.choice([f + 1, n0, R.randint(f + 1, n0)])
    hd = bytearray(608); me = R.choice(S_); hd[2], hd[3], hd[7], hd[8] = me, f, w, 128 - w; hd[16:144] = bytes(S_ + [j for j in range(128) if j not in S_]); hd[344:348] = T_, 192 + f, 128, b; need = max(n0, (w + b + 1)//2)
    u = R.sample([j for j in S_ if j != me], min(w - 1, need - R.randrange(3))) + [me]*R.randrange(2); a = R.sample(sorted(set(u) | {me}), min(len(set(u) | {me}), T_ - R.randrange(2))) + [j for j in range(128) if j not in u + [me] and R.random() < .3]
    u += [j for j in range(128) if j not in S_ and k % 3 == 0]; X = set(u) & set(S_) | {me}
    t('j_broad', [], [bytes(hd), mk(u), mk(a)], int(len(X) >= need and len(X & set(a)) >= T_)); t('j_inside', [], [bytes(hd), mk(u)], int(set(u) <= set(S_))); t('j_inside', [], [bytes(hd), mk(a[:T_ + 1])], int(set(a[:T_ + 1]) <= set(S_)))
for n, u, z, s0 in itertools.product((0, 2, 3, 48), (0, 1, 24), range(4), (3, 4, 6)):
    for p in (0, 23, 24, 255):
        pub = bytearray(26880); pub[0] = s0; pub[18560 + p % 128] = u; pub[18433 + 256*u] = z == 1; pub[18435 + 256*u] = p ^ (z == 2); pub[8747] = max(u - (z == 3), 0)
        t('j_find', [], [bytes(pub), bytes([p]*n)], u*(n > 2 and s0 == 4 and p < 24 and not z))
for m, f, pos, p in ((3, 1, 0, 0), (3, 1, 2, 23), (4, 1, 1, 7), (9, 4, 8, 1), (17, 5, 3, 5), (33, 16, 32, 20), (127, 63, 111, 3), (128, 63, 127, 23), (128, 1, 0, 19), (128, 32, 64, 2)):
    K = 32; S_ = sorted(R.sample(range(128), m)); me = S_[pos]; G = [j for j in S_ if j != me]; g = m - 1; hd = bytearray(608); hd[1:11] = bytes([4, me, f, f, K, 1, m, 0, 20, pos]); hd[16:16 + m] = bytes(S_); rid = R.randbytes(64); hd[480:544] = rid
    ks = bytearray(R.randbytes(85672)); kk = lambda j: bytes(ks[1704 + 64*j:1768 + 64*j]); kit = 38912 + 51264*K; ext = kit + 1968*80; t('j_kitat', [], [bytes(hd)], kit); t('j_extat', [p], [bytes(hd)], ext + 80*p)
    blk = lambda l, k: late(kk(l + k - me), rid, l, k, (527 if l < k else 1039) + 16*p, 128); own = [blk(me, j) for j in G]; x = [0] + [j + 1 for j in G]
    t('j_owns', [p], [[3]*7680, [3]*128, bytes(hd), bytes(ks)], None, [sum(c) % P for c in zip(*own)][:60] + sum((r[60:120] for r in own), []) + [3]*(7680 - 60*m), x + [3]*(128 - m))
    t('j_fars', [p], [[3]*7680, bytes(hd), bytes(ks)], None, sum((blk(j, me)[60:120] for j in G), []) + [3]*(7680 - 60*g))
    for d, s, n in ((f, 0, 3), (2*f, 10, 1 + p % 3)):
        wt = [[lag(x[:d + 1], k, y, P) for k in range(d + 1)] for y in [me + 1] + x[d + 1:]] if m < 40 or d in (1, 2, 126) else None
        for a in V(P, 7680)[::2] if wt else ():
            e, o = a[:], [5]*60
            for z in (20*h + s + c for h in range(n) for c in range(10)):
                y = [sum(v*a[60*k + z] for k, v in enumerate(r)) % P for r in wt]; o[z] = y[0]
                for c in range(d + 1, m): e[60*c + z] = (y[c - d] - a[60*c + z]) % P
            t('j_rests', [me + 1, g, d, s, n], [a, [5]*60, x + [0]*(128 - m)], None, e, o)
    for a, b, v, j in zip(V(P, 7680), V(P, 7680)[::-1], (P - 1, 0, 1, R.randrange(P), P - 1), (0, 1, 2, 2, 0)):
        r = [v] + [(b[60*k + 20*j + c]*v + b[60*k + 20*j + 10 + c]) % P for k in range(m) for c in range(10)] + [a[60*k + 20*j + c] for k in range(f + 1, m) for c in range(10)] + [a[60*k + 20*j + 10 + c] for k in range(2*f + 1, m) for c in range(10)]
        t('j_part', [v, g, f, j], [[7]*3791, a, b], None, r + [7]*(3791 - len(r)))
    for k, j, v in ((0, 0, 0), (g - 1, 2, P - 1), (g//2, 1, R.randrange(P))):
        y = [v] + [(own[k][60 + 20*j + c]*v + own[k][70 + 20*j + c]) % P for c in range(10)]; t('j_term', [v, me, G[k], p, j], [[1]*10, kk(G[k]), rid], None, y[1:])
        t('j_ticket', [me, G[k], p, j], [bytes(32), kk(G[k]), rid, y], None, cs(b'\x4a\0\0' + kk(G[k]) + rid + bytes([me, me, 14, 14]) + bytes(7) + encP([G[k], p, j] + y), 32))
    th = R.randbytes(64); vt = lambda a, c: cs(b'\x51\0\0' + kk(a + c - me) + th + bytes([a, c, 2]), 64)
    for u in ([], S_, R.sample(S_, m//2), range(128)):
        sm = 0
        for j in G: sm ^= int.from_bytes(vt(j, me), 'little')*(j in u)
        t('j_sealu', [8], [bytes(64*m), b'\1'*64, bytes(ks), bytes(hd), th, mk(u)], None, bytes(8) + b''.join(vt(me, j) for j in G) + bytes(56), sm.to_bytes(64, 'little'))
    for n in (1, 2, 3) if m < 5 else ():
        e = 18688 + 256*R.choice([0, 23]); pub = bytearray(108800); an = R.sample(range(K), n); tn = sorted(R.sample(range(79), n)); tn[-1] = 79; cd = [a + 32*R.choice([0, 20, 30, 31]) for a in an]
        pub[e:e + 4] = bytes([3, 0, n, p]); pub[e + 8:e + 10 + 2*n] = u16(*cd, 1024 + p); pub[e + 24:e + 24 + n] = bytes(an); pub[e + 28:e + 28 + n] = bytes(tn); sx = b'\1'*(ext + 2000)
        def burn(s, a): s[69632 + 35904*a:71680 + 35904*a] = bytes(2048); b = 38912 + 35904*K + 15360*a; s[b:b + 7168] = bytes(7168)
        for j in range(n):
            pb = bytearray(pub); pb[17408:18464] = bytes(R.choice([0, 0, 0, 1, 2]) for _ in range(1056)); ep, es = bytearray(pb), bytearray(sx)
            for k in range(n):
                if k > j and cd[k] + 32 < 1024 and ep[17408 + cd[k] + 32] == 0: ep[17408 + cd[k] + 32] = 1
                else: burn(es, an[k])
            t('j_return', [e, j], [bytes(pb), sx, bytes(hd)], None, ep, es)
        es = bytearray(sx); es[ext + 80*p:ext + 80*p + 80] = bytes(80)
        for z in tn: es[kit + 1968*z:kit + 1968*(z + 1)] = bytes(1968)
        t('j_spent', [e], [sx, bytes(pub), bytes(hd)], None, es); [burn(es, a) for a in an]; t('j_erase', [e], [sx, bytes(pub), bytes(hd)], None, es)
for s in V(P, 123):
    for v in (0, P - 1, LO, HI, LO + 2**27 - 1, HI - 1, R.randrange(P)): t('j_cellsum', [v, 8], [w8(s)], sum(s[1 + j] for j in range(122) if adm(v, j)) % P)
for z in (0, 3):                                            # load: u from the slots of u' and x s~*
    K = 2; st = V(P, 3840)[z]; sx = bytearray(R.randbytes(38912 + 35904*K + 64)); e_ = bytearray(sx); e_[8192:38912] = bytes(30720)
    for a in range(K):
        x, p1, p2 = V(P, 3840)[3 - z], V(P, 256)[3], V(P, 256)[z]; o = 38912 + 35904*a; s1, s2 = slot(p1), slot(p2); sx[o:o + 35904] = w8(x) + w8([s1[k]*s2[-k % 648] % P for k in range(648)])
        u = [sum(c) % P for c in zip(neg(p1, p2), *[neg(x[256*i:256*i + 256], st[256*i:256*i + 256]) for i in range(15)])]; e_[o:o + 35904] = bytes(30720) + w8(u) + bytes(3136)
    t('j_keyin', [K], [bytes(sx), st], None, e_)
cen_ = lambda x: x if x <= P//2 else x - P
for z in range(3):                                          # conversion: shift, t, Tie
    d, dq = V(P, 3926)[(0, 2, 3)[z]], V(Q, 3926)[(0, 2, 3)[z]]; px = bytes(32) + w8(d) + w4(dq) + bytes(200); D_ = [(cen_(x) + y) % Q for x, y in zip(d[:3840], dq)]; t('j_shift', [], [[0]*3840, px], None, D_)
    tt = V(Q, 2048)[z]; t('j_movet', [], [tt, px, rho], None, [(x + int(y)) % Q for x, y in zip(tt, moulin.abar(rho, np.array(D_)))])
    rid, sd = R.randbytes(64), encP(V(P, 12)[3]); Vm = [[x % 16 - 8 for x in cs(bytes([70, 0, 0]) + rid + sd + bytes([l]), 3840)] for l in range(86)]; zq = V(Q, 86)[z]
    zp = [1, 1] + [(d[3840 + l] + (zq[l] + dq[3840 + l] + sum(a*b for a, b in zip(Vm[l], D_))) % Q + Q*R.randrange(-900, 900)) % P for l in range(86)]; t('j_keytie', [], [zp, zq, px, rid, sd], 1)
    for i in (0, 1, 2, 50, 51, 87): y = zp[:]; y[i] = (y[i] + R.choice([1, P - 1])) % P; t('j_keytie', [], [y, zq, px, rid, sd], 0)
    s, u, m_ = V(P, 3840)[z], V(Q, 3926)[z], V(P, 86)[z]; sx = bytearray(68744); sx[8192:38912] = w8(s); sx[52224:52240] = w8([5, P - 1]); sx[52336:53024] = w8(m_); sx[53024:68728] = w4(u)
    t('j_tee', [], [[0]*88, [0]*86, bytes(sx), rid, sd], None, [5, P - 1] + [(sum(a*b for a, b in zip(Vm[l], s)) + m_[l]) % P for l in range(86)], [(sum(a*b for a, b in zip(Vm[l], u)) + u[3840 + l]) % Q for l in range(86)])
for k in range(8):                                          # Sel on whole commitments
    wb = np.array(V(16384, 2048)[k] if k < 2 else [R.randrange(16384) for _ in range(2048)], dtype=np.uint16); mu = R.randbytes(64); pk_ = moulin._pick(rho, mu, wb.tobytes()); et = raw('offsets', [], [bytes(24576), A])[0]
    t('j_pick', [], [bytes(512), et, (wb + 512).astype('<u2').tobytes(), mu], int(bool(pk_)), by(pk_[0][3]) + by(pk_[1][3]) if pk_ else None)
for K in (4, 32):
    b = 38912 + 35904*K; y = V(Q, 3840*K)[2 if K == 4 else 0]; sx = bytes(b) + w4(y) + bytes(6144*K); w = sum(([int(x) for x in moulin.abar(rho, np.array(y[3840*a:3840*(a + 1)])) % Q] for a in range(K)), [])
    t('j_formw', [K, len(sx) - 6144*K], [sx, rho], None, sx[:-6144*K] + enc(w, Q)); s = R.randbytes(b + 15360*K); e = bytearray(s)
    for a in range(K): e[b + 15360*a + 7168:b + 15360*(a + 1)] = bytes(8192)
    t('j_trim', [K], [s], None, e)
for m, f, n, skip in ((3, 1, 2048, 396), (128, 63, 65536, 270), (5, 2, 8192, 5760), (17, 8, 65536, 1922), (3, 1, 65536, 8640), (7, 3, 1, 0), (7, 3, 257, 11)):
    S_ = sorted(R.sample(range(128), m)); hd = bytearray(608); hd[1:11] = bytes([2, S_[0], f, f, 4, 0, m, 0, 19, 0]); hd[16:16 + m] = bytes(S_); g = -(-n//(f + 1)); v = V(Q, n)[R.choice([0, 2, 3])]; vv = np.array(v + [0]*(g*(f + 1) - n)).reshape(g, f + 1)
    inp, ix = b'', [0]*1288
    for j in S_[:f + 1]:
        s = np.zeros(g, np.int64)
        for r in range(f, -1, -1): s = (s*(j + 1) + vv[:, r]) % Q
        ix[8 + j] = len(inp); inp += bytes(skip) + enc([int(x) for x in s], Q)
    t('j_longq', [f, skip], [[0]*n, inp, ix, bytes(hd)], None, v)
