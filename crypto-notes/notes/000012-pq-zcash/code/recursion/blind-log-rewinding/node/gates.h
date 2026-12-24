// gates.h: oracle G (keyed BLAKE3), gates, formats
#include "field.h"
#include "blake3.h"
static const u32 *const KT = (const u32 *)"pq-blind-log-node-oracle-key-xof";
static void gh(u8 *out, const u8 *p, size_t n) {
    u32 cv[8], m[16], r[16], fl = B3S | B3K;
    memcpy(cv, KT, 32);
    while (n > 64) {
        memcpy(m, p, 64);
        b3c(cv, m, 0, 64, fl, r);
        memcpy(cv, r, 32);
        fl = B3K;
        p += 64;
        n -= 64;
    }
    memset(m, 0, 64);
    memcpy(m, p, n);
    b3c(cv, m, 0, n, fl | B3E | B3R, r);
    memcpy(out, r, 32);
} // n<=1024
NI u32 grind(const u32 *w, u32 mk) {
    V m[16], c[16];
    UN for (int i = 0; i < 16; i++) m[i] = i < 8 || i == 10 ? _mm512_set1_epi32(w[i]) : ZV;
    {
        V v[16];
        UN for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi32(KT[i]),
                                       v[8 + i] = _mm512_set1_epi32(i < 4    ? B3IV[i]
                                                                    : i < 6  ? 0
                                                                    : i == 6 ? 42
                                                                             : B3K | B3S | B3E | B3R);
        B3G(0, 4, 8, 12, m[0], m[1])
        B3G(1, 5, 9, 13, m[2], m[3])
        B3G(2, 6, 10, 14, m[4], m[5])
        B3G(3, 7, 11, 15, m[6], m[7])
        B3G(1, 6, 11, 12, m[10], m[11])
        B3G(2, 7, 8, 13, m[12], m[13]) B3G(3, 4, 9, 14, m[14], m[15]) UN for (int i = 0; i < 16; i++) c[i] = v[i];
    }
    for (u32 nn = 0;; nn += 16) {
        V v[16];
        UN for (int i = 0; i < 16; i++) v[i] = c[i];
        m[8] = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(nn));
        B3G(0, 5, 10, 15, m[8], m[9])
        B3RD(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
        B3RD(3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1)
        B3RD(10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6)
        B3RD(12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4)
        B3RD(9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7)
        B3RD(11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13)
        __mmask16 q = _mm512_testn_epi32_mask(vx(v[0], v[8]), _mm512_set1_epi32(mk));
        if (q) return nn + __builtin_ctz(q);
    }
}
// coin: pre=G(tag|'q'|data); answer=G(pre|nonce|g): bytes 0..3 ground test, 32..63 new tag, blocks 1.. coins
struct Coin {
    u32 m[16];
};
static int coin(u8 *tag, const u8 *data, int n, int g, u32 *nonce, int prove, Coin *c) {
    u8 b[1024];
    memcpy(b, tag, 32);
    b[32] = 'q';
    memcpy(b + 33, data, n);
    memset(c, 0, sizeof *c);
    gh((u8 *)c->m, b, 33 + n);
    c->m[10] = g | 0xA200;
    u32 mk = g ? (u32)(~0ULL >> (64 - g)) : 0;
    if (prove) {
        *nonce = g ? grind(c->m, mk) : 0;
    } else if (!g && *nonce)
        return 0;
    c->m[8] = *nonce;
    u32 r[16];
    b3c(KT, c->m, 0, 42, B3K | B3S | B3E | B3R, r);
    memcpy(tag, r + 8, 32);
    return !(r[0] & mk);
}
// long coin output, read in a fixed interleaved order (word-major over 16 blocks)
NI void cx(const Coin *c, void *o_, size_t n, int k = 0) {
    V m[16], s[16], *o = (V *)o_;
    UN for (int i = 0; i < 16; i++) m[i] =
        i < 9 || i == 10 ? _mm512_set1_epi32(c->m[i])
                         : ZV; // words 9, 11.. are zero; three columns of round 1 do not read the counter
    {
        V v[16];
        UN for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi32(KT[i]),
                                       v[8 + i] = _mm512_set1_epi32(i < 4    ? B3IV[i]
                                                                    : i < 6  ? 0
                                                                    : i == 6 ? 42
                                                                             : B3K | B3S | B3E | B3R);
        B3G(1, 5, 9, 13, m[2], m[3])
        B3G(2, 6, 10, 14, m[4], m[5]) B3G(3, 7, 11, 15, m[6], m[7]) UN for (int i = 0; i < 16; i++) s[i] = v[i];
    }
    for (k = 16 + 16 * k; n; n -= 1024, o += 16, k += 16) {
        V v[16];
        UN for (int i = 0; i < 16; i++) v[i] = s[i];
        v[12] = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(k));
        B3G(0, 4, 8, 12, m[0], m[1])
        B3G(0, 5, 10, 15, m[8], m[9])
        B3G(1, 6, 11, 12, m[10], m[11])
        B3G(2, 7, 8, 13, m[12], m[13])
        B3G(3, 4, 9, 14, m[14], m[15])
        B3RD(2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
        B3RD(3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1)
        B3RD(10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6)
        B3RD(12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4)
        B3RD(9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7)
        B3RD(11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13)
        UN for (int i = 0; i < 8; i++) VS(o + i, vx(v[i], v[8 + i])),
            VS(o + 8 + i, vx(v[8 + i], _mm512_set1_epi32(KT[i])));
    }
}
static void cs(const Coin *c, void *o, int k = 1) { b3c(KT, c->m, k, 42, B3K | B3S | B3E | B3R, (u32 *)o); } // 64 bytes
// ---- gates on one byte plane
AI V rz(V a, int r) { return r & 63 ? _mm512_permutexvar_epi8(ROT[r & 63], a) : a; }
AI void lin(const V *A, long s, V *B, long t) {
    V C[5];
    UN for (int x = 0; x < 5; x++) C[x] =
        vx3(vx3(A[x * s], A[(x + 5) * s], A[(x + 10) * s]), A[(x + 15) * s], A[(x + 20) * s]);
    UN for (int x = 0; x < 5; x++) {
        V D = vx(rz(C[(x + 1) % 5], 1), C[(x + 4) % 5]);
        UN for (int y = 0; y < 5; y++) B[PIx(x, y) * t] = rz(vx(A[(x + 5 * y) * s], D), RHO[x + 5 * y]);
    }
}
static void sks(K r, K *s, int n) {
    s[0] = r;
    for (int i = 1; i < n; i++) s[i] = kx(sm(s[i - 1], s[i - 1]), s[i - 1]);
}
static void lag(const K *s, int m, int base, KV *o) {
    KV t, u;
    for (int i = 0; i < m; i++) {
        u8 lo[64], hi[64];
        for (int a = 0; a < 64; a++) {
            u16 w = WB[(base + a) >> i] ^ 1;
            lo[a] = w;
            hi[a] = w >> 8;
        }
        kb(s[i], &t);
        t.p[0] = vx(t.p[0], VL(lo));
        t.p[1] = vx(t.p[1], VL(hi));
        if (i) {
            u = *o;
            km(&u, &t, o);
        } else
            *o = t;
    }
} // L_0(r+w_(base+a))
static void xten(const K *s, int m, KV *o) {
    KV t, u;
    static const u64 mk[6] = {0xaaaaaaaaaaaaaaaaULL, 0xccccccccccccccccULL, 0xf0f0f0f0f0f0f0f0ULL,
                              0xff00ff00ff00ff00ULL, 0xffff0000ffff0000ULL, 0xffffffff00000000ULL};
    for (int i = 0; i < m; i++) {
        kb(s[i], &t);
        for (int p = 0; p < 16; p++) t.p[p] = _mm512_mask_mov_epi8(p ? ZV : _mm512_set1_epi8(1), mk[i], t.p[p]);
        if (i) {
            u = *o;
            km(&u, &t, o);
        } else
            *o = t;
    }
} // X_a(r), a<64
static void xgen(const K *s, int n, KV *o) {
    K a[64];
    a[0] = K1;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 1 << i; j++)
            a[j + (1 << i)] = j ? sm(a[j], s[i]) : s[i], a[8 * (j + (1 << i))] = j ? sm(a[8 * j], s[3 + i]) : s[3 + i];
    KV x, y, z;
    aos2kv(a, &x);
    V i7 = _mm512_set1_epi64(0x0706050403020100ULL);
    for (int p = 0; p < 16; p++)
        y.p[p] = _mm512_permutexvar_epi8(i7, x.p[p]),
        z.p[p] = _mm512_shuffle_epi8(x.p[p], _mm512_set4_epi32(0x08080808, 0x08080808, 0, 0));
    km(&y, &z, o);
    for (int i = 0; 1 << i < n; i++) {
        SE e;
        sex(s[6 + i], &e);
        for (int j = 0; j < 1 << i && j + (1 << i) < n; j++) kse(o + j, &e, o + j + (1 << i));
    }
}
static void xhi(const K *s, int n, K c, K *o) {
    o[0] = c;
    for (int i = 0; 1 << i < n; i++)
        for (int j = 0; j < 1 << i && j + (1 << i) < n; j++) o[j + (1 << i)] = sm(o[j], s[i]);
}
static void xall(K r, int n, KV *o) {
    K s[11];
    sks(r, s, 11);
    xgen(s, n, o);
}
static void pws(K t, int n, KV *o) {
    K s[11];
    s[0] = t;
    for (int i = 1; i < 11; i++) s[i] = sm(s[i - 1], s[i - 1]);
    xgen(s, n, o);
}
AI V bits(u64 m) { return _mm512_maskz_set1_epi8(m, 1); }
AI V pb(V i, V a) { return _mm512_permutexvar_epi8(i, a); }
AI V pz(u64 m, V i, V a) { return _mm512_maskz_permutexvar_epi8(m, i, a); }
AI V p2(V a, V i, V b) { return _mm512_permutex2var_epi8(a, i, b); }
AI void kpz(const KV *a, u64 m, V i, KV *o) { UN for (int p = 0; p < 16; p++) o->p[p] = pz(m, i, a->p[p]); }
AI void kmz(const KV *a, u64 m, KV *o) { UN for (int p = 0; p < 16; p++) o->p[p] = _mm512_maskz_mov_epi8(m, a->p[p]); }
AI int knz(const KV *a) {
    V x = ZV;
    UN for (int p = 0; p < 16; p++) x = _mm512_or_si512(x, a->p[p]);
    return _mm512_test_epi64_mask(x, x);
}
AI K kg(K a, u8 c) { return _mm_gf2p8mul_epi8(a, _mm_set1_epi8(c)); }
AI K k64(u64 a) { return _mm_cvtsi64_si128(a); }
AI K tau(int p) { return p < 8 ? k64(1ULL << 8 * p) : _mm_set_epi64x(1ULL << 8 * (p - 8), 0); }
AI K dotk(const KV *a, const KV *b, int n, long sb = 16) {
    KV s;
    if (n == 1)
        km(a, b, &s);
    else
        dotv(a, b, n, &s, sb);
    return hs(&s);
}
template <class F> static V mkv(F f) {
    u8 t[64];
    for (int i = 0; i < 64; i++) t[i] = f(i);
    return VL(t);
}
static V XI, PE, PO, IL, IH, MLo, CI, RB[4][3], I8, I4, I9, I9H, IO_;
static KV EP[2], EB, T8, T4, EPC[16][2], EPF[2][64];
#define C8 _mm512_set1_epi64(0x8040201008040201ULL)
// natural bytes of 8 lanes: byte 8l+o = sum_u 2^u A[l][8o+u]
AI V pk8(const V *A) {
    V t[8];
    UN for (int i = 0; i < 8; i++) t[i] = gm(A[i], C8);
    UN for (int i = 0; i < 4; i++) t[i] =
        vx(_mm512_shldi_epi64(t[i + 4], t[i], 32), _mm512_mask_blend_epi32(0xaaaa, t[i], t[i + 4]));
    UN for (int i = 0; i < 2; i++) t[i] =
        vx(_mm512_shldi_epi32(t[i + 2], t[i], 16), _mm512_mask_blend_epi16(0xaaaaaaaa, t[i], t[i + 2]));
    return pb(PT, vx(_mm512_shldi_epi16(t[1], t[0], 8), _mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL, t[0], t[1])));
}
AI void pack(const V *A, V *o) {
    o[0] = pk8(A);
    o[1] = pk8(A + 8);
    o[2] = pk8(A + 17);
    V t = gm(A[16], C8);
    t = vx(t, _mm512_srli_epi64(t, 32));
    t = vx(t, _mm512_srli_epi64(t, 16));
    o[3] = vx(t, _mm512_srli_epi64(t, 8));
} // o[3]: bytes 8o valid
AI void linv(const V *B, long s, V *A) {
    V P[5], C[5];
    UN for (int x = 0; x < 5; x++) UN for (int y = 0; y < 5; y++) A[x + 5 * y] =
        rz(B[PIx(x, y) * s], 64 - RHO[x + 5 * y]);
    UN for (int x = 0; x < 5; x++) P[x] = vx3(vx3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);
    UN for (int x = 0; x < 5; x++) C[x] = vx3(P[x], P[(x + 2) % 5], P[(x + 3) % 5]);
    UN for (int i = 0; i < 6; i++) {
        V D[5];
        UN for (int x = 0; x < 5; x++) D[x] =
            vx3(C[x], C[(x + 5 * 16 - (1 << i)) % 5], rz(C[(x + (1 << i)) % 5], 1 << i));
        UN for (int x = 0; x < 5; x++) C[x] = D[x];
    }
    UN for (int l = 0; l < 25; l++) A[l] = vx3(A[l], P[l % 5], C[l % 5]);
}
#define N1(i) ((i) / 5 * 5 + ((i) + 1) % 5)
#define N2_(i) ((i) / 5 * 5 + ((i) + 2) % 5)
template <int PK = 1> NI void fw8(const V *R x, V k0, V k1, V k2, V *R o) {
    V A[25], B[25];
    UN for (int i = 0; i < 25; i++) A[i] = x[i];
    A[0] = vx(A[0], k0);
    lin(A, 1, B, 1);
    UN for (int i = 0; i < 25; i++) A[i] = vx3(B[i], B[N2_(i)], gm(B[N1(i)], B[N2_(i)]));
    A[0] = vx(A[0], k1);
    lin(A, 1, B, 1);
    UN for (int i = 0; i < 25; i++) A[i] = vx3(B[i], B[N2_(i)], gm(B[N1(i)], B[N2_(i)]));
    A[0] = vx(A[0], k2);
    if (PK)
        pack(A, o);
    else {
        UN for (int i = 0; i < 25; i++) o[i] = A[i];
    }
}
template <int J = 0> NI void bk8(const V *R y, V *R o, const V *R f = 0) {
    V X[25], A[25];
    UN for (int r = 0; r < 25; r += 5) {
        V c[5];
        UN for (int i = 0; i < 5; i++) c[i] = vx3(y[r + i], y[N2_(r + i)], gm(y[N1(r + i)], y[N2_(r + i)]));
        UN for (int i = 0; i < 5; i++) X[r + i] = vx3(y[r + i], c[(i + 2) % 5], gm(y[N1(r + i)], c[(i + 2) % 5]));
    }
    linv(X, 1, A);
    if (J) {
        UN for (int i = 0; i < 25; i++) A[i] = vx(A[i], f[i]);
    }
    pack(A, o);
}
AI V kc1(V x, int e) {
    V r = ZV;
    UN for (int s = 0; s < 4; s++) r = _mm512_ternarylogic_epi64(r, RB[s][e], pb(_mm512_set1_epi8(s), x), 0x78);
    return r;
} // round constants from the phase entries
// ---- over K: x[0..24] state, x[25] = 4 phase entries, 16 hints, selector. Symbols P: 0..63 | 64..71 | 72..135 |
// 136..143, Pr 144..
#define NPR 46 // product symbols a row; the node's own checks use two
#define NTY 4
enum {
    PX_ = 144 + NPR,
    P1_ = PX_ + 5,
    PU_,
    P0_ = PU_ + NTY,
    MS,
    KK = 1621
}; // PX_: 4 packs of sel (Bk left + Bk right); sel = index 1620; P0_ is zero
#define ML25 0x1fffff
#define MC25 0x10000f
NI void kcs(const KQ *R x, KQ *R k) {
    for (int p = 0; p < 16; p++) {
        V s = x[25].p[p];
        UN for (int e = 0; e < 3; e++) k[e].p[p] = kc1(s, e);
    }
}
template <int F> NI void linK(const KQ *A, const KQ *k, KQ *B) {
    for (int p = 0; p < 16; p++) {
        V a[25];
        UN for (int i = 0; i < 25; i++) a[i] = A[F ? i : (i + 25) % 30].p[p];
        a[0] = vx(a[0], k->p[p]);
        lin(a, 1, B->p + p, 17);
    }
}
static char *pf_;
static KQ GB_[30];
#define PF(n)                                                                    \
    if (pf_) {                                                                   \
        for (int i_ = 0; i_ < n; i_++) _mm_prefetch(pf_ + 64 * i_, _MM_HINT_T1); \
        pf_ += 64 * n;                                                           \
    }
template <int F> NI void packK(const KQ *B, const KQ *k, KV *R o) {
    KV h, c, m, t;
    for (int p = 0; p < 16; p++) {
        V a[25], r[4];
        if (F) {
            UN for (int i = 0; i < 25; i++) a[i] = B[(i + 25) % 30].p[p];
            a[0] = vx(a[0], k->p[p]);
        } else
            linv(B->p + p, 17, a);
        pack(a, r);
        o[0].p[p] = p2(r[0], PE, r[1]);
        h.p[p] = p2(r[0], PO, r[1]);
        c.p[p] = r[2];
        o[1].p[p] = pz(15, MLo, r[3]);
        m.p[p] = pz(15, MLo, _mm512_bsrli_epi128(r[3], 8));
    }
    muly<2>(&h, &t);
    ka(o, &t);
    muly<2>(&m, &h);
    km(&c, &EB, &t);
    V s = h16(t.p);
    UN for (int p = 0; p < 16; p++) o[1].p[p] =
        vx3(o[1].p[p], h.p[p], pz(0xf0, _mm512_add_epi8(CI, _mm512_set1_epi8(p)), s));
}
AI void chiK(KQ *B) {
    for (int r = 0; r < 25; r += 5)
        for (int i = 0; i < 5; i++) {
            PF(11) kmuv(B[r + (i + 1) % 5].p, B[r + (i + 2) % 5].p, B[r + i].p, B[(r + 25) % 30 + i].p);
        }
}
NI void fwK(const KQ *R x, KV *R o) {
    KQ *B = GB_, k[3];
    kcs(x, k);
    linK<1>(x, k, B);
    chiK(B);
    linK<0>(B, k + 1, B);
    chiK(B);
    packK<1>(B, k + 2, o);
}
NI void bkK(const KQ *R y, KV *R o) {
    KQ *X = GB_, c;
    for (int r = 0; r < 25; r += 5)
        for (int i = 0; i < 5; i++) {
            kmuv(y[r + (i + 3) % 5].p, y[r + (i + 4) % 5].p, y[r + (i + 2) % 5].p, c.p);
            kmuv(y[r + (i + 1) % 5].p, c.p, y[r + i].p, X[r + i].p);
        }
    packK<0>(X, 0, o);
    km((KV *)y, (KV *)(y + 1), (KV *)&c);
    UN for (int p = 0; p < 16; p++) o[1].p[p] = vx(o[1].p[p], pz(((1ULL << NPR) - 1) << 8, ROT[8], c.p[p]));
}
NI void muxK(const KQ *R y, KV *R o) {
    KV a, b;
    km(o, &T8, &b);
    UN for (int p = 0; p < 16; p++) {
        V x = b.p[p];
        x = vx(x, _mm512_shuffle_i64x2(x, x, 0x4e));
        x = vx(x, _mm512_srli_epi64(x, 32));
        x = vx(x, _mm512_srli_epi64(x, 16));
        a.p[p] = pz(15ULL << (8 + NPR), XI, vx(x, _mm512_srli_epi64(x, 8)));
    }
    a.p[0] = vx(a.p[0], bits(1ULL << (12 + NPR)));
    kms(&a, kget((KV *)(y + 25), 20), &b);
    ka(o + 1, &b);
}
static void s2a(const KV *s, K *o) {
    kv2aos(s, o);
    kv2aos(s + 1, o + 64);
    kv2aos(s + 2, o + 72);
    kv2aos(s + 3, o + 136);
} // o[200]
static void a2s(const K *a, KV *s) {
    KV t;
    aos2kv(a, s);
    aos2kv(a + 64, &t);
    kmz(&t, 255, s + 1);
    aos2kv(a + 72, s + 2);
    aos2kv(a + 136, &t);
    kmz(&t, (1ULL << (13 + NPR)) - 1, s + 3);
}
static void sym(const KV *v, KV *s) {
    static KQ x[26];
    for (int i = 0; i < 26; i++) *(KV *)(x + i) = v[i];
    fwK(x, s);
    bkK(x, s + 2);
    muxK(x, s + 2);
}
typedef unsigned __int128 u128;
NI void lm_inv(const K *col, K *inv) {
    KV a[4];
    aos2kv(col, a);
    aos2kv(col + 64, a + 2);
    a[1] = EP[0];
    a[3] = EP[1];
    V *x = a->p, *y = a[2].p, rv = _mm512_set1_epi64(0x0102040810204080ULL);
    alignas(64) u8 pv[128];
    u64 f0 = ~0ULL, f1 = ~0ULL;
    for (int p = 0; p < 16; p++) {
        V u = x[p], v = y[p], c = ZV, d = ZV;
        u64 ix = 0;
        for (int i = 0; i < 8; i++) {
            V b = _mm512_set1_epi8(1 << i);
            u64 m = _mm512_test_epi8_mask(u, b), n = _mm512_test_epi8_mask(v, b);
            int k = m & f0 ? __builtin_ctzll(m & f0) : 64 + __builtin_ctzll(n & f1 | 1ULL << 63);
            u64 o = 1ULL << (k & 63), o0 = k < 64 ? o : 0, o1 = o ^ o0;
            f0 &= ~o0;
            f1 &= ~o1;
            pv[8 * p + i] = k;
            ix = ix << 8 | k;
            V j = _mm512_set1_epi8(k), s = p2(u, j, v), t = vx(p2(c, j, d), b), M = _mm512_movm_epi8(m & ~o0),
              N = _mm512_movm_epi8(n & ~o1);
            u = _mm512_ternarylogic_epi64(u, M, s, 0x78);
            v = _mm512_ternarylogic_epi64(v, N, s, 0x78);
            c = _mm512_ternarylogic_epi64(c, M, t, 0x78);
            d = _mm512_ternarylogic_epi64(d, N, t, 0x78);
        }
        V j = _mm512_set1_epi64(ix);
        for (int q = p + 1; q < 32; q++) {
            V m = GA(rv, p2(x[q], j, y[q]));
            x[q] = vx(x[q], GA(c, m));
            y[q] = vx(y[q], GA(d, m));
        }
    }
    for (int h = 0; h < 2; h++) {
        V j = VL(pv + 64 * h);
        for (int p = 0; p < 16; p++) x[p] = p2(x[16 + p], j, y[16 + p]);
        kv2aos(a, inv + 64 * h);
    }
}
AI V mats(V c) { return _mm512_shuffle_epi8(t8(c), _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607)); }
struct alignas(64) LM {
    u64 m[16][16];
}; // F2-linear map K -> K from its 128 columns
static void lmk(const KV *X, LM *M) {
    for (int p = 0; p < 16; p++) VS(M->m[p], mats(X[0].p[p])), VS(M->m[p] + 8, mats(X[1].p[p]));
}
NI void lmap(const LM *M, const KV *R y, KV *R o) {
    V x[16];
    UN for (int p = 0; p < 16; p++) x[p] = y->p[p];
    for (int q = 0; q < 16; q++) {
        V a = ZV;
        UN for (int p = 0; p < 16; p += 2) a = vx3(a, af(x[p], M->m[q][p]), af(x[p + 1], M->m[q][p + 1]));
        o->p[q] = a;
    }
}
// o[k] += sum_i w_i bit_k(x_i), k<128
NI void bsum(const KV *x, const KV *w, KV *o) {
    alignas(64) u64 m[16][8];
    for (int p = 0; p < 16; p++) VS(m[p], mats(w->p[p]));
    for (int h = 0; h < 2; h++) {
        V a[8], b[8];
        UN for (int p = 0; p < 8; p++) a[p] = t8(x->p[8 * h + p]);
        tq8(a, b);
        for (int q = 0; q < 16; q++) {
            V s = o[h].p[q];
            UN for (int i = 0; i < 8; i += 2) s = vx3(s, af(b[i], m[q][i]), af(b[i + 1], m[q][i + 1]));
            o[h].p[q] = s;
        }
    }
}
NI void k4n(K *a, int m, int base, int inv) {
    for (int j = 0; j < m; j++) {
        int k = inv ? j : m - 1 - j;
        if (k < 2) {
            V sw = k ? _mm512_set_epi64(3, 2, 1, 0, 7, 6, 5, 4) : _mm512_set_epi64(5, 4, 7, 6, 1, 0, 3, 2);
            u8 hi = k ? 0xf0 : 0xcc;
            for (int s = 0; s < (1 << m); s += 4) {
                V x = VL(a + s),
                  t = k ? _mm512_set1_epi8(WB[(base + s) >> 1])
                        : _mm512_inserti64x4(_mm512_set1_epi8(WB[base + s]), _mm256_set1_epi8(WB[base + s + 2]), 1);
                if (inv) x = vx(x, _mm512_maskz_permutexvar_epi64(hi, sw, x));
                x = vx(x, gm(t, _mm512_maskz_permutexvar_epi64(~hi, sw, x)));
                if (!inv) x = vx(x, _mm512_maskz_permutexvar_epi64(hi, sw, x));
                VS(a + s, x);
            }
        } else
            for (int s = 0; s < (1 << m); s += 2 << k) {
                V t = _mm512_set1_epi8(WB[(base + s) >> k]);
                for (int i = s; i < s + (1 << k); i += 4) {
                    V x = VL(a + i), y = VL(a + i + (1 << k));
                    if (inv) y = vx(y, x);
                    x = vx(x, gm(t, y));
                    if (!inv) y = vx(y, x);
                    VS(a + i, x);
                    VS(a + i + (1 << k), y);
                }
            }
    }
}
static void ev256(const KV *c, KV *o) {
    K a[256];
    kv2aos(c, a);
    kv2aos(c + 1, a + 64);
    memcpy(a + 128, a, 2048);
    k4n(a, 7, 0, 0);
    k4n(a + 128, 7, 128, 0);
    for (int i = 0; i < 4; i++) aos2kv(a + 64 * i, o + i);
}
static void itft(K *a, int n, int base) {
    int k = 0;
    while ((2 << k) <= n) k++;
    int h = 1 << k;
    knb(a, k, base, 1);
    if (n == h) return;
    K t[512];
    memcpy(t, a, 16 * h);
    knb(t, k, base + h, 0);
    for (int i = h; i < n; i++) a[i] = kx(a[i], t[i - h]);
    itft(a + h, n - h, base + h);
    for (int i = h; i < n; i++) a[i - h] = kx(a[i - h], kb16(a[i], WB[base >> k]));
}
static void xb(int pos, int n, u16 *X) {
    X[0] = 1;
    for (int i = 0; (1 << i) < n; i++) {
        u16 s = WB[pos >> i];
        for (int j = 0; j < (1 << i) && (1 << i) + j < n; j++) X[(1 << i) + j] = b16(X[j], s);
    }
}
static u8 TRB[65536];
static u64 TRM[2];
static void a_init() {
    f_init();
    XI = mkv([](int i) { return 8 * (i - 8 - NPR); });
    PE = mkv([](int i) { return 2 * i; });
    PO = mkv([](int i) { return 2 * i + 1; });
    IL = mkv([](int i) { return (i >> 1) + 64 * (i & 1); });
    IH = mkv([](int i) { return 32 + (i >> 1) + 64 * (i & 1); });
    MLo = mkv([](int i) { return 16 * i; });
    CI = mkv([](int i) { return 16 * (i - 4); });
    I9 = mkv([](int i) { return i / 9; });
    I9H = mkv([](int i) { return i / 9 * 8 + i % 9; });
    IO_ = mkv([](int i) { return i; });
    I8 = mkv([](int i) { return i >> 3; });
    I4 = mkv([](int i) { return i >> 2; });
    for (int s = 0; s < 4; s++)
        for (int e = 0; e < 3; e++) RB[s][e] = _mm512_movm_epi8(RCi(3 * s + e));
    for (int j = 0; j < 128; j++) {
        u128 e = (u128)1 << j;
        K k;
        memcpy(&k, &e, 16);
        kset(EP + (j >> 6), j & 63, k);
    }
    for (int z = 0; z < 64; z++)
        kset(&EB, z, tau(z & 15)), kset(&T8, z, tau(2 * (z & 7))), kset(&T4, z, tau(2 * (z & 3)));
    for (int h = 0; h < 2; h++) {
        EPC[0][h] = EP[h];
        for (int j = 1; j < 16; j++) km(&EPC[j - 1][h], &EPC[j - 1][h], &EPC[j][h]);
        for (int a = 0; a < 64; a++)
            for (int z = 0; z < 64; z++) kset(&EPF[h][a], z, kget(&EPC[z & 15][h], a));
    }
    for (int x = 0; x < 65536; x++) {
        u16 s = 0, y = x;
        for (int i = 0; i < 16; i++) s ^= y, y = b16(y, y);
        TRB[x] = s;
    }
    for (int u = 0; u < 16; u++) TRM[u >> 3] |= (u64)TRB[1 << u] << (56 + (u & 7));
    for (int x = 1; x < 65536; x++) {
        int m = 0;
        for (int u = 0; u < 16; u++) m |= TRB[b16(x, 1 << u)] << u;
        if (!(m & (m - 1))) DU[__builtin_ctz(m)] = x;
    }
    for (int k = 0; k < 4; k++) {
        u8 c[8];
        for (int u = 0; u < 8; u++) c[u] = DU[8 * (k & 1) + u] >> (8 * (k >> 1));
        DM[k] = mcols(c);
    }
}
