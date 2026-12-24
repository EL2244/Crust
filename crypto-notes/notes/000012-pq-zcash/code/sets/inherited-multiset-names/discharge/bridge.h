// Proves the integer sums sum_i a_i nib(i,j)=s_j in a binary field, by moving them into the exponent of a fixed element
// of GF(2^192). The products are checked by GKR on a tree of arity 4.
#include "field.h"
static int c, rn;
static long J, Rn;
static u8 *nib;
static u64 *bw;
static W *Tb;
static F *gam; // Tb[2i..]: gam_i^n
static double tm[16];
static double t_;
#define TK(i)             \
    {                     \
        double u = now(); \
        tm[i] = u - t_;   \
        t_ = u;           \
    }
I W lk(const W *t, V x) {
    return (W){_mm512_permutex2var_epi64(t[0].a, x, t[1].a), _mm512_permutex2var_epi64(t[0].b, x, t[1].b),
               _mm512_permutex2var_epi64(t[0].c, x, t[1].c)};
}
I V ix(const u8 *p) { return _mm512_cvtepu8_epi64(_mm_loadl_epi64((__m128i *)p)); }
static F rnd4(T *t, F *cl, F r, F ri, F h0, F h2, F h3, F h4, int d) {
    F h[4] = {fa(fm(fa(*cl, h0), ri), fa(h2, fa(h3, h4))), h2, h3, h4};
    msg(t, h, 24 * d);
    F x = coin(t), y = h[d - 1];
    for (int i = d - 2; i >= 0; i--) y = fa(fm(y, x), h[i]);
    *cl = fa(fm(y, x), h0);
    return x;
}
static F vr(T *t, F *cl, F r, int d) {
    F h[4];
    msg(t, h, 24 * d);
    F x = coin(t), s = h[0], y = h[d - 1];
    for (int i = 1; i < d; i++) s = fa(s, h[i]);
    for (int i = d - 2; i >= 0; i--) y = fa(fm(y, x), h[i]);
    *cl = fa(fa(*cl, fm(r, s)), fm(y, x));
    return x;
}
#define CORE(a0, b0, a1, b1, a2, b2, a3, b3)                                                               \
    W p0 = mul(a0, a1), p2 = mul(ad(a0, b0), ad(a1, b1)), p1 = ad3(mul(b0, b1), p0, p2), q0 = mul(a2, a3), \
      q2 = mul(ad(a2, b2), ad(a3, b3)), q1 = ad3(mul(b2, b3), q0, q2);
I W my(W x) { return (W){x.c, x.a ^ x.c, x.b}; }
#define M5(m, C)                                                            \
    {                                                                       \
        W py = ad(p0, my(ad(p1, my(p2)))), qy = ad(q0, my(ad(q1, my(q2)))); \
        m(C, p0, q0);                                                       \
        m(C + 1, p2, q2);                                                   \
        m(C + 2, py, qy);                                                   \
        m(C + 3, ad3(py, p1, p2), ad3(qy, q1, q2));                         \
    }
static F iy, iy1, iyy, y4;
static const F YY = {0, 1, 0};
#define FIN(S, CL, RI)                                                                         \
    F h0 = hs(rm(S[0])), h4 = hs(rm(S[1])), A_ = fm(iy, fa(fa(hs(rm(S[2])), h0), fm(y4, h4))), \
      B_ = fa(A_, fm(iy1, fa(fa(hs(rm(S[3])), h0), fm(fa(y4, ONE), h4)))),                     \
      h3 = fm(iyy, fa(fa(A_, fm(YY, B_)), fa(fa(fm(fa(CL, h0), RI), h4), B_))), h2 = fa(B_, h3);
static W wl[1 << 9], wi[1 << 9];
static F wh[1 << 17];
// flat sumcheck, top variable first; pre=1: a[0] already times eq(r[0..LO))
static void sc4(T *t, W *a[4], int m, int LO, int pre, F *r, F *ri, F *cl, F *x, int d, F e[4]) {
    long B = 1L << (LO - 3);
    if (m > LO) {
        if (!pre) {
            eqv(r, LO, wl);
            for (long i = 0; i < 1L << (m - 3); i++) a[0][i] = mul(a[0][i], wl[i & (B - 1)]);
        }
        W y;
        int bd = 0;
        for (int k = m - 1; k >= LO; k--) {
            long h = 1L << (k - 3);
            eqs(r + LO, k - LO, wh);
            W S[5];
            memset(S, 0, sizeof S);
            for (long j = 0; j < h / B; j++) {
                W C[5];
                memset(C, 0, sizeof C);
                if (bd)
                    for (int q = 0; q < 4; q++) {
                        W *p = a[q] + j * B;
                        for (long i = 0; i < B; i++) {
                            p[i] = ad(p[i], mul(ad(p[i], p[i + 2 * h]), y));
                            p[i + h] = ad(p[i + h], mul(ad(p[i + h], p[i + 3 * h]), y));
                        }
                    }
                for (long i = j * B; i < (j + 1) * B; i++) {
                    CORE(a[0][i], a[0][i + h], a[1][i], a[1][i + h], a[2][i], a[2][i + h], a[3][i], a[3][i + h])
                    M5(mac, C)
                }
                W w = bc(wh[j]);
                for (int q = 0; q < 4; q++) mac(S + q, rm(C[q]), w);
            }
            FIN(S, *cl, ri[k]) x[k] = rnd4(t, cl, r[k], ri[k], h0, h2, h3, h4, d);
            y = bc(x[k]);
            bd = 1;
        }
        for (int q = 0; q < 4; q++)
            for (long i = 0; i < B; i++) a[q][i] = ad(a[q][i], mul(ad(a[q][i], a[q][i + B]), y));
        F u[16], v[16];
        for (int i = 0; i < LO; i++) u[i] = fa(r[i], ONE);
        binv(u, LO, v);
        F s[8];
        for (int i = 0; i < 8; i++) {
            s[i] = ONE;
            for (int b = 0; b < 3; b++) s[i] = fm(s[i], i >> b & 1 ? ri[b] : v[b]);
            put(wi, i, s[i]);
        }
        for (int b = 3; b < LO; b++) {
            long h = 1L << (b - 3);
            for (long i = 0; i < h; i++) {
                wi[i + h] = mul(wi[i], bc(ri[b]));
                wi[i] = mul(wi[i], bc(v[b]));
            }
        }
        for (long i = 0; i < B; i++) a[0][i] = mul(a[0][i], wi[i]);
        m = LO;
    }
    for (int k = m - 1; k >= 3; k--) {
        long h = 1L << (k - 3);
        eqv(r, k, wl);
        W S[5];
        memset(S, 0, sizeof S);
        for (long i = 0; i < h; i++) {
            W u = mul(a[0][i], wl[i]), v = mul(a[0][i + h], wl[i]);
            CORE(u, v, a[1][i], a[1][i + h], a[2][i], a[2][i + h], a[3][i], a[3][i + h]) M5(mac, S)
        }
        FIN(S, *cl, ri[k]) x[k] = rnd4(t, cl, r[k], ri[k], h0, h2, h3, h4, d);
        W y = bc(x[k]);
        for (int q = 0; q < 4; q++)
            for (long i = 0; i < h; i++) a[q][i] = ad(a[q][i], mul(ad(a[q][i], a[q][i + h]), y));
    }
    W z[4] = {a[0][0], a[1][0], a[2][0], a[3][0]};
    for (int k = 2; k >= 0; k--) {
        int h = 1 << k;
        F s[4];
        eqs(r, k, s);
        W w, b[4], S[5];
        memset(&w, 0, 192);
        memset(b, 0, sizeof b);
        memset(S, 0, sizeof S);
        for (int i = 0; i < h; i++) {
            put(&w, i, s[i]);
            for (int q = 0; q < 4; q++) put(b + q, i, get(z + q, i + h));
        }
        W u = mul(z[0], w), v = mul(b[0], w);
        CORE(u, v, z[1], b[1], z[2], b[2], z[3], b[3])
        M5(mac, S) FIN(S, *cl, ri[k]) x[k] = rnd4(t, cl, r[k], ri[k], h0, h2, h3, h4, d);
        for (int q = 0; q < 4; q++) z[q] = ad(z[q], mul(ad(z[q], b[q]), bc(x[k])));
    }
    for (int q = 0; q < 4; q++) e[q] = get(z + q, 0);
}
static int endl(T *t, F *e, int d, F *cl, F *x, int m) {
    msg(t, e, 24 * d);
    F p = fm(e[0], e[1]);
    if (d == 4) p = fm(p, fm(e[2], e[3]));
    int ok = fe(p, *cl);
    F s = coin(t);
    x[m] = s;
    F u = fa(e[0], fm(s, fa(e[0], e[1])));
    if (d == 4) {
        F s2 = fm(s, s), v = fa(e[2], fm(s, fa(e[2], e[3])));
        x[m + 1] = s2;
        u = fa(u, fm(s2, fa(u, v)));
    }
    *cl = u;
    return ok;
}
static W *Lv[12], *Ab[4], *one_, *acc, *DT, *BT;
static U *au;
static __m256i *byt;
static void galloc() {
    iy = fi(YY);
    iy1 = fi(fa(YY, ONE));
    iyy = fm(iy, iy1);
    y4 = fm(fm(YY, YY), fm(YY, YY));
    long n = Rn * J / 8 / 4;
    for (int l = 1; n >= J / 8; l++, n /= 4) Lv[l] = aligned_alloc(64, n * 192);
    for (int q = 0; q < 4; q++) Ab[q] = aligned_alloc(64, Rn * J / 64 * 192);
    one_ = aligned_alloc(64, J / 8 * 192 * 2);
    acc = aligned_alloc(64, J / 16 * 4 * 192);
    au = aligned_alloc(64, J / 8 * 5 * 384);
    Tb = aligned_alloc(64, Rn * 384);
    DT = aligned_alloc(64, Rn / 2 * 192);
    BT = aligned_alloc(64, Rn / 2 * 192);
    byt = aligned_alloc(64, J / 8 * 256 * 32);
    gam = malloc(Rn * 24);
}
static void wsum(U *A, long n, F *r, int nv, W S[5]) {
    memset(S, 0, 5 * 192);
    eqv(r, nv, wl);
    for (long j = 0; j < n; j++)
        for (int q = 0; q < 4; q++) mac(S + q, ru(A[j * 5 + q]), wl[j]);
}
static void gprove(T *t, F *pt, F *dv, F *bv) {
    long JV = J / 8;
    for (long i = 0; i < Rn; i += 8) {
        W p[16];
        for (int u = 0; u < 8; u++) put(p + 1, u, gam[i + u]);
        p[0] = bc(ONE);
        for (int n = 2; n < 16; n++) p[n] = mul(p[n / 2], p[n - n / 2]);
        for (int u = 0; u < 8; u++)
            for (int n = 0; n < 16; n++) put(Tb + 2 * (i + u), n, get(p + n, u));
    }
    TK(4)
    long R4 = Rn / 4;
    for (long i = 0; i < R4; i++)
        for (long j = 0; j < JV; j++) {
#define LK(r) lk(Tb + 2 * (r), ix(nib + (r) * J + 8 * j))
            Lv[1][i * JV + j] = mul(mul(LK(i), LK(i + R4)), mul(LK(i + 2 * R4), LK(i + 3 * R4)));
        }
    int l = 1;
    long n = R4 * JV;
    while (n / 4 > JV) {
        n /= 4;
        W *p = Lv[l];
        for (long i = 0; i < n; i++) Lv[l + 1][i] = mul(mul(p[i], p[i + n]), mul(p[i + 2 * n], p[i + 3 * n]));
        l++;
    }
    TK(5)
    F r[32], ri[32], x[32], e[4], cl = ONE;
    r[0] = coin(t);
    for (int i = 1; i < c; i++) r[i] = fm(r[i - 1], r[i - 1]);
    int m = c;
    for (; l >= 1; l--) {
        int d = (rn & 1) && m == c ? 2 : 4;
        long h = 1L << (m - 3);
        W *a[4] = {Lv[l], Lv[l] + h, Lv[l] + 2 * h, Lv[l] + 3 * h};
        if (d == 2) {
            a[2] = one_;
            a[3] = one_ + JV;
            for (long i = 0; i < 2 * JV; i++) one_[i] = bc(ONE);
        }
        binv(r, m, ri);
        sc4(t, a, m, m < 9 ? m : 9, 0, r, ri, &cl, x, d, e);
        endl(t, e, d, &cl, x, m);
        m += d / 2;
        memcpy(r, x, sizeof r);
    }
    TK(6) {
        binv(r, m, ri);
        long R8 = Rn / 8;
        int k = m - 1;
        eqv(r, c, wl);
        eqs(r + c, k - c, wh);
        W S[5];
        memset(S, 0, sizeof S); // layer over nibble values, round 1 from tables
        memset(au, 0, JV * 5 * 384);
        for (long j0 = 0; j0 < JV; j0 += 16)
            for (long i = 0; i < R8; i++) {
                W w = bc(wh[i]), A[2] = {mul(Tb[2 * i], w), mul(Tb[2 * i + 1], w)},
                  B[2] = {mul(Tb[2 * (i + R8)], w), mul(Tb[2 * (i + R8) + 1], w)};
                for (long j = j0; j < j0 + 16; j++) {
                    W u = lk(A, ix(nib + i * J + 8 * j)), v = lk(B, ix(nib + (i + R8) * J + 8 * j)),
                      a1 = LK(i + 2 * R8), b1 = LK(i + 3 * R8), a2 = LK(i + 4 * R8), b2 = LK(i + 5 * R8),
                      a3 = LK(i + 6 * R8), b3 = LK(i + 7 * R8);
                    CORE(u, v, a1, b1, a2, b2, a3, b3) U *C = au + j * 5;
                    M5(macl, C)
                }
            }
        wsum(au, JV, r, c, S);
        FIN(S, cl, ri[k]) x[k] = rnd4(t, &cl, r[k], ri[k], h0, h2, h3, h4, 4);
        W y = bc(x[k]), y1 = bc(fa(x[k], ONE));
        for (int q = 0; q < 4; q++)
            for (long i = 0; i < R8; i++) {
                long i0 = i + 2 * q * R8, i1 = i0 + R8;
                W A[2] = {mul(Tb[2 * i0], y1), mul(Tb[2 * i0 + 1], y1)},
                  B[2] = {mul(Tb[2 * i1], y), mul(Tb[2 * i1 + 1], y)};
                W *o = Ab[q] + i * JV;
                if (q)
                    for (long j = 0; j < JV; j++)
                        o[j] = ad(lk(A, ix(nib + i0 * J + 8 * j)), lk(B, ix(nib + i1 * J + 8 * j)));
                else
                    for (long j = 0; j < JV; j++)
                        o[j] = mul(wl[j], ad(lk(A, ix(nib + i0 * J + 8 * j)), lk(B, ix(nib + i1 * J + 8 * j))));
            }
        sc4(t, Ab, m - 1, c, 1, r, ri, &cl, x, 4, e);
        endl(t, e, 4, &cl, x, m);
        m += 2;
        memcpy(r, x, sizeof r);
    }
    TK(7)
    binv(r, m, ri);
    eqs(r + c, rn, wh);
    long JW = J / 64; // bottom
    {
        memset(acc, 0, J / 16 * 4 * 192);
        for (long i = 0; i < Rn; i++) {
            W w = bc(wh[i]), A[2] = {mul(Tb[2 * i], w), mul(Tb[2 * i + 1], w)}, D[2] = {A[0], ad(A[0], A[1])};
#define MO(v)                                                                \
    v = _mm512_mask_xor_epi64(v, 0xaa, v, _mm512_bslli_epi128(v, 8));        \
    v = _mm512_mask_xor_epi64(v, 0xcc, v, _mm512_shuffle_i64x2(v, v, 0xa0)); \
    v = _mm512_mask_xor_epi64(v, 0xf0, v, _mm512_shuffle_i64x2(v, v, 0x44));
            MO(D[0].a) MO(D[0].b) MO(D[0].c) MO(D[1].a) MO(D[1].b) MO(D[1].c) u64 *d = (u64 *)D;
            for (long j = 0; j < JW; j++) {
                u32 a[4], b[4];
                for (int k = 0; k < 4; k++) {
                    u64 u = bw[(i * 4 + k) * JW + j];
                    a[k] = _pext_u64(u, 0x5555555555555555ULL);
                    b[k] = a[k] ^ _pext_u64(u, 0xaaaaaaaaaaaaaaaaULL);
                }
                u32 u0 = a[0] & a[1], u2 = b[0] & b[1], u1 = a[0] & b[1] ^ a[1] & b[0], v0 = a[2] & a[3],
                    v2 = b[2] & b[3], v1 = a[2] & b[3] ^ a[3] & b[2];
                u32 M[17] = {u2 & v2,
                             u1 & v2 ^ u2 & v1,
                             u2 & b[2],
                             u2 & b[3],
                             v2 & b[0],
                             v2 & b[1],
                             u0 & v2 ^ u1 & v1 ^ u2 & v0,
                             u1 & b[2] ^ u2 & a[2],
                             u1 & b[3] ^ u2 & a[3],
                             v1 & b[0] ^ v2 & a[0],
                             v1 & b[1] ^ v2 & a[1],
                             u2,
                             v2,
                             b[0] & b[2],
                             b[1] & b[2],
                             b[0] & b[3],
                             b[1] & b[3]};
                for (int s = 0; s < 4; s++) {
                    W *o = acc + (j * 4 + s) * 4;
                    u8 *mk = (u8 *)M + s;
                    o[0] =
                        ad(o[0],
                           lk(A, _mm512_cvtepu16_epi64(_mm_loadu_si128((__m128i *)(nib + i * J + j * 64 + s * 16)))));
#define MX(z, n, S)                                                          \
    {                                                                        \
        __mmask8 k_ = mk[4 * n];                                             \
        u64 *p = d + (S >> 3) * 24 + (S & 7);                                \
        z.a = _mm512_mask_xor_epi64(z.a, k_, z.a, _mm512_set1_epi64(p[0]));  \
        z.b = _mm512_mask_xor_epi64(z.b, k_, z.b, _mm512_set1_epi64(p[8]));  \
        z.c = _mm512_mask_xor_epi64(z.c, k_, z.c, _mm512_set1_epi64(p[16])); \
    }
                    W z4 = o[3], z3 = o[2], z2 = o[1];
                    MX(z4, 0, 15)
                    MX(z3, 1, 15)
                    MX(z2, 6, 15)
                    MX(z3, 2, 7)
                    MX(z2, 7, 7)
                    MX(z3, 3, 11)
                    MX(z2, 8, 11) MX(z3, 4, 13) MX(z2, 9, 13) MX(z3, 5, 14) MX(z2, 10, 14) MX(z2, 11, 3) MX(z2, 12, 12)
                        MX(z2, 13, 5) MX(z2, 14, 6) MX(z2, 15, 9) MX(z2, 16, 10) o[3] = z4;
                    o[2] = z3;
                    o[1] = z2;
                }
            }
        }
        eqv(r + 1, c - 1, wl);
        W S[4];
        memset(S, 0, sizeof S);
        for (long j = 0; j < J / 16; j++)
            for (int q = 0; q < 4; q++) mac(S + q, acc[j * 4 + q], wl[j]);
        x[0] = rnd4(t, &cl, r[0], ri[0], hs(rm(S[0])), hs(rm(S[1])), hs(rm(S[2])), hs(rm(S[3])), 4);
    }
    TK(8)
#define DL(i, k) fa(get(Tb + 2 * (i), 1 << (k)), ONE)
    {
        F e1[4] = {ZERO, fa(x[0], ONE), x[0], ONE};
        W E0[2], E1[2], E01[2];
        for (int n = 0; n < 16; n++) {
            put(E0, n, e1[n & 3]);
            put(E1, n, e1[n >> 2]);
            put(E01, n, fm(e1[n & 3], e1[n >> 2]));
        }
        memset(au, 0, J / 32 * 5 * 384);
        V sh = _mm512_setr_epi64(0, 4, 8, 12, 16, 20, 24, 28);
        for (long i = 0; i < Rn; i++) {
            F d0 = DL(i, 0), d1 = DL(i, 1), d2 = DL(i, 2), d3 = DL(i, 3), w = wh[i],
              d01 = fa(fa(get(Tb + 2 * i, 3), ONE), fa(d0, d1)), d23 = fa(fa(get(Tb + 2 * i, 12), ONE), fa(d2, d3));
            W P[2], Q[2], P2[2], Q2[2], w0 = mul(E0[0], bc(fm(w, d0))), w2 = mul(E0[0], bc(d2)), b1 = bc(fm(w, d1)),
                                        b01 = bc(fm(w, d01));
            for (int s = 0; s < 2; s++) {
                Q[s] = mul(E01[s], b01);
                P[s] = ad(ad3(Q[s], w0, mul(E1[s], b1)), bc(w));
                Q2[s] = mul(E01[s], bc(d23));
                P2[s] = ad(ad3(Q2[s], w2, mul(E1[s], bc(d3))), bc(ONE));
            }
            for (long j = 0; j < JW; j++) {
                u64 *b = bw + i * 4 * JW + j, m3 = 0x3333333333333333ULL, lo = b[0] & m3 | (b[JW] & m3) << 2,
                    hi = b[0] >> 2 & m3 | b[JW] & ~m3, l2 = b[2 * JW] & m3 | (b[3 * JW] & m3) << 2,
                    g2 = b[2 * JW] >> 2 & m3 | b[3 * JW] & ~m3;
                for (int s = 0; s < 2; s++) {
                    V i0 = _mm512_srlv_epi64(_mm512_set1_epi64(lo >> 32 * s), sh),
                      i1 = _mm512_srlv_epi64(_mm512_set1_epi64(hi >> 32 * s), sh),
                      i2 = _mm512_srlv_epi64(_mm512_set1_epi64(l2 >> 32 * s), sh),
                      i3 = _mm512_srlv_epi64(_mm512_set1_epi64(g2 >> 32 * s), sh);
                    W p0 = lk(P, i0), p2 = lk(Q, i0 ^ i1), p1 = ad3(lk(P, i1), p0, p2), q0 = lk(P2, i2),
                      q2 = lk(Q2, i2 ^ i3), q1 = ad3(lk(P2, i3), q0, q2);
                    U *C = au + (j * 2 + s) * 5;
                    M5(macl, C)
                }
            }
        }
        W S[5];
        if (c > 4) wsum(au, J / 32, r + 2, c - 2, S);
        FIN(S, cl, ri[1]) x[1] = rnd4(t, &cl, r[1], ri[1], h0, h2, h3, h4, 4);
    }
    TK(9) {
        F q4[4];
        eqs(x, 2, q4);
        W E[2];
        for (int n = 0; n < 16; n++) {
            F s = ZERO;
            for (int b = 0; b < 4; b++)
                if (n >> b & 1) s = fa(s, q4[b]);
            put(E, n, s);
        }
        memset(au, 0, J / 64 * 5 * 384);
        V sh = _mm512_setr_epi64(0, 8, 16, 24, 32, 40, 48, 56);
        for (long i = 0; i < Rn; i++) {
            W A[4][2];
            for (int k = 0; k < 4; k++) {
                F d = DL(i, k), o = ONE;
                if (!k) d = fm(d, wh[i]), o = wh[i];
                for (int s = 0; s < 2; s++) A[k][s] = ad(mul(E[s], bc(d)), bc(o));
            }
            for (long j = 0; j < JW; j++) {
                W a[4], b[4];
                for (int k = 0; k < 4; k++) {
                    V u = _mm512_srlv_epi64(_mm512_set1_epi64(bw[(i * 4 + k) * JW + j]), sh);
                    a[k] = lk(A[k], u);
                    b[k] = lk(A[k], _mm512_srli_epi64(u, 4));
                }
                CORE(a[0], b[0], a[1], b[1], a[2], b[2], a[3], b[3]) U *C = au + j * 5;
                M5(macl, C)
            }
        }
        W S[5];
        wsum(au, JW, r + 3, c - 3, S);
        FIN(S, cl, ri[2]) x[2] = rnd4(t, &cl, r[2], ri[2], h0, h2, h3, h4, 4);
        W y = bc(x[2]), Hi[2] = {mul(E[0], y), mul(E[1], y)}, Lo[2] = {ad(E[0], Hi[0]), ad(E[1], Hi[1])}, o1 = bc(ONE);
        for (long i = 0; i < Rn; i++)
            for (int k = 0; k < 4; k++) {
                W d = bc(DL(i, k)), *o = Ab[k] + i * JW;
                if (c > 8) {
                    W A[2] = {ad(mul(Lo[0], d), o1), ad(mul(Lo[1], d), o1)}, B[2] = {mul(Hi[0], d), mul(Hi[1], d)};
                    for (long j = 0; j < JW; j++) {
                        V u = _mm512_srlv_epi64(_mm512_set1_epi64(bw[(i * 4 + k) * JW + j]), sh);
                        o[j] = ad(lk(A, u), lk(B, _mm512_srli_epi64(u, 4)));
                    }
                } else
                    for (long j = 0; j < JW; j++) {
                        V u = _mm512_srlv_epi64(_mm512_set1_epi64(bw[(i * 4 + k) * JW + j]), sh);
                        o[j] = ad(o1, mul(d, ad(lk(Lo, u), lk(Hi, _mm512_srli_epi64(u, 4)))));
                    }
            }
        TK(10)
        sc4(t, Ab, m - 3, 9, 0, r + 3, ri + 3, &cl, x + 3, 4, e);
        endl(t, e, 4, &cl, x, m);
        m += 2;
        memcpy(r, x, sizeof r);
    }
    TK(11) {
        eqs(r, c, wh);
        for (long j = 0; j < JV; j++) {
            __m256i *o = byt + j * 256;
            o[0] = _mm256_setzero_si256();
            for (int b = 0; b < 8; b++) {
                F w = wh[j * 8 + b];
                __m256i y = _mm256_setr_epi64x(w.a, w.b, w.c, 0);
                for (int n = 0; n < 1 << b; n++) o[n + (1 << b)] = o[n] ^ y;
            }
        }
        for (long i = 0; i < Rn; i++)
            for (int k = 0; k < 4; k++) {
                u8 *p = (u8 *)(bw + (i * 4 + k) * JW);
                __m256i s = _mm256_setzero_si256();
                for (long j = 0; j < JV; j++) s ^= byt[j * 256 + p[j]];
                put(BT, k * Rn + i, (F){s[0], s[1], s[2]});
                put(DT, k * Rn + i, DL(i, k));
            }
        int v = rn + 2;
        F *q = r + c;
        binv(q, v, ri);
        cl = fa(cl, ONE);
        W *w = Ab[0];
        eqv(q, v - 1, w);
        for (int k = v - 1; k >= 3; k--) {
            long h = 1L << (k - 3);
            W S[2];
            memset(S, 0, sizeof S);
            for (long i = 0; i < h; i++) {
                mac(S, mul(DT[i], BT[i]), w[i]);
                mac(S + 1, mul(ad(DT[i], DT[i + h]), ad(BT[i], BT[i + h])), w[i]);
            }
            x[c + k] = rnd4(t, &cl, q[k], ri[k], hs(rm(S[0])), hs(rm(S[1])), ZERO, ZERO, 2);
            W y = bc(x[c + k]);
            for (long i = 0; i < h; i++) {
                DT[i] = ad(DT[i], mul(ad(DT[i], DT[i + h]), y));
                BT[i] = ad(BT[i], mul(ad(BT[i], BT[i + h]), y));
            }
            for (long i = 0; i < h / 2; i++) w[i] = ad(w[i], w[i + h / 2]);
        }
        F D[8], B[8], s[4];
        for (int i = 0; i < 8; i++) D[i] = get(DT, i), B[i] = get(BT, i);
        for (int k = 2; k >= 0; k--) {
            int h = 1 << k;
            eqs(q, k, s);
            F h0 = ZERO, h2 = ZERO;
            for (int i = 0; i < h; i++) {
                h0 = fa(h0, fm(s[i], fm(D[i], B[i])));
                h2 = fa(h2, fm(s[i], fm(fa(D[i], D[i + h]), fa(B[i], B[i + h]))));
            }
            F y = x[c + k] = rnd4(t, &cl, q[k], ri[k], h0, h2, ZERO, ZERO, 2);
            for (int i = 0; i < h; i++) {
                D[i] = fa(D[i], fm(y, fa(D[i], D[i + h])));
                B[i] = fa(B[i], fm(y, fa(B[i], B[i + h])));
            }
        }
        e[0] = D[0];
        e[1] = B[0];
        msg(t, e, 48);
        coin(t);
        *dv = D[0];
        *bv = B[0];
        memcpy(pt, x, sizeof x);
    }
    TK(12)
}
static int gverify(T *t, F *pt, F *dv, F *bv) {
    F r[32], x[32], e[4], cl = ONE;
    int ok = 1, m = c;
    r[0] = coin(t);
    for (int i = 1; i < c; i++) r[i] = fm(r[i - 1], r[i - 1]);
    while (m < c + rn) {
        int d = (rn & 1) && m == c ? 2 : 4;
        for (int k = m - 1; k >= 0; k--) x[k] = vr(t, &cl, r[k], d);
        ok &= endl(t, e, d, &cl, x, m);
        m += d / 2;
        memcpy(r, x, sizeof r);
    }
    for (int k = 0; k < 3; k++) x[k] = vr(t, &cl, r[k], 4);
    for (int k = m - 1; k >= 3; k--) x[k] = vr(t, &cl, r[k], 4);
    ok &= endl(t, e, 4, &cl, x, m);
    memcpy(r, x, sizeof r);
    cl = fa(cl, ONE);
    for (int k = rn + 1; k >= 0; k--) x[c + k] = vr(t, &cl, r[c + k], 2);
    msg(t, e, 48);
    coin(t);
    ok &= fe(cl, fm(e[0], e[1]));
    *dv = e[0];
    *bv = e[1];
    memcpy(pt, x, sizeof x);
    return ok;
}
// direct evaluation of the two end claims (stands for the outer proof's polynomial commitment and the parent's exponent
// tree)
static int gend(F *pt, F dv, F bv) {
    F *a = malloc(J * 24), *b = malloc(Rn * 4 * 24);
    eqs(pt, c, a);
    eqs(pt + c, rn + 2, b);
    F D = ZERO, B = ZERO;
    for (long i = 0; i < Rn; i++) {
        F g = gam[i];
        for (int k = 0; k < 4; k++) {
            F s = ZERO;
            for (long j = 0; j < J; j++)
                if (nib[i * J + j] >> k & 1) s = fa(s, a[j]);
            B = fa(B, fm(s, b[k * Rn + i]));
            D = fa(D, fm(fa(g, ONE), b[k * Rn + i]));
            g = fm(g, g);
        }
    }
    free(a);
    free(b);
    return fe(D, dv) * 2 + fe(B, bv);
}
