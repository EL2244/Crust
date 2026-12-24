// build and run: sh run.sh. -DINOUT selects the in/out seal's rank and modulus.
// timing kernel for proving the lattice opening of a seal inside a binary-field proof. usage: discharge c NZ NB NS reps
// [t]  (2^c columns, NZ vectors of 2^18 cells, NB nibbles a cell, NS name slots of 2^14 nibbles; t runs the tamper
// tests)
#include "bridge.h"
// KA rows modulo q. Each of the KA*64 sums has NT nibbles for its residue and NT for its quotient, in SL slots each; NX
// more slots stand for the other fixed parts of an opening
#ifdef INOUT
#define KA 49
#define NT 12
#define NX 12
static const u64 q = (1ULL << 47) - 127;
#else
#define KA 23
#define NT 11
#define NX 6
static const u64 q = (1ULL << 40) - 87;
#endif
#define SL ((KA * 64 * NT + 16383) / 16384)
#define NF (2 * SL + NX)
static int NZ, NB;
static long NS, ZR, ZC, NR;
static u64 *A;
static u32 *z;
static u8 *nm;
static __int128 nrm[4];
static Z *Bt, *w[2 + NF], *N[2 + NF];
static F gt[24][256], gi;
static Z L31(u64 *l, int st) {
    u128 t = l[0] + ((u128)l[st] << 31) + ((u128)l[2 * st] << 62);
    u64 a = t;
    t = (t >> 64) + ((u128)l[3 * st] << 29) + ((u128)l[4 * st] << 60);
    return (Z){a, t, t >> 64};
}
I void sp(Z x, u64 *l, int st) {
    u64 m = 0x7fffffff;
    l[0] = x.a & m;
    l[st] = x.a >> 31 & m;
    l[2 * st] = (x.a >> 62 | x.b << 2) & m;
    l[3 * st] = x.b >> 29 & m;
    l[4 * st] = x.b >> 60 | x.c << 4;
}
I Z rz(Z x) { return pr(x.a, x.b, x.c, 0, 0); }
static Z zadd(Z x, Z y) {
    u128 t = (u128)x.a + y.a;
    u64 a = t;
    t = (t >> 64) + x.b + y.b;
    return (Z){a, t, (u64)(t >> 64) + x.c + y.c};
}
#ifdef NOV
static V ML(V a, V b, V c) {
    u64 m = (1ULL << 52) - 1;
    for (int i = 0; i < 8; i++) a[i] += (u64)((u128)(b[i] & m) * (c[i] & m)) & m;
    return a;
}
static V MH(V a, V b, V c) {
    u64 m = (1ULL << 52) - 1;
    for (int i = 0; i < 8; i++) a[i] += (u64)(((u128)(b[i] & m) * (c[i] & m)) >> 52);
    return a;
}
#else
#define ML(a, b, c) _mm512_madd52lo_epu64(a, b, c)
#define MH(a, b, c) _mm512_madd52hi_epu64(a, b, c)
#endif
// o[j]+=sum_r u[r]*x[r][j] over the integers (o unreduced), x u32 or u8, n multiple of 32
static void ctr(Z *o, const Z *u, long R, const void *x, long st, long n, int w4, int fl) {
    static u64 l[5 << 16];
    for (long r = 0; r < R; r++) sp(u[r], l + 5 * r, 1);
    for (long j = 0; j < n; j += 32)
        for (long r0 = 0; r0 < R; r0 += fl) {
            V a[20];
            for (int k = 0; k < 20; k++) a[k] = _mm512_setzero_si512();
            long r1 = r0 + fl < R ? r0 + fl : R;
            for (long r = r0; r < r1; r++) {
                V y[4];
                for (int s = 0; s < 4; s++)
                    y[s] = w4 ? _mm512_cvtepu32_epi64(_mm256_loadu_si256((__m256i *)((u32 *)x + r * st + j + 8 * s)))
                              : ix((u8 *)x + r * st + j + 8 * s);
                for (int k = 0; k < 5; k++) {
                    V b = _mm512_set1_epi64(l[5 * r + k]);
                    for (int s = 0; s < 4; s++)
                        a[k * 4 + s] = w4 && NB > 5 ? _mm512_add_epi64(a[k * 4 + s], _mm512_mul_epu32(y[s], b))
                                                    : ML(a[k * 4 + s], y[s], b);
                }
            }
            for (int s = 0; s < 32; s++) o[j + s] = zadd(o[j + s], L31((u64 *)a + s, 32));
        }
}
typedef struct {
    V t[6];
} Q6;
#define M52 _mm512_set1_epi64((1ULL << 52) - 1)
#define SR(x, n) _mm512_srli_epi64(x, n)
I void mq(Q6 *o, W x, W y) {
    V *t = o->t;
    t[0] = ML(t[0], x.a, y.a);
    t[1] = ML(ML(MH(t[1], x.a, y.a), x.a, y.b), x.b, y.a);
    t[2] = ML(ML(ML(MH(MH(t[2], x.a, y.b), x.b, y.a), x.a, y.c), x.b, y.b), x.c, y.a);
    t[3] = ML(ML(MH(MH(MH(t[3], x.a, y.c), x.b, y.b), x.c, y.a), x.b, y.c), x.c, y.b);
    t[4] = ML(MH(MH(t[4], x.b, y.c), x.c, y.b), x.c, y.c);
    t[5] = MH(t[5], x.c, y.c);
}
I W nq(V a, V b, V c, V d) {
    b += SR(a, 52);
    c += SR(b, 52);
    a = ML(a & M52, SR(c, 48) + _mm512_slli_epi64(d, 4), _mm512_set1_epi64(17));
    b = (b & M52) + SR(a, 52);
    return (W){a & M52, b & M52, (c & _mm512_set1_epi64((1ULL << 48) - 1)) + SR(b, 52)};
}
I W rq(Q6 o) {
    V *t = o.t, k = _mm512_set1_epi64(272);
    t[3] += SR(t[2], 52);
    t[4] += SR(t[3], 52);
    t[5] += SR(t[4], 52);
    return nq(ML(t[0], t[3], k), ML(MH(t[1], t[3], k), t[4], k), ML(MH(t[2] & M52, t[4], k), t[5], k),
              MH(_mm512_setzero_si512(), t[5], k));
}
I W sq(W x, W y) {
    return nq(x.a - y.a + _mm512_set1_epi64((1ULL << 53) - 34), x.b - y.b + _mm512_set1_epi64((1ULL << 53) - 2),
              x.c - y.c + _mm512_set1_epi64((1ULL << 49) - 2), _mm512_setzero_si512());
}
I W fq(W a, W x, W d) {
    V z = _mm512_setzero_si512();
    Q6 o = {{a.a, a.b, a.c, z, z, z}};
    mq(&o, x, d);
    return rq(o);
}
I Z t52(Z p) {
    u64 m = (1ULL << 52) - 1;
    return (Z){p.a & m, (p.a >> 52 | p.b << 12) & m, p.b >> 40 | p.c << 24};
}
I Z f52(Z p) {
    u128 t = p.a + ((u128)p.b << 52);
    u64 x = t;
    t = (t >> 64) + ((u128)p.c << 40);
    return pr(x, t, t >> 64, 0, 0);
}
I Z hq(W x) {
    return f52((Z){_mm512_reduce_add_epi64(x.a), _mm512_reduce_add_epi64(x.b), _mm512_reduce_add_epi64(x.c)});
}
static W *a8, *B8, W8[2 + NF][2048], N8[2 + NF][2048], w8[2 + NF][2048];
static double *zd;
static Z i16;
static Z *aw, ai[4096], *Zi, *al, *sj, H[64], cx[256], U_[256];
static u32 *zt, *zc;
static void mkw(Z g, Z xi, Z et) {
    Z p = ONE;
    long o = 0;
    for (int f = 2; f < 2 + 2 * SL; f++) memset(w[f], 0, 24 << 14);
    for (int r = 0; r < KA; r++) {
        Z y = p;
        for (int u = 0; u < 64; u++) {
            Z a = pn(y), b = pm_(a, pi_(q));
            for (int t = 0; t < NT; t++, o++) {
                w[2 + (o >> 14)][o & 16383] = a;
                w[2 + SL + (o >> 14)][o & 16383] = b;
                a = pr(a.a << 4, a.b << 4 | a.a >> 60, a.c << 4 | a.b >> 60, 0, 0);
                b = pr(b.a << 4, b.b << 4 | b.a >> 60, b.c << 4 | b.b >> 60, 0, 0);
            }
            y = pm_(y, xi);
        }
        p = pm_(p, g);
    }
}
static Z pr2(T *t, Z *cl, Z h0, Z h2) {
    pmsg(t, &h0);
    pmsg(t, &h2);
    Z x = pcoin(t), h1 = ps(ps(*cl, pa(h0, h0)), h2);
    *cl = pa(h0, pm_(x, pa(h1, pm_(x, h2))));
    return x;
}
static void rows(Z *rv, Z *ri, Z *lz) {
    static Z f[64], g[1 << 8];
    peq(rv, 6, f);
    peq(ri + c, 12 - c, g);
    long o = 0;
    for (int n = 0; n < NZ; n++)
        for (int v = 0; v < 64; v++) {
            Z y = pm_(lz[n], f[v]);
            for (long i = 0; i < 4096 >> c; i++) al[o++] = pm_(y, g[i]);
        }
    peq(ri + c, 14 - c, g);
    for (long s = 0; s < NS; s++)
        for (long i = 0; i < 16384 >> c; i++) al[o++] = pm_(U_[s], g[i]);
}
static void gams() {
    for (long i = 0; i < ZC + NR; i += 8) {
        W p;
        for (int b = 0; b < 19; b++) {
            W y;
            for (int u = 0; u < 8; u++) put(&y, u, gt[b][((u8 *)(al + i + u))[b]]);
            p = b ? mul(p, y) : y;
        }
        if (i < ZC)
            for (int t = 0; t < NB; t++) {
                for (int u = 0; u < 8; u++) gam[t * ZC + i + u] = get(&p, u);
                for (int k = 0; k < 4; k++) p = mul(p, p);
            }
        else
            for (int u = 0; u < 8; u++) gam[ZR + i - ZC + u] = get(&p, u);
    }
    F y = gi;
    for (long i = ZR + NR; i < Rn; i++) {
        gam[i] = i < ZR + NR + 48 ? y : ONE;
        if (i < ZR + NR + 48)
            for (int k = 0; k < 4; k++) y = fm(y, y);
    }
}
static void srows() {
    for (int t = 0; t < 48; t++) {
        long i = ZR + NR + t;
        memset(bw + i * 4 * (J / 64), 0, J / 2);
        for (long j = 0; j < J; j++) {
            int n = ((u8 *)(sj + j))[t / 2] >> 4 * (t & 1) & 15;
            nib[i * J + j] = n;
            for (int k = 0; k < 4; k++) bw[(i * 4 + k) * (J / 64) + j / 64] |= (u64)(n >> k & 1) << (j & 63);
        }
    }
}
static void passA(Z g) {
    u64 l[KA][3], m = (1ULL << 52) - 1;
    Z p = ONE;
    for (int r = 0; r < KA; r++) {
        l[r][0] = p.a & m;
        l[r][1] = (p.a >> 52 | p.b << 12) & m;
        l[r][2] = p.b >> 40 | p.c << 24;
        p = pm_(p, g);
    }
    for (long i = 0; i < 4096; i++)
        for (int h = 0; h < 64; h += 32) {
            V a[16];
            for (int k = 0; k < 16; k++) a[k] = _mm512_setzero_si512();
            for (int r = 0; r < KA; r++) {
                V b0 = _mm512_set1_epi64(l[r][0]), b1 = _mm512_set1_epi64(l[r][1]), b2 = _mm512_set1_epi64(l[r][2]);
                for (int s = 0; s < 4; s++) {
                    V y = *(V *)(A + (i * KA + r) * 64 + h + 8 * s);
                    a[s] = ML(a[s], y, b0);
                    a[4 + s] = ML(MH(a[4 + s], y, b0), y, b1);
                    a[8 + s] = ML(MH(a[8 + s], y, b1), y, b2);
                    a[12 + s] = MH(a[12 + s], y, b2);
                }
            }
            for (int s = 0; s < 4; s++) {
                V z_ = _mm512_setzero_si512();
                a8[i * 8 + h / 8 + s] = rq((Q6){{a[s], a[4 + s], a[8 + s], a[12 + s], z_, z_}});
            }
        }
}
static int cheat, norange;
static void prove(T *t, F *pt, F *dv, F *bv) {
    t_ = now();
    Z g = pcoin(t);
    passA(g);
    TK(0) {
        static V ac[48];
        static V l[6 * 16];
        memset(H, 0, sizeof H);
        memset(l, 0, sizeof l);
        V m26 = _mm512_set1_epi64((1 << 26) - 1);
        for (int n = 0; n < NZ; n++)
            for (long i0 = 0; i0 < 4096; i0 += 128) {
                memset(ac, 0, sizeof ac);
                for (long i = i0; i < i0 + 128; i++) {
                    for (int s = 0; s < 8; s++) {
                        W x = a8[i * 8 + s];
                        l[s] = x.a & m26;
                        l[16 + s] = SR(x.a, 26);
                        l[32 + s] = x.b & m26;
                        l[48 + s] = SR(x.b, 26);
                        l[64 + s] = x.c & m26;
                        l[80 + s] = SR(x.c, 26);
                    }
                    u32 *y = z + (n * 4096 + i) * 64;
                    for (int k = 0; k < 6; k += 2) {
                        V a[16];
                        for (int s = 0; s < 16; s++) a[s] = ac[k * 8 + s];
                        u64 *p = (u64 *)l + k * 128 + 64;
                        for (int o = 1; o <= 8; o++) {
                            V x0, x1;
                            _Pragma("GCC unroll 8") for (int d = 0; d < 8; d++) {
                                x0 = _mm512_loadu_si512(p - o - 8 * d);
                                x1 = _mm512_loadu_si512(p + 128 - o - 8 * d);
                                _Pragma("GCC unroll 8") for (int s = 0; s + d < 8; s++) {
                                    V b = _mm512_set1_epi64(o + 8 * (s + d) < 64 ? y[o + 8 * (s + d)] : 0);
                                    a[s] = ML(a[s], b, x0);
                                    a[8 + s] = ML(a[8 + s], b, x1);
                                }
                            }
                        }
                        for (int s = 0; s < 16; s++) ac[k * 8 + s] = a[s];
                    }
                }
                for (int u = 0; u < 63; u++) {
                    u64 *p = (u64 *)ac + u;
                    Z e = ZERO;
                    for (int k = 5; k >= 0; k--) e = pa(pm_(e, pi_(1 << 26)), pi_(p[64 * k]));
                    H[u] = pa(H[u], e);
                }
            }
        for (int u = 0; u < 63; u++) pmsg(t, H + u);
    }
    Z xi = pcoin(t), xp[64];
    W x8[8];
    xp[0] = ONE;
    for (int u = 1; u < 64; u++) xp[u] = pm_(xp[u - 1], xi);
    for (int u = 0; u < 64; u++) put(x8, u, t52(xp[u]));
    for (long i = 0; i < 4096; i++) {
        Q6 o;
        memset(&o, 0, sizeof o);
        for (int s = 0; s < 8; s++) mq(&o, a8[i * 8 + s], x8[s]);
        ai[i] = hq(rq(o));
    }
    TK(1)
    for (long s = 0; s < NS - NF; s++) {
        cx[s] = pm_(xp[s & 63], pi_(s + 2));
        pmsg(t, cx + s);
    }
    Z et = pcoin(t), ta[256];
    ta[0] = et;
    for (long s = 1; s < NS - NF; s++) ta[s] = pm_(ta[s - 1], et);
    for (int f = 0; f < 4; f++) {
        mkw(g, xi, et);
        for (int h = 2; h < 2 + 2 * SL; h++)
            for (long j = 0; j < 16384; j++) put(w8[h], j, t52(w[h][j]));
    }
    {
        Z p = g;
        W gp[32];
        for (int r = 0; r < 32; r++) {
            gp[r] = bc(t52(p));
            p = pm_(p, g);
        }
        for (long j = 0; j < 2048; j++) {
            Q6 o;
            memset(&o, 0, sizeof o);
            for (int r = 0; r < 32; r++) mq(&o, B8[j * 32 + r], gp[r]);
            w8[1][j] = rq(o);
        }
    }
    TK(13)
    memset(N[0], 0, 24 << 14);
    memset(N[1], 0, 24 << 14);
    ctr(N[0], cx, NS - NF, nm, 16384, 16384, 0, 4096);
    ctr(N[1], ta, NS - NF, nm, 16384, 16384, 0, 4096);
    for (long j = 0; j < 16384; j++) {
        put(N8[0], j, t52(rz(N[0][j])));
        put(N8[1], j, t52(rz(N[1][j])));
    }
    for (int f = 0; f < NF; f++)
        for (long j = 0; j < 2048; j++)
            N8[2 + f][j] = (W){ix(nm + (NS - NF + f) * 16384 + j * 8), _mm512_setzero_si512(), _mm512_setzero_si512()};
    static Z W_[2 + NF][8];
    memcpy(W8, w8, sizeof W8);
    Z sN = ZERO, sy = ZERO;
    for (int f = 0; f < 2 + NF; f++) {
        Z s = ZERO;
        for (long j = 0; j < 2048; j += 32) {
            Q6 o;
            memset(&o, 0, sizeof o);
            for (int u = 0; u < 32; u++) mq(&o, W8[f][j + u], N8[f][j + u]);
            s = pa(s, hq(rq(o)));
        }
        sN = pa(sN, s);
        if (f < 2 || f >= 2 + 2 * SL) sy = pa(sy, s);
    }
    pmsg(t, &sy);
    TK(14)
    // v rounds from Gram matrix; claim cz= sum a_i xi^v z + et*sum (z-o)^2
    static Z Y[64], Gm[64][64];
    memset(Y, 0, sizeof Y);
    memset(Gm, 0, sizeof Gm);
    Z ep = et;
    for (int n = 0; n < NZ; n++) {
        ctr(Y, ai, 4096, z + n * 262144, 64, 64, 1, 256);
        for (int v = 0; v < 64; v++) Y[v] = rz(Y[v]);
        long long G[64][64];
        memset(G, 0, sizeof G);
        V o = _mm512_set1_epi64(1L << (4 * NB - 1));
        for (long i0 = 0; i0 < 4096; i0 += 64) {
            for (long i = 0; i < 512; i++)
                ((__m512d *)zd)[i] = _mm512_cvtepi64_pd(
                    _mm512_cvtepu32_epi64(_mm256_load_si256((__m256i *)(z + (n * 4096 + i0) * 64 + 8 * i))) - o);
            _Pragma("GCC unroll 8") for (int vb = 0; vb < 8; vb++) for (int v = vb * 8; v < vb * 8 + 8; v += 2) {
                __m512d a[16];
                for (int k = 0; k < 16; k++) a[k] = _mm512_setzero_pd();
                for (long i = 0; i < 64; i++) {
                    double *y = zd + i * 64;
                    __m512d b0 = _mm512_set1_pd(y[v]), b1 = _mm512_set1_pd(y[v + 1]);
                    _Pragma("GCC unroll 8") for (int s = 0; s <= vb; s++) {
                        __m512d u = _mm512_load_pd(y + 8 * s);
                        a[s] = _mm512_fmadd_pd(u, b0, a[s]);
                        a[8 + s] = _mm512_fmadd_pd(u, b1, a[8 + s]);
                    }
                }
                for (int k = 0; k < 16; k++)
                    _mm512_storeu_si512(G[v] + 8 * k, _mm512_loadu_si512(G[v] + 8 * k) + _mm512_cvtpd_epi64(a[k]));
            }
        }
        for (int u = 0; u < 64; u++)
            for (int v = 0; v <= u; v++) Gm[u][v] = Gm[v][u] = pa(Gm[u][v], pm_(ep, pi_(G[u][v])));
        ep = pm_(ep, et);
    }
    Z cl = ZERO, rv[6], ri[14], X[64];
    memcpy(X, xp, sizeof X);
    for (int v = 0; v < 64; v++) cl = pa(cl, pa(pm_(X[v], Y[v]), Gm[v][v]));
    Z cn = sN;
#define NRD(k)                                                                                                    \
    {                                                                                                             \
        long h = 1L << (k);                                                                                       \
        Z a0 = ZERO, a2 = ZERO;                                                                                   \
        if ((k) >= 3) {                                                                                           \
            h /= 8;                                                                                               \
            W s0_ = bc(ZERO), s2_ = s0_;                                                                          \
            for (long j = 0; j < h; j++) {                                                                        \
                Q6 o, p;                                                                                          \
                memset(&o, 0, sizeof o);                                                                          \
                memset(&p, 0, sizeof p);                                                                          \
                for (int f = 0; f < 2 + NF; f++) {                                                                \
                    mq(&o, W8[f][j], N8[f][j]);                                                                   \
                    mq(&p, W8[f][j + h] = sq(W8[f][j + h], W8[f][j]), N8[f][j + h] = sq(N8[f][j + h], N8[f][j])); \
                }                                                                                                 \
                o.t[0] += s0_.a;                                                                                  \
                o.t[1] += s0_.b;                                                                                  \
                o.t[2] += s0_.c;                                                                                  \
                p.t[0] += s2_.a;                                                                                  \
                p.t[1] += s2_.b;                                                                                  \
                p.t[2] += s2_.c;                                                                                  \
                s0_ = rq(o);                                                                                      \
                s2_ = rq(p);                                                                                      \
            }                                                                                                     \
            a0 = hq(s0_);                                                                                         \
            a2 = hq(s2_);                                                                                         \
        } else                                                                                                    \
            for (int f = 0; f < 2 + NF; f++)                                                                      \
                for (long j = 0; j < h; j++) {                                                                    \
                    a0 = zadd(a0, pm_(W_[f][j], N[f][j]));                                                        \
                    W_[f][j + h] = ps(W_[f][j + h], W_[f][j]);                                                    \
                    N[f][j + h] = ps(N[f][j + h], N[f][j]);                                                       \
                    a2 = zadd(a2, pm_(W_[f][j + h], N[f][j + h]));                                                \
                }                                                                                                 \
        h0 = pa(h0, pm_(i16, rz(a0)));                                                                            \
        h2 = pa(h2, pm_(i16, rz(a2)));                                                                            \
    }
#define NBD(k, x)                                                  \
    {                                                              \
        long h = 1L << (k);                                        \
        if ((k) >= 3) {                                            \
            h /= 8;                                                \
            W y = bc(t52(x));                                      \
            for (int f = 0; f < 2 + NF; f++)                       \
                for (long j = 0; j < h; j++) {                     \
                    W8[f][j] = fq(W8[f][j], y, W8[f][j + h]);      \
                    N8[f][j] = fq(N8[f][j], y, N8[f][j + h]);      \
                }                                                  \
            if ((k) == 3)                                          \
                for (int f = 0; f < 2 + NF; f++)                   \
                    for (int j = 0; j < 8; j++) {                  \
                        W_[f][j] = f52(get(W8[f], j));             \
                        N[f][j] = f52(get(N8[f], j));              \
                    }                                              \
        } else                                                     \
            for (int f = 0; f < 2 + NF; f++)                       \
                for (long j = 0; j < h; j++) {                     \
                    W_[f][j] = pa(W_[f][j], pm_(x, W_[f][j + h])); \
                    N[f][j] = pa(N[f][j], pm_(x, N[f][j + h]));    \
                }                                                  \
    }
    cl = pa(cl, sN);
    cn = pm_(sN, i16);
    for (int k = 5; k >= 0; k--) {
        int h = 1 << k;
        Z h0 = ZERO, h2 = ZERO;
        for (int v = 0; v < h; v++) {
            h0 = pa(h0, pa(pm_(X[v], Y[v]), Gm[v][v]));
            h2 = pa(h2, pa(pm_(ps(X[v + h], X[v]), ps(Y[v + h], Y[v])),
                           ps(pa(Gm[v][v], Gm[v + h][v + h]), pa(Gm[v][v + h], Gm[v][v + h]))));
        }
        if (k >= 2) h0 = pa(h0, pm_(cn, pi_(1 << (k - 2))));
        if (k < 2) NRD(12 + k) Z x = rv[k] = pr2(t, &cl, h0, h2);
        if (k < 2) {
            ri[12 + k] = x;
            NBD(12 + k, x)
        }
        for (int v = 0; v < h; v++) {
            X[v] = pa(X[v], pm_(x, ps(X[v + h], X[v])));
            Y[v] = pa(Y[v], pm_(x, ps(Y[v + h], Y[v])));
            for (int u = 0; u < 2 * h; u++) Gm[v][u] = pa(Gm[v][u], pm_(x, ps(Gm[v + h][u], Gm[v][u])));
            for (int u = 0; u < h; u++) Gm[v][u] = pa(Gm[v][u], pm_(x, ps(Gm[v][u + h], Gm[v][u])));
        }
    }
    Z e[64], of = pi_(1L << (4 * NB - 1));
    peq(rv, 6, e);
    memset(Zi, 0, NZ * 4096 * 24);
    static Z a_[4096];
    for (int n = 0; n < NZ; n++) ctr(Zi + n * 4096, e, 64, zt + n * 262144, 4096, 4096, 1, 64);
    for (long i = 0; i < NZ * 4096; i++) Zi[i] = rz(Zi[i]);
    for (long i = 0; i < 4096; i++) a_[i] = pm_(ai[i], X[0]);
    for (int k = 11; k >= 0; k--) {
        long h = 1L << k;
        Z h0 = ZERO, h2 = ZERO;
        for (long i = 0; i < h; i++) a_[i + h] = ps(a_[i + h], a_[i]);
        ep = et;
        for (int n = 0; n < NZ; n++) {
            Z *y = Zi + n * 4096, b0 = ZERO, b2 = ZERO;
            for (long i = 0; i < h; i++) {
                Z d = y[i + h] = ps(y[i + h], y[i]), u = ps(y[i], of);
                h0 = zadd(h0, pm_(a_[i], y[i]));
                h2 = zadd(h2, pm_(a_[i + h], d));
                b0 = zadd(b0, pm_(u, u));
                b2 = zadd(b2, pm_(d, d));
            }
            h0 = pa(rz(h0), pm_(ep, rz(b0)));
            h2 = pa(rz(h2), pm_(ep, rz(b2)));
            ep = pm_(ep, et);
        }
        NRD(k) Z x = ri[k] = pr2(t, &cl, h0, h2);
        NBD(k, x) for (long i = 0; i < h; i++) {
            a_[i] = pa(a_[i], pm_(x, a_[i + h]));
            for (int n = 0; n < NZ; n++) Zi[n * 4096 + i] = pa(Zi[n * 4096 + i], pm_(x, Zi[n * 4096 + i + h]));
        }
    }
    pmsg(t, a_);
    for (int n = 0; n < NZ; n++) pmsg(t, Zi + n * 4096);
    for (int f = 0; f < 2 + NF; f++) {
        pmsg(t, W_[f]);
        W_[f][0] = pm_(W_[f][0], i16);
    }
    Z lz[4];
    lz[0] = pcoin(t);
    for (int n = 1; n < NZ; n++) lz[n] = pm_(lz[n - 1], lz[0]);
    TK(2)
    for (long s = 0; s < NS; s++)
        U_[s] = s < NS - NF ? pa(pm_(W_[0][0], cx[s]), pm_(W_[1][0], ta[s])) : W_[2 + s - NS + NF][0];
    rows(rv, ri, lz);
    gams();
    memset(sj, 0, J * 24);
    ctr(sj, al, ZC, zc, J, J, 1, 256);
    ctr(sj, al + ZC, NR, nib + ZR * J, J, J, 0, 4096);
    if (cheat == 1) sj[5] = zadd(sj[5], (Z){-(u64)PC, ~0ULL, 0xffffff});
    if (cheat == 2) sj[5] = zadd(sj[5], (Z){0x5555555555555555ULL, 0x5555555555555555ULL, 0x5555555555555555ULL});
    msg(t, sj, J * 24);
    srows();
    TK(3) gprove(t, pt, dv, bv);
}
static long cc[8][4];
static void sn(int i) {
    cc[i][0] = nCall;
    cc[i][1] = nByte;
    cc[i][2] = nGF;
    cc[i][3] = nP;
}
static int verify(T *t, int full) {
    sn(0);
    Z g = pcoin(t), h[63];
    for (int u = 0; u < 63; u++) pmsg(t, h + u);
    Z xi = pcoin(t), y = h[62], x2[7];
    for (int u = 61; u >= 0; u--) y = pa(pm_(y, xi), h[u]);
    x2[0] = xi;
    for (int k = 1; k < 7; k++) x2[k] = pm_(x2[k - 1], x2[k - 1]);
    y = pm_(y, pa(x2[6], ONE));
    for (long s = 0; s < NS - NF; s++) pmsg(t, cx + s);
    Z et = pcoin(t), ta[256], sy, rv[6], ri[14], a, zz[4], wf[2 + NF], lz[4], of = pi_(1L << (4 * NB - 1)), h0, h2;
    ta[0] = et;
    for (long s = 1; s < NS - NF; s++) ta[s] = pm_(ta[s - 1], et);
    sn(1);
    pmsg(t, &sy);
    Z S1 = ONE, S2 = ONE;
    for (int k = 0; k < 6; k++) S1 = pm_(S1, pa(ONE, x2[k]));
    for (int r = 1; r < KA; r++) S2 = pa(pm_(S2, g), ONE);
    Z cl = ps(pa(y, sy), pm_(pm_(S1, S2), pi_((__int128)q << 43)));
    for (int n = 0; n < NZ; n++) cl = pa(cl, pm_(ta[n], pi_(nrm[n])));
    Z X = ONE;
    for (int k = 5; k >= 0; k--) {
        rv[k] = pr2(t, &cl, h0, h2);
        if (k < 2) ri[12 + k] = rv[k];
        X = pm_(X, pa(ONE, pm_(rv[k], ps(x2[k], ONE))));
    }
    for (int k = 11; k >= 0; k--) ri[k] = pr2(t, &cl, h0, h2);
    pmsg(t, &a);
    for (int n = 0; n < NZ; n++) pmsg(t, zz + n);
    for (int f = 0; f < 2 + NF; f++) {
        pmsg(t, wf + f);
        wf[f] = pm_(wf[f], i16);
    }
    lz[0] = pcoin(t);
    for (int n = 1; n < NZ; n++) lz[n] = pm_(lz[n - 1], lz[0]);
    for (int n = 0; n < NZ; n++) {
        Z u = ps(zz[n], of);
        cl = pa(ps(cl, pa(pm_(a, zz[n]), pm_(ta[n], pm_(u, u)))), pm_(lz[n], zz[n]));
    }
    for (long s = 0; s < NS; s++) U_[s] = s < NS - NF ? pa(pm_(wf[0], cx[s]), pm_(wf[1], ta[s])) : wf[2 + s - NS + NF];
    sn(2);
    rows(rv, ri, lz);
    sn(3);
    msg(t, sj, J * 24);
    static Z be[1 << 14];
    peq(ri, c, be);
    Z s = ZERO;
    for (long j = 0; j < J; j++) s = pa(s, pm_(be[j], rz(sj[j])));
    int ok = fe(s, cl);
    sn(4);
    F pt[32], dv, bv;
    int gv = gverify(t, pt, &dv, &bv);
    if (!norange)
        for (long j = 0; j < J; j++) gv &= !(sj[j].c >> 60);
    ok += 2 * gv;
    sn(5);
    if (full) {
        gams();
        srows();
        ok += 4 * gend(pt, dv, bv);
        passA(g);
        peq(ri, 12, be);
        s = ZERO;
        for (long i = 0; i < 4096; i++) {
            Z u = ZERO;
            for (int v = 63; v >= 0; v--) u = pa(pm_(u, xi), f52(get(a8, i * 64 + v)));
            s = pa(s, pm_(u, be[i]));
        }
        ok += 16 * fe(pm_(s, X), a);
        mkw(g, xi, et);
        peq(ri, 14, be);
        int o = 1;
        for (int f = 2; f < 2 + 2 * SL; f++) {
            s = ZERO;
            for (long j = 0; j < 16384; j++) s = pa(s, pm_(be[j], w[f][j]));
            o &= fe(pm_(s, i16), wf[f]);
        }
        ok += 32 * o;
    }
    return ok;
}
static void lay() {
    memset(nib, 0, Rn * J);
    memset(bw, 0, Rn * J / 2);
    for (int n = 0; n < NZ; n++)
        for (long i = 0; i < 4096; i++)
            for (int v = 0; v < 64; v++) {
                u32 y = z[(n * 4096 + i) * 64 + v];
                zt[n * 262144 + v * 4096 + i] = y;
                for (int t = 0; t < NB; t++) nib[t * ZC * J + n * 262144 + v * 4096 + i] = y >> 4 * t & 15;
            }
    memcpy(nib + ZR * J, nm, NR * J);
    for (long i = 0; i < Rn; i++)
        for (long j = 0; j < J; j++)
            for (int k = 0; k < 4; k++)
                bw[(i * 4 + k) * (J / 64) + j / 64] |= (u64)(nib[i * J + j] >> k & 1) << (j & 63);
}
int main(int n, char **v) {
    c = atoi(v[1]);
    NZ = atoi(v[2]);
    NB = atoi(v[3]);
    NS = atoi(v[4]);
    int it = atoi(v[5]);
    J = 1L << c;
    ZC = NZ * 262144L >> c;
    ZR = ZC * NB;
    NR = NS * 16384 >> c;
    for (rn = 0; 1L << rn < ZR + NR + 48;) rn++;
    Rn = 1L << rn;
    galloc();
    A = aligned_alloc(64, 4096L * KA * 512);
    z = aligned_alloc(64, NZ << 20);
    zc = zt = aligned_alloc(64, NZ << 20);
    nm = malloc(NS << 14);
    nib = malloc(Rn * J + 64);
    bw = malloc(Rn * J / 2);
    aw = malloc(24 << 18);
    Zi = malloc(NZ * 24 << 12);
    al = malloc((ZC + NR + 8) * 24);
    sj = malloc(J * 24);
    Bt = malloc(32 * 24 << 14);
    for (long i = 0; i < 4096L * KA * 64; i++) A[i] = rnd() % q;
    for (long i = 0; i < NS << 14; i++) nm[i] = rnd() & 15;
    for (long i = 0; i < 32 << 14; i++) Bt[i] = (Z){rnd(), rnd(), rnd() & 0x7fffff};
    for (int f = 0; f < 2 + NF; f++) {
        w[f] = malloc(24 << 14);
        N[f] = malloc(24 << 14);
        for (long j = 0; j < 16384; j++) w[f][j] = (Z){rnd(), rnd(), rnd() & 0x7fffff};
    }
    a8 = aligned_alloc(64, 24 << 18);
    B8 = aligned_alloc(64, 32 * 24 << 14);
    zd = aligned_alloc(64, 8 << 12);
    for (long i = 0; i < 32 << 14; i++) put(B8, i, t52(Bt[i]));
    for (int f = 0; f < 2 + NF; f++)
        for (long j = 0; j < 16384; j++) put(w8[f], j, t52(w[f][j]));
    i16 = (Z){~0ULL, ~0ULL, 0xfffff};
    long o = 1L << (4 * NB - 1);
    for (int k = 0; k < NZ; k++)
        for (long i = 0; i < 262144; i++) {
            long y = 0;
            for (int s = 0; s < 4; s++) y += rnd() % (o / 2);
            z[k * 262144 + i] = y;
            nrm[k] += (__int128)(y - o) * (y - o);
        }
    for (int r = 0; r < KA; r++) {
        __int128 s[64] = {0};
        for (long i = 0; i < 4096; i++) {
            u64 y[64];
            for (int u = 0; u < 64; u++) {
                y[u] = 0;
                for (int k = 0; k < NZ; k++) y[u] += z[(k * 4096 + i) * 64 + u];
            }
            u64 *a = A + (i * KA + r) * 64;
            for (int u = 0; u < 64; u++)
                for (int x = 0; x < 64; x++)
                    if (u + x < 64)
                        s[u + x] += (u128)a[u] * y[x];
                    else
                        s[u + x - 64] -= (u128)a[u] * y[x];
        }
        for (int u = 0; u < 64; u++) {
            u128 p = s[u] + ((__int128)q << 43);
            u64 k = p / q, m = p % q;
            for (int t = 0; t < NT; t++) {
                nm[(NS - NF) * 16384 + (r * 64 + u) * NT + t] = m >> 4 * t & 15;
                nm[(NS - NF + SL) * 16384 + (r * 64 + u) * NT + t] = k >> 4 * t & 15;
            }
        }
    }
    F g = {2, 1, 0};
    gi = fi(g);
    for (int b = 0; b < 24; b++) {
        gt[b][0] = ONE;
        for (int i = 1; i < 256; i++) gt[b][i] = fm(gt[b][i - 1], g);
        g = fm(gt[b][255], g);
    }
    lay();
    T t;
    u8 *pf = malloc(1 << 20);
    F pt[32], dv, bv;
    double b[16];
    for (int i = 0; i < 16; i++) b[i] = 1e9;
#define NEW(r)               \
    memset(&t, 0, sizeof t); \
    t.pf = pf;               \
    t.rd = r;                \
    nCall = nByte = nGF = nP = nRound = 0;
    for (int i = 0; i < it; i++) {
        NEW(0) prove(&t, pt, &dv, &bv);
        for (int k = 0; k < 15; k++)
            if (tm[k] < b[k]) b[k] = tm[k];
    }
    NEW(1) double t0 = now();
    verify(&t, 0);
    t0 = now() - t0;
    NEW(1) int ok = verify(&t, 1);
    double fp = b[0] + b[1] + b[13] + b[14] + b[2], gk = 0;
    for (int k = 4; k < 13; k++) gk += b[k];
    printf(
        "c=%d r=%d bits=2^%d used %.2fM ok=%d/63 | passA %.1f H+xi %.1f LHpass+w %.1f contract %.1f sumcheck %.1f =FP %.1f | alpha,gam,s %.1f | tab %.1f build %.1f upper %.1f nib %.1f b1 %.1f b2 %.1f b3 %.1f b4+ %.1f split %.1f =GKR %.1f (%.2f ns/bit) total %.1f ms; V native %.2f ms, proof %ld B\n",
        c, rn + 2, c + rn + 2, (ZR + NR + 48) * J * 4e-6, ok, b[0], b[1], b[13], b[14], b[2], fp, b[3], b[4], b[5],
        b[6], b[7], b[8], b[9], b[10], b[11], b[12], gk, gk * 1e6 / (Rn * J * 4), fp + b[3] + gk, t0, t.pos);
    for (int i = 1; i < 6; i++)
        printf(" V%d calls %ld bytes %ld GF %ld FP %ld;", i, cc[i][0] - cc[i - 1][0], cc[i][1] - cc[i - 1][1],
               cc[i][2] - cc[i - 1][2], cc[i][3] - cc[i - 1][3]);
    printf(" rounds %ld\n", nRound);
    if (n > 6) {
        z[777] ^= 16;
        lay();
        NEW(0) prove(&t, pt, &dv, &bv);
        NEW(1) printf("z cell changed, honest run: %d\n", verify(&t, 1));
        z[777] ^= 16;
        lay();
        cheat = 1;
        NEW(0) prove(&t, pt, &dv, &bv);
        NEW(1) printf("s+P: %d\n", verify(&t, 1));
        cheat = 2;
        NEW(0) prove(&t, pt, &dv, &bv);
        norange = 1;
        NEW(1) printf("s+ord(g), 192-bit s (62 = tree accepts the false sum): %d\n", verify(&t, 1));
        norange = 0;
        NEW(1) printf("same, with s<2^188: %d\n", verify(&t, 1));
        cheat = 0;
        NEW(0) prove(&t, pt, &dv, &bv);
        nib[12345] ^= 2;
        NEW(1) printf("trace bit differs from proved bit: %d\n", verify(&t, 1));
        nib[12345] ^= 2;
        nrm[0]--;
        NEW(1) printf("norm-1: %d\n", verify(&t, 1));
        nrm[0]++;
        pf[t.pos - 500] ^= 1;
        NEW(1) printf("message flip: %d\n", verify(&t, 1));
    }
}
