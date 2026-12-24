// Block proof over wallet checks: prover and validator (not hiding). Counts go to stdout, timings to stderr.
#include "../../../shared/gate-statement/clock.h"
#include "kernels.h"
#include <sys/resource.h>
static int nb, ng, R;
static long NBk;
static Z *A, *OUT, *KS;
static u128 *eh;
typedef struct {
    u128 c[24][2];
    uint32_t n;
    u128 AL s[1600];
} Lay;
static Lay AL pf[25];
static u64 tm[16], t0;
#define LAP(i)            \
    {                     \
        u64 t = now_ns(); \
        tm[i] += t - t0;  \
        t0 = t;           \
    }
static u128 ch(uint32_t *st, const u128 *c) {
    h1(st, c, 32, 7);
    u128 r;
    memcpy(&r, st, 16);
    return r;
}
// grinding: the new state must end in g zero bits; P finds the nonce, otherwise it is checked
extern int lazy, other; // tests, see columns.c and batch.h; lazy&4 is for the block proof's grinding, and notab drops
                        // the comparison of digests
static int gbad, notab;
static void gr(uint32_t *st, int g, uint32_t *n, int P) {
    Z k[8], m[16], o[8];
    for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(st[i]);
    for (int i = 0; i < 16; i++) m[i] = ZE;
    for (uint32_t c = P ? 0 : *n / 16;; c++) {
        b3(k, m, c, 0x3000 << 16, o);
        int x = _mm512_testn_epi32_mask(o[7], _mm512_set1_epi32((1 << g) - 1));
        if (lazy & 4) x = P ? ~x & 65535 : -1;
        if (!P) {
            gbad |= !(x >> *n % 16 & 1);
            x = 1 << *n % 16;
        }
        if (x) {
            int l = __builtin_ctz(x);
            *n = 16 * c + l;
            for (int i = 0; i < 8; i++) st[i] = ((uint32_t *)(o + i))[l];
            return;
        }
    }
}
static u128 zp[256], m_[25], up[16];
static void chalU(uint32_t *st, uint32_t *n, int P) {
    gr(st, 7, n, P);
    Z o[8];
    xof(st, o, 8, 3);
    memcpy(up, o, 256);
    zp[0] = 1;
    for (int i = 1; i < 256; i++) zp[i] = mu(zp[i - 1], up[13]);
    for (int y = 0; y < 5; y++) {
        for (int x = 0; x < 4; x++) m_[5 * y + x] = mu(up[2 * y + x / 2], zp[64 * (x & 1)]);
        m_[5 * y + 4] = mu(up[10 + y / 2], zp[64 * (y & 1)]);
    }
}
static u128 dotU(const u128 *s) {
    u128 v = 0;
    for (int w = 0; w < 25; w++) {
        u128 t = 0;
        for (int z = 0; z < 64; z++) t ^= mu(zp[z], s[64 * w + z]);
        v ^= mu(t, m_[w]);
    }
    return v;
}
static u128 urc(int d) {
    u128 t = 0;
    for (int z = 0; z < 64; z++)
        if (RC[24 - R + d] >> z & 1) t ^= zp[z];
    return mu(t, m_[0]);
}
static void tab(u128 (*T)[256], const u128 *b, int n) {
    for (int i = 0; i < n; i++) {
        T[i][0] = 0;
        for (int c = 1; c < 256; c++) T[i][c] = T[i][c & (c - 1)] ^ b[8 * i + __builtin_ctz(c)];
    }
}
static u128 rd(uint32_t *st, u128 *c, u128 *v, u128 q0, u128 qi, u128 ti) {
    c[1] = qi;
    c[0] = mu(*v ^ q0, ti) ^ qi;
    u128 r = ch(st, c);
    *v = q0 ^ mu(r, c[0] ^ mu(r, qi));
    return r;
}
static u128 Qf(const u128 *a, const u128 *eta) {
    u128 v = 0;
    for (int z = 0; z < 64; z++) {
        u128 t = 0;
        for (int y = 0; y < 5; y++) {
            const u128 *p = a + 320 * y + z;
            t ^= mu(p[0] ^ p[128], p[64] ^ p[256]) ^ mu(p[128] ^ p[256], p[192] ^ p[256]) ^
                 mu(p[256], p[256] ^ (eta ? eta[y] : 0));
        }
        v ^= mu(t, zp[z]);
    }
    return v;
}
static void etab(const u128 *t, int from) {
    u128 q[32] = {t[nb - 2], t[nb - 1]};
    int n = 2;
    for (int i = from; i < nb - 2; i++) q[n++] = t[i];
    eqt(eh, q, n);
}
#define C 26
static int lm;
static long m, n;
static Z *D, *E, *LA, *LO, *PA, *Bw, *NH;
static u128 be[16], TF[128], TBk[128], *ej, *a1, *b1;
static u64 TW[2][256][4];
static u128 om(long a) {
    u128 r = 0;
    for (int i = 0; i < 16; i++)
        if (a >> i & 1) r ^= be[i];
    return r;
}
static int solve(u128 *M, u128 *I) {
    for (int c = 0; c < 128; c++) {
        int p = c;
        while (p < 128 && !(M[p] >> c & 1)) p++;
        if (p == 128) return 0;
        u128 s = M[p], q = I[p];
        M[p] = M[c];
        I[p] = I[c];
        for (int k = 0; k < 128; k++)
            if (M[k] >> c & 1) M[k] ^= s, I[k] ^= q;
        M[c] = s;
        I[c] = q;
    }
    return 1;
}
static void mk(Z *M, const u128 *L) {
    for (int h = 0; h < 2; h++)
        for (int o = 0; o < 2; o++)
            for (int s = 0; s < 8; s++) {
                u8 AL c[64];
                for (int q = 0; q < 8; q++)
                    for (int b = 0; b < 8; b++)
                        c[8 * q + 7 - b] = L[64 * h + 8 * ((q + s) & 7) + b] >> (64 * o + 8 * q);
                M[16 * h + 2 * s + o] = AF(B64(0x0102040810204080ULL), *(Z *)c);
            }
}
static Z PM;
#define ROT(x, d)                             \
    {                                         \
        Z y = _mm512_permutexvar_epi8(PM, d); \
        x[0] = y;                             \
        x[1] = _mm512_alignr_epi64(y, y, 1);  \
        x[2] = _mm512_alignr_epi64(y, y, 2);  \
        x[3] = _mm512_alignr_epi64(y, y, 3);  \
        x[4] = _mm512_alignr_epi64(y, y, 4);  \
        x[5] = _mm512_alignr_epi64(y, y, 5);  \
        x[6] = _mm512_alignr_epi64(y, y, 6);  \
        x[7] = _mm512_alignr_epi64(y, y, 7);  \
    }
INL void ap(const Z *x, const Z *M, Z *o) {
    Z l = ZE, h = ZE;
    _Pragma("unroll") for (int s = 0; s < 16; s += 2) l = X3(l, AF(x[s], M[2 * s]), AF(x[s + 1], M[2 * s + 2])),
                                                      h = X3(h, AF(x[s], M[2 * s + 1]), AF(x[s + 1], M[2 * s + 3]));
    o[0] = _mm512_permutexvar_epi8(PM, l);
    o[1] = _mm512_permutexvar_epi8(PM, h);
}
#define B1(u, v, t)     \
    u = X(u, AF(v, t)); \
    v = X(v, u);
#define B2(u, v, t)                                  \
    u[0] = X3(u[0], AF(v[0], t[0]), AF(v[1], t[1])); \
    u[1] = X3(u[1], AF(v[0], t[2]), AF(v[1], t[3])); \
    v[0] = X(v[0], u[0]);                            \
    v[1] = X(v[1], u[1]);
static void r4(Z *p, long a, int i, int cnt) {
    Z t[3][4];
    long id[3] = {a >> (i + 1), a >> i, (a >> i) + 2}, s = C << i;
    for (int k = 0; k < 3; k++)
        for (int j = 0; j < 4; j++) t[k][j] = B64(TW[0][id[k] & 255][j] ^ TW[1][id[k] >> 8][j]);
    if (id[2] < 256)
        for (int j = 0; j < cnt; j++) {
            Z a = p[j], b = p[j + s], c = p[j + 2 * s], d = p[j + 3 * s];
            B1(a, c, t[0][0]) B1(b, d, t[0][0]) B1(a, b, t[1][0]) B1(c, d, t[2][0]) p[j] = a;
            p[j + s] = b;
            p[j + 2 * s] = c;
            p[j + 3 * s] = d;
            _mm_prefetch(pfp, _MM_HINT_T1);
            pfp += 64;
        }
    else
        for (int j = 0; j < cnt; j += 2) {
            Z a[2] = {p[j], p[j + 1]}, b[2] = {p[j + s], p[j + s + 1]}, c[2] = {p[j + 2 * s], p[j + 2 * s + 1]},
              d[2] = {p[j + 3 * s], p[j + 3 * s + 1]};
            B2(a, c, t[0])
            B2(b, d, t[0])
            B2(a, b, t[1])
            B2(c, d, t[2])
            for (int k = 0; k < 2; k++)
                p[j + k] = a[k], p[j + s + k] = b[k], p[j + 2 * s + k] = c[k], p[j + 3 * s + k] = d[k];
            _mm_prefetch(pfp, _MM_HINT_T1);
            _mm_prefetch(pfp + 64, _MM_HINT_T1);
            pfp += 128;
        }
}
INL void t16(const Z *s, long st, Z *o) {
    Z a[16], b[16];
    _Pragma("unroll") for (int i = 0; i < 8; i++) a[2 * i] = _mm512_unpacklo_epi32(s[2 * i * st], s[(2 * i + 1) * st]),
                                                        a[2 * i + 1] =
                                                            _mm512_unpackhi_epi32(s[2 * i * st], s[(2 * i + 1) * st]);
    _Pragma("unroll") for (int i = 0; i < 4; i++) _Pragma("unroll") for (int j = 0; j < 2; j++)
        b[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + 2 + j]),
                      b[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + 2 + j]);
    _Pragma("unroll") for (int j = 0; j < 4; j++) {
        Z p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd),
          r = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), u = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
        o[j] = _mm512_shuffle_i32x4(p, r, 0x88);
        o[4 + j] = _mm512_shuffle_i32x4(q, u, 0x88);
        o[8 + j] = _mm512_shuffle_i32x4(p, r, 0xdd);
        o[12 + j] = _mm512_shuffle_i32x4(q, u, 0xdd);
    }
}
static void commit(uint32_t *st) {
    static Z tb[256 * C];
    int T = lm - 8;
    long k = 1L << T;
    for (int lo = 0; lo < 256; lo++)
        for (long c = 0; c < n; c += m) {
            int i = T;
            if (T & 1) {
                i--;
                Z t = B64(TW[0][c >> (8 + i)][0]);
                for (long h = 0; h < k / 2; h++)
                    for (int j = 0; j < C; j++) {
                        Z a = D[(256 * h + lo) * C + j], b = D[(256 * (h + k / 2) + lo) * C + j];
                        B1(a, b, t) tb[h * C + j] = a;
                        tb[(h + k / 2) * C + j] = b;
                    }
            }
            while (i > 0) {
                i -= 2;
                int f = i + 2 == T;
                for (long h = 0; h < k; h += 4 << i) {
                    long a = (c >> 8) + h;
                    Z t0 = B64(TW[0][a >> (i + 1)][0]), t1 = B64(TW[0][a >> i][0]), t2 = B64(TW[0][(a >> i) + 2][0]);
                    for (long g = h; g < h + (1 << i); g++) {
                        const Z *s = f ? D + (256 * g + lo) * C : tb + g * C;
                        long ss = (f ? 256L * C : C) << i;
                        if (i) {
                            Z *o = tb + g * C;
                            long so = C << i;
                            for (int j = 0; j < C; j++) {
                                Z a = s[j], b = s[j + ss], c = s[j + 2 * ss], d = s[j + 3 * ss];
                                if (f)
                                    for (int q = 0; q < 4; q++) _mm_prefetch((char *)(s + C + j + q * ss), _MM_HINT_T1);
                                B1(a, c, t0) B1(b, d, t0) B1(a, b, t1) B1(c, d, t2) o[j] = a;
                                o[j + so] = b;
                                o[j + 2 * so] = c;
                                o[j + 3 * so] = d;
                            }
                        } else {
                            Z *o = E + (c + 256 * g + lo) * C;
                            for (int j = 0; j < C; j++) {
                                Z a = s[j], b = s[j + ss], c = s[j + 2 * ss], d = s[j + 3 * ss];
                                B1(a, c, t0) B1(b, d, t0) B1(a, b, t1) B1(c, d, t2) _mm512_stream_si512(o + j, a);
                                _mm512_stream_si512(o + j + 256 * C, b);
                                _mm512_stream_si512(o + j + 512 * C, c);
                                _mm512_stream_si512(o + j + 768 * C, d);
                            }
                        }
                    }
                }
            }
        }
    _mm_sfence();
    LAP(6) Z key[8], w[16];
    for (int i = 0; i < 8; i++) key[i] = _mm512_set1_epi32(st[i]);
    for (long a = 0; a < n; a += 256) {
        pfp = (char *)(E + (a + 256) * C);
        r4(E + a * C, a, 6, 64 * C);
        for (long b = a; b < a + 256; b += 64) {
            r4(E + b * C, b, 4, 16 * C);
            for (long c = b; c < b + 64; c += 16) {
                r4(E + c * C, c, 2, 4 * C);
                for (long d = c; d < c + 16; d += 4) r4(E + d * C, d, 0, C);
                Z *cv = NH + c / 2;
                for (int j = 0; j < C; j++) {
                    t16(E + c * C + j, C, w);
                    b3(j ? cv : key, w, c / 16, j, cv);
                }
            }
        }
    }
    Z *p = NH;
    for (long q = n / 16; q > 1; q /= 2) {
        for (long i = 0; i < q / 2; i++) b3(key, p + 16 * i, i, 100 + q, p + 8 * q + 8 * i);
        p += 8 * q;
    }
    hash(st, p, 8, 9);
    LAP(6)
}
INL void pr(Z *c, const Z *a, const Z *b) {
    MAC(c[0], a[0], b[0]);
    MAC(c[1], a[1], b[1]);
    Z x = X(a[0], a[1]), y = X(b[0], b[1]);
    MAC(c[2], x, y);
    BAR(c)
}
INL void fm(const Z *l, const Z *d, Z *o, Z r0, Z r1) {
    Z a = X(CL(d[0], r0, 0), CL(d[1], r1, 0)), b = X(CL(d[0], r0, 1), CL(d[1], r1, 1)),
      c = X(CL(d[0], r0, 16), CL(d[1], r1, 16)), e = X(CL(d[0], r0, 17), CL(d[1], r1, 17)),
      t = _mm512_unpackhi_epi64(c, e), l1 = l[1];
    o[0] = X(X3(l[0], _mm512_unpacklo_epi64(a, b), t),
             X3(_mm512_slli_epi64(t, 1), _mm512_slli_epi64(t, 2), _mm512_slli_epi64(t, 7)));
    o[1] = X3(X3(l1, _mm512_unpackhi_epi64(a, b), _mm512_unpacklo_epi64(c, e)), _mm512_srli_epi64(t, 62),
              _mm512_srli_epi64(t, 57));
}
static struct {
    uint32_t root[8];
    u128 vo, as, co[32][2], ci[8][2], vs, cm[12][2], AL sp[128];
    uint32_t n[8];
} px;
static u128 (*cs)[2], rs[32], PH[128], uq[16];
static Z z2[2];
static u128 fin(uint32_t *st, Z *c, int i) {
    cs[i][0] = hx(red(c[0], X3(c[0], c[1], c[2]), c[1]));
    cs[i][1] = hx(red(c[3], X3(c[3], c[4], c[5]), c[4]));
    h1(st, cs[i], 32, 7);
    if (cs == px.ci) gr(st, nb - 2, px.n + i, 1);
    memcpy(rs + i, st, 16);
    return rs[i];
}
INL void rn(uint32_t *st, Z *c, int i, const int R) {
    const int h = (R + 1) / 2, g = (h + 1) / 2;
    u128 r = fin(st, c, i);
    Z r0 = bk(r), r1 = bk(mu(r, (u128)1 << 64));
    for (int k = 0; k < 6; k++) c[k] = ZE;
    for (long j = 0; j < m; j++) {
        Z *a = PA + 2 * R * j, *b = Bw + 2 * R * j, *x = PA + 2 * h * j, *y = Bw + 2 * h * j;
        for (int k = 0; k < h; k++) {
            for (int q = 0; q < 4; q++)
                _mm_prefetch((char *)(a + 16 * R + 4 * k + q), _MM_HINT_T1),
                    _mm_prefetch((char *)(b + 16 * R + 4 * k + q), _MM_HINT_T1);
            if (k + h < R)
                fm(a + 2 * k, a + 2 * k + 2 * h, x + 2 * k, r0, r1);
            else
                x[2 * k] = a[2 * k], x[2 * k + 1] = a[2 * k + 1];
            fm(k + h < R ? b + 2 * k + 2 * h : z2, b + 2 * k, y + 2 * k, r0, r1);
        }
        for (int k = 0; k + g < h; k++) pr(c, x + 2 * k, y + 2 * k + 2 * g), pr(c + 3, x + 2 * k + 2 * g, y + 2 * k);
    }
}
static int LM[25], NC, LC, jS, nj, GR; // LM: lane of each packed word; GR: groups of 8 calls per wallet
static u128 AL gam[1024], gg[1024][128], bb[1024], g2[1024][128], s2[1024][128], ec[1024];
#define SM(i) (64 * LM[(i) / 64] + (i) % 64)
#define SJ(o) (jS + 8 * ((o) / 64) + 2 * ((o) % 4) + ((o) / 4) % 2)
static int SO[68][13][8];
void bw_init(int), bw_make(int, int), bw_shape(int), col_tab(const Z *), col_ptr(void **, int *);
int bw_front(int, int);
const void *bw_table(void *, int *);
char *bw_rec(int *), *bw_cache();
static void *cp[6];
static int cq[5], rq[2];
static char *rec;
static uint32_t dg[16], tg[8];
static void put(Z *T, int i, u128 (*s)[16]) {
    for (int j = 0; j < nj; j++)
        for (int p = 0; p < 13; p++) {
            u64 *o = (u64 *)(T + (GR * i + j / 8) * C + 2 * p) + j % 8;
            o[0] = s[j][p];
            o[8] = s[j][p] >> 64;
        }
}
static void table(void) {
    int nz;
    const void *T = bw_table(dg, &nz);
    memset(tg, 0, 32);
    tg[0] = 2;
    hash(tg, T, nz, 30);
}
// step 0: bind the parameters, the commitment, the table and all records, then draw the weights of the constraints
static int keep; // 1: reuse the weights of the previous run, as if they were known before the commitment
static void step0(uint32_t *st) {
    static Z co[184];
    uint32_t h[12] = {1, nb, R, 310, nb - 2, 7, NC, GR, nj, jS, cq[2], cq[3]};
    h1(st, h, 48, 40);
    h1(st, dg, 32, 41);
    h1(st, dg + 8, 32, 42);
    h1(st, tg, 32, 43);
    hash(st, (Z *)rec, 32 * NC, 44);
    if (!keep) xof(st, (Z *)gam, 256, 20), xof(st, co, 184, 21);
    for (int i = 0; i < NC; i++) {
        bw_shape(i);
        col_tab(co);
        put(LA, i, cp[1]);
        put(LO, i, cp[2]);
        memcpy(gg[i], cp[3], 2048);
        bb[i] = *(u128 *)cp[4];
    }
}
// the block prover checks each upload and lists its calls; chk=0 keeps uploads that fail
static void front(int chk) {
    t0 = now_ns();
    for (int i = 0; i < NC; i++) {
        if (bw_front(i, 1) && chk) abort();
        put(D, i, cp[0]);
    }
    LAP(10)
}
static u128 lmv(uint32_t *st, int P) {
    u128 v = px.vs, r[12];
    for (int i = 0; i < 1 << LC; i++)
        for (int c = 0; c < 128; c++) g2[i][c] = i < NC ? mu(gam[i], gg[i][c]) : 0;
    if (P) {
        memset(s2, 0, 2048 << LC);
        v = 0;
        for (int i = 0; i < NC; i++) {
            for (int o = 0; o < 128; o++)
                for (int h = 0; h < 2; h++)
                    for (u64 x = ((u64 *)(D + (GR * i + SJ(o) / 8) * C + o % 64 / 8 * 2 + h))[SJ(o) % 8]; x; x &= x - 1)
                        ((u64 *)(s2[i] + 64 * h + __builtin_ctzll(x)))[o / 64] |= 1ULL << o % 64;
            for (int c = 0; c < 128; c++) v ^= mu(g2[i][c], s2[i][c]);
        }
        px.vs = v;
    }
    h1(st, &px.vs, 16, 8);
    u128 *a = s2[0], *b = g2[0];
    for (int i = LC - 1; i >= 0; i--) {
        long h = 128L << i;
        u128 *c = px.cm[i];
        if (P) {
            c[0] = c[1] = 0;
            for (long j = 0; j < h; j++) c[0] ^= mu(a[j], b[j + h]), c[1] ^= mu(a[j + h], b[j]);
        }
        u128 x = r[i] = ch(st, c);
        v = c[0] ^ mu(x, v ^ mu(x, c[1]));
        for (long j = 0; j < h; j++) {
            if (P) a[j] ^= mu(x, a[j + h]);
            b[j] = mu(x, b[j]) ^ b[j + h];
        }
    }
    if (P) memcpy(px.sp, a, 2048);
    for (int c = 0; c < 128; c++) v ^= mu(b[c], px.sp[c]);
    hash(st, (Z *)px.sp, 32, 21);
    ec[0] = 1;
    for (int i = 0; i < LC; i++)
        for (int j = 0; j < 1 << i; j++) ec[j + (1 << i)] = mu(ec[j], r[i]);
    return v;
}
static Z *row, *cols;
static u128 TP[16][256];
#define NQ 310
static u128 apt(u128 (*T)[256], u128 x) {
    u128 y = 0;
    for (int q = 0; q < 16; q++) y ^= T[q][((u8 *)&x)[q]];
    return y;
}
static void rsw(uint32_t *st, const u128 *r, u128 *e8) {
    static Z o[40];
    xof(st, o, 8, 3);
    memcpy(uq, o, 256);
    xof(st, o, 32, 4);
    memcpy(PH, o, 2048);
    tab(TP, PH, 16);
    u128 t[32] = {r[V], r[nb - 2], r[nb - 1]};
    eqt(e8, t, 3);
    for (int i = 0; i < lm; i++) t[i] = r[i + (i >= V)];
    eqt(ej, t, lm);
}
INL void ipg(uint32_t *st, const Z *S, const Z *L, const u128 *r, const int f) {
    static Z MC[32], MP[13][32];
    Z el[2], c[9] = {ZE, ZE, ZE, ZE, ZE, ZE, ZE, ZE, ZE};
    mk(MC, TF);
    cs = f ? px.ci : px.co;
    if (f) {
        u128 e8[8];
        rsw(st, r, e8);
        for (int p = 0; p < 13; p++) {
            u128 Lm[128], x = uq[p];
            for (int i = 0; i < 128; i++) Lm[i] = apt(TP, x), x = mu(x, 2);
            mk(MP[p], Lm);
        }
        for (int l = 0; l < 8; l++) ((u64 *)el)[l] = e8[l], ((u64 *)el)[8 + l] = e8[l] >> 64;
    }
    for (long j = 0; j < m; j++) {
        Z x[16], e[2], a[C], b[C], g0 = bk(gam[j / GR]), g1 = bk(mu(gam[j / GR], (u128)1 << 64));
        if (f) {
            fm(z2, el, e, bk(ej[j]), bk(mu(ej[j], (u128)1 << 64)));
            ROT(x, e[0]) ROT((x + 8), e[1]) for (int p = 0; p < 13; p++) {
                ap(x, MP[p], b + 2 * p);
                fm(b + 2 * p, L + j * C + 2 * p, b + 2 * p, g0, g1);
            }
            if (j % GR >= jS / 8 && j % GR <= jS / 8 + 2 && j / GR < NC) {
                u128 y = mu(uq[15], ec[j / GR]);
                for (int p = 0; p < 8; p++)
                    for (int l = 0; l < 8; l++) {
                        int o = SO[j % GR][p][l];
                        if (o) {
                            u128 w = apt(TP, mu(y, (u128)1 << (o - 1)));
                            ((u64 *)(b + 2 * p))[l] ^= w;
                            ((u64 *)(b + 2 * p + 1))[l] ^= w >> 64;
                        }
                    }
            }
        } else
            for (int p = 0; p < 13; p++) fm(z2, L + j * C + 2 * p, b + 2 * p, g0, g1);
        for (int p = 0; p < 13; p++) {
            for (int q = 0; q < 2; q++)
                _mm_prefetch((char *)(S + (j + 8) * C + 2 * p + q), _MM_HINT_T1),
                    _mm_prefetch((char *)(L + (j + 8) * C + 2 * p + q), _MM_HINT_T1);
            ROT(x, S[j * C + 2 * p]) ROT((x + 8), S[j * C + 2 * p + 1]) ap(x, MC, a + 2 * p);
            if (!f) pr(c + 6, a + 2 * p, b + 2 * p);
        }
        for (int k = 0; k < 6; k++) pr(c, a + 2 * k, b + 2 * k + 14), pr(c + 3, a + 2 * k + 14, b + 2 * k);
        for (int k = 0; k < C; k++)
            _mm512_stream_si512(PA + j * C + k, a[k]), _mm512_stream_si512(Bw + j * C + k, b[k]);
    }
    _mm_sfence();
    if (!f) {
        px.vo = hx(red(c[6], X3(c[6], c[7], c[8]), c[7]));
        h1(st, &px.vo, 16, 6);
    }
    rn(st, c, 0, 13);
    rn(st, c, 1, 7);
    rn(st, c, 2, 4);
    rn(st, c, 3, 2);
    for (long j = 0; j < m; j += 8)
        for (int s = 0; s < 4; s++) {
            Z *p = (s & 2 ? Bw : PA) + 2 * j + (s & 1);
            u64 AL t[64];
            for (int k = 0; k < 8; k++)
                for (int l = 0; l < 8; l++) t[8 * l + k] = ((u64 *)(p + 2 * k))[l];
            for (int k = 0; k < 8; k++) p[2 * k] = ((Z *)t)[k];
        }
    m /= 8;
    for (long j = 0; j < m; j++)
        for (int k = 0; k < 4; k++)
            pr(c, PA + 16 * j + 2 * k, Bw + 16 * j + 2 * k + 8),
                pr(c + 3, PA + 16 * j + 2 * k + 8, Bw + 16 * j + 2 * k);
    rn(st, c, 4, 8);
    rn(st, c, 5, 4);
    rn(st, c, 6, 2);
    m *= 8;
}
#define SP(P, j) (((u64 *)(P + (j) / 8 * 2))[(j) % 8] | (u128)((u64 *)(P + (j) / 8 * 2 + 1))[(j) % 8] << 64)
#define GW(P, j, p, l) (((u64 *)(P + (j) * C + 2 * (p)))[l] | (u128)((u64 *)(P + (j) * C + 2 * (p) + 1))[l] << 64)
static u128 totau(u128 *t) {
    u128 s = 1;
    for (int i = 0; i < nb; i++) {
        u128 r = i == V ? rs[6] : i >= nb - 2 ? rs[3 + nb - i] : rs[6 + lm - (i - (i > V))], x = inv(r ^ 1);
        t[i] = mu(r, x);
        s = mu(s, x);
    }
    return s;
}
static void mats(const u128 *, const u128 *, int);
static void topp(uint32_t *st, u128 *t) {
    step0(st);
    LAP(11) lmv(st, 1);
    LAP(8) ipg(st, OUT, LO, 0, 0);
    for (long j = 0; j < m; j++) a1[j] = SP(PA, j), b1[j] = SP(Bw, j);
    for (int i = 0; i < lm; i++) {
        long h = m >> (i + 1);
        u128 *c = px.co[7 + i];
        c[0] = c[1] = 0;
        for (long j = 0; j < h; j++) c[0] ^= mu(a1[j], b1[j + h]), c[1] ^= mu(a1[j + h], b1[j]);
        u128 r = rs[7 + i] = ch(st, c);
        for (long j = 0; j < h; j++) a1[j] ^= mu(r, a1[j + h]), b1[j] = mu(r, b1[j]) ^ b1[j + h];
    }
    px.as = a1[0];
    totau(t);
    LAP(7) u128 o[25], rr[16], e[512];
    static Z bf[1600], ac[1600], sb[50 * H];
    for (int i = 0; i < 25; i++) o[i] = 1, off[i] = 0;
    memcpy(rr, t, 256);
    rr[V] = t[V + 1];
    rr[V + 1] = t[V];
    eqt(e, rr, V + 2);
    mats(o, e, H / 2);
    eqt(eh, t + V + 2, nb - V - 4);
    memset(ac, 0, sizeof ac);
    for (long g = 0; g < NBk / 2; g++) {
        for (int j = 0; j < 2 * H; j++)
            for (int i = 0; i < 25; i++) sb[25 * j + LM[i]] = OUT[(2 * g * H + j) * C + i];
        pfp = (char *)(OUT + (2 * g + 2) * H * C);
        fold2(sb, bf);
        Z r0 = bk(eh[g]), r1 = bk(mu(eh[g], (u128)1 << 64));
        for (int i = 0; i < 1600; i += 2) fm(ac + i, bf + i, ac + i, r0, r1);
    }
    eqt(e, t + nb - 2, 2);
    for (int w = 0; w < 25; w++)
        for (int z = 0; z < 64; z++) {
            u128 y = 0;
            for (int l = 0; l < 4; l++) {
                u64 *p = (u64 *)(ac + 50 * (z / 2) + 2 * w) + 2 * l + (z & 1);
                y ^= mu(e[l], p[0] | (u128)p[8] << 64);
            }
            pf[R].s[64 * w + z] = y;
        }
    hash(st, (Z *)pf[R].s, 400, 5);
    LAP(8)
}
static uint32_t pth[NQ][16][8];
static Z tp16[8];
static u64 vm;
static Z qs[32];
static void botp(uint32_t *st, u128 *r) {
    ipg(st, D, LA, r, 1);
    memcpy(row, PA, 16 * m);
    hash(st, row, m / 4, 11);
    xof(st, qs, 24, 12);
    for (int i = 0; i < NQ; i++) {
        long q = ((uint32_t *)qs)[i] % n, g = q / 16;
        memcpy(cols + i * C, E + q * C, 64 * C);
        Z *p = NH;
        int l = 0;
        for (long c = n / 16; c > 1; p += 8 * c, c /= 2, g /= 2, l++)
            for (int w = 0; w < 8; w++) pth[i][l][w] = ((uint32_t *)(p + 8 * (g ^ 1) + w))[q % 16];
        memcpy(tp16, p, 512);
    }
    LAP(9)
}
static int mrk(int i, long q) {
    Z key[8], cv[8], w[16];
    for (int j = 0; j < 8; j++) key[j] = _mm512_set1_epi32(!j);
    for (int j = 0; j < C; j++) {
        for (int x = 0; x < 16; x++) w[x] = _mm512_set1_epi32(((uint32_t *)(cols + i * C + j))[x]);
        b3(j ? cv : key, w, q / 16, j, cv);
    }
    long g = q / 16;
    int l = 0;
    for (long c = n / 16; c > 1; c /= 2, g /= 2, l++) {
        for (int x = 0; x < 8; x++) w[8 * (g & 1) + x] = cv[x], w[8 * (~g & 1) + x] = _mm512_set1_epi32(pth[i][l][x]);
        b3(key, w, g / 2, 100 + c, cv);
    }
    for (int x = 0; x < 8; x++)
        if (((uint32_t *)(cv + x))[q % 16] != ((uint32_t *)(tp16 + x))[q % 16]) return 1;
    return 0;
}
static u128 wa[13][8], wb[13][8], beta;
static u64 vd, vf, vw;
static u128 vr(uint32_t *st, u128 v, u128 (*c)[2], int k) {
    for (int i = 0; i < k; i++) {
        rs[i] = ch(st, c[i]);
        if (c == px.ci) gr(st, nb - 2, px.n + i, 0), memcpy(rs + i, st, 16);
        v = c[i][0] ^ mu(rs[i], v ^ mu(rs[i], c[i][1]));
    }
    int Rs[7] = {13, 7, 4, 2, 8, 4, 2};
    for (int p = 0; p < 13; p++)
        for (int l = 0; l < 8; l++) {
            u128 x = 1, y = 1;
            int i = p;
            for (int k = 0; k < 7; k++) {
                if (k == 4) i = l;
                int h = (Rs[k] + 1) / 2;
                if (i >= h)
                    x = mu(x, rs[k]), i -= h;
                else
                    y = mu(y, rs[k]);
            }
            wa[p][l] = x;
            wb[p][l] = y;
        }
    return v;
}
static void dn(const Z *L) {
    vd -= now_ns();
    for (long j = 0; j < m; j++) {
        u128 b = 0;
        for (int p = 0; p < 13; p++)
            for (int l = 0; l < 8; l++) b ^= mu(GW(L, j, p, l), wb[p][l]);
        b = mu(b, gam[j / GR]);
        if (L == LA && j / GR < NC)
            for (int p = 0; p < 8; p++)
                for (int l = 0; l < 8; l++) {
                    int o = SO[j % GR][p][l];
                    if (o) b ^= mu(wb[p][l], apt(TP, mu(mu(uq[15], ec[j / GR]), (u128)1 << (o - 1))));
                }
        b1[j] = b;
    }
    vd += now_ns();
}
static int topv(uint32_t *st, u128 *t) {
    memcpy(st, px.root, 32);
    gbad = 0;
    vf -= now_ns();
    for (int i = 0; i < NC; i++)
        if (!notab && (memcmp(rec + 2048 * i + 256, dg, 64) || memcmp(rec + 2048 * i + 208, dg, 32)) || bw_front(i, 0))
            return 198;
    vf += now_ns();
    vw -= now_ns();
    step0(st);
    vw += now_ns();
    if (lmv(st, 0)) return 199;
    beta = px.vs;
    for (int i = 0; i < NC; i++) beta ^= mu(gam[i], bb[i]);
    h1(st, &px.vo, 16, 6);
    u128 v = vr(st, px.vo, px.co, 7 + lm);
    dn(LO);
    for (int i = 0; i < lm; i++) {
        long h = m >> (i + 1);
        for (long j = 0; j < h; j++) b1[j] = mu(rs[7 + i], b1[j]) ^ b1[j + h];
    }
    if (v != mu(px.as, b1[0])) return 200;
    v = mu(px.as, totau(t));
    for (int i = 0; i < 1600; i++) v ^= mu(mu(wa[i / 128][0], TF[i % 128]), pf[R].s[SM(i)]);
    hash(st, (Z *)pf[R].s, 400, 5);
    return v ? 201 : 0;
}
static u128 TT2[16][256];
static int botv(uint32_t *st, u128 *r) {
    u128 e8[8], v = beta ^ px.vo, ps[128];
    static u128 TS[16][256];
    rsw(st, r, e8);
    for (int c = 0; c < 128; c++) {
        u128 s = mu(uq[15], px.sp[c]);
        for (int i = c; i < 1600; i += 128) s ^= mu(uq[i / 128], pf[0].s[SM(i)]);
        v ^= mu(apt(TP, s), TF[c]);
    }
    v = vr(st, v, px.ci, 7);
    dn(LA);
    memset(ps, 0, 2048);
    for (int p = 0; p < 13; p++)
        for (int l = 0; l < 8; l++) {
            u128 x = mu(uq[p], e8[l]);
            for (int i = 0; i < 128; i++) ps[i] ^= mu(wb[p][l], apt(TP, x)), x = mu(x, 2);
        }
    tab(TS, ps, 16);
    for (long j = 0; j < m; j++) v ^= mu(a1[j] = a1[j + m] = SP(row, j), b1[j] ^ apt(TS, ej[j]));
    if (v) return 202;
    for (int i = lm - 1; i >= 0; i--)
        for (long a = 0; a < n; a += 2L << i) {
            u128 s = om(a >> i);
            for (long j = a; j < a + (1L << i); j++) a1[j + (1L << i)] ^= a1[j] ^= mu(s, a1[j + (1L << i)]);
        }
    hash(st, row, m / 4, 11);
    xof(st, qs, 24, 12);
    for (int i = 0; i < NQ; i++) {
        long q = ((uint32_t *)qs)[i] % n;
        u128 y = a1[q];
        for (int p = 0; p < 13; p++)
            for (int l = 0; l < 8; l++) y ^= mu(wa[p][l], apt(TT2, GW(cols, i, p, l)));
        if (y) return 203;
        vm -= now_ns();
        y = mrk(i, q);
        vm += now_ns();
        if (y) return 204;
    }
    uint32_t h[8] = {1};
    hash(h, tp16, 8, 9);
    return memcmp(h, px.root, 32) ? 205 : gbad ? 206 : 0;
}
static void mats(const u128 *c, const u128 *e, int n) {
    for (int w = 0; w < 25; w++) {
        Z r0 = bk(c[w]), r1 = bk(mu(c[w], (u128)1 << 64));
        for (int b = 0; b < n; b += 4) {
            Z x[8], o[8];
            for (int i = 0; i < 8; i++) {
                u128 AL y[4] = {e[8 * b + i], e[8 * b + 8 + i], e[8 * b + 16 + i], e[8 * b + 24 + i]};
                x[i] = mfix(*(Z *)y, r0, r1, ZE);
            }
            t8(x, o);
            for (int i = 0; i < 8; i++) {
                u128 AL y[4];
                *(Z *)y = AF(B64(0x0102040810204080ULL), o[i]);
                for (int k = 0; k < 4; k++) memcpy(FMx[w][b + k] + 2 * i, y + k, 16);
            }
        }
    }
}
static void prove(int fd, long fj, u64 fl) {
    uint32_t st[8] = {1};
    t0 = now_ns();
    commit(st);
    memcpy(px.root, st, 32);
    for (long j = 0; j < NBk * H; j++) {
        Z s[25];
        _Pragma("unroll") for (int i = 0; i < 25; i++) s[LM[i]] = D[C * j + i];
        for (int d = 0; d < R; d++) rnd8(s, A + (d * NBk * H + j) * 25, RC[24 - R + d], d == fd && j == fj ? fl : 0);
        _Pragma("unroll") for (int i = 0; i < 25; i++) OUT[C * j + i] = s[LM[i]];
    }
    _mm_sfence();
    LAP(0)
    static u128 AL t[32], r[32], ti[33], TI[16][256], TB[32][256], G[729], a[4][1600], e[512];
    u128 v = 0;
    topp(st, t);
    for (int d = R - 1; d >= 0; d--) {
        Lay *L = pf + d;
        chalU(st, &L->n, 1);
        v = dotU(pf[d + 1].s) ^ urc(d);
        {
            u128 M[128], I[128];
            for (int i = 0; i < 128; i++) M[i] = zp[i], I[i] = (u128)1 << i;
            for (int c = 0; c < 128; c++) {
                int p = c;
                while (!(M[p] >> c & 1)) p++;
                u128 s = M[p], q = I[p];
                M[p] = M[c];
                I[p] = I[c];
                for (int k = 0; k < 128; k++) {
                    u128 m = -(M[k] >> c & 1);
                    M[k] ^= s & m;
                    I[k] ^= q & m;
                }
                M[c] = s;
                I[c] = q;
            }
            tab(TI, I, 16);
            tab(TB, zp, 32);
        }
        ti[0] = 1;
        for (int i = 0; i < nb; i++) ti[i + 1] = mu(ti[i], t[i]);
        {
            u128 x = inv(ti[nb]);
            for (int i = nb - 1; i >= 0; i--) {
                ti[i] = mu(ti[i], x);
                x = mu(x, t[i]);
            }
        }
        etab(t, V);
        memset(TT, 0, P3[V] * 192);
        const Z *Ad = A + d * NBk * H * 25;
        LAP(1)
        for (long g = 0; g < NBk; g++) {
            for (int l = 0; l < 8; l++)
                for (int p = 0; p < 13; p++) {
                    u128 x = mu(eh[8 * g + 4 * (l & 1) + l / 2], up[p]), y = 0;
                    for (int i = 0; i < 16; i++) y ^= TI[i][((u8 *)&x)[i]];
                    ((u64 *)(W + 3 * p))[l] = y;
                    ((u64 *)(W + 3 * p + 1))[l] = y >> 64;
                    ((u64 *)(W + 3 * p + 2))[l] = y ^ y >> 64;
                }
            pfp = (char *)(Ad + (g + 1) * H * 25);
            grid(Ad + g * H * 25, V, 0, 0);
        }
        LAP(2)
        for (int p = 0; p < P3[V]; p++) {
            u128 l = hx(TT[3 * p]), h = hx(TT[3 * p + 1]), m = hx(TT[3 * p + 2]) ^ l ^ h, y = 0;
            l ^= m << 64;
            h ^= m >> 64;
            for (int i = 0; i < 16; i++) y ^= TB[i][((u8 *)&l)[i]] ^ TB[16 + i][((u8 *)&h)[i]];
            G[p] = y;
        }
        for (int i = 0; i < V; i++) {
            u128 q[3] = {0};
            eqt(e, t + i + 1, V - i - 1);
            for (int x = 0; x < 1 << (V - i - 1); x++) {
                int p = 0;
                for (int b = 0; b < V - i - 1; b++) p += (x >> b & 1) * P3[b + 1];
                for (int k = 0; k < 3; k++) q[k] ^= mu(e[x], G[p + k]);
            }
            r[i] = rd(st, L->c[i], &v, q[0], q[2], ti[i]);
            for (int p = 0; p < P3[V - i - 1]; p++)
                G[p] = G[3 * p] ^ mu(r[i], G[3 * p] ^ G[3 * p + 1] ^ G[3 * p + 2] ^ mu(r[i], G[3 * p + 2]));
        }
        u128 c[25], ci[25], eta[5], kap = 0, sz = 0;
        for (int z = 0; z < 64; z++) sz ^= zp[z], ZT[z][0] = bk(zp[z]), ZT[z][1] = bk(mu(zp[z], (u128)1 << 64));
        for (int y = 0; y < 5; y++) {
            u128 *m = m_ + 5 * y, *k = c + 5 * y, *i = ci + 5 * y, *o = off + 5 * y, l[5];
            u128 p = mu(m[1], m[3]), q = mu(m[0], mu(m[2], m[4])), x = sq(inv(mu(p, q)), 127);
            for (int j = 0; j < 5; j++) {
                k[(j + 1) % 5] = mu(x, mu(m[j], mu(m[(j + 2) % 5], m[(j + 4) % 5])));
                i[(j + 1) % 5] = mu(x, mu(m[(j + 1) % 5], m[(j + 3) % 5]));
            }
            eta[y] = 0;
            for (int j = 0; j < 5; j++) eta[y] ^= l[j] = mu(m[j] ^ m[(j + 3) % 5], i[j]);
            o[4] = 0;
            o[1] = l[0];
            o[2] = l[3];
            o[3] = l[2] ^ o[1];
            o[0] = l[1] ^ o[2];
            kap ^= mu(o[0] ^ o[2], o[1]) ^ mu(o[2], o[3]);
            ET[y][0] = B64((u64)eta[y]);
            ET[y][1] = B64((u64)(eta[y] >> 64));
        }
        kap = mu(kap, sz);
        eqt(e, r, V);
        mats(c, e, H / 8);
        etab(t, V + 2);
        u128 q[8] = {kap, 0, kap, 0, kap, 0, 0, 0};
        static Z bf[6400];
        LAP(1)
        for (long g = 0; g < NBk; g += 2) {
            Z Rr[16];
            memset(Rr, 0, 1024);
            pfp = (char *)(Ad + (g + 1) * H * 25);
            fold(Ad + g * H * 25, bf);
            fold(Ad + (g + 1) * H * 25, bf + 3200);
            LAP(3) for (int z = 0; z < 32; z++) {
                Z *o = bf + 50 * z;
                msg(o, o + 1600, z, Rr);
                msg(o + 3200, o + 4800, z, Rr + 4);
                msg(o + 1600, o + 4800, z, Rr + 8);
                msgI(o, z, Rr + 12);
            }
            for (int k = 0; k < 4; k++) wadd(Rr + 4 * k, eh + 2 * g, q + 2 * k);
            LAP(5)
        }
        {
            u128 x = r[V] =
                rd(st, L->c[V], &v, q[0] ^ mu(t[V + 1], q[0] ^ q[2]), q[1] ^ mu(t[V + 1], q[1] ^ q[3]), ti[V]);
            r[V + 1] = rd(st, L->c[V + 1], &v, q[0] ^ mu(x, q[0] ^ q[4] ^ q[1] ^ mu(x, q[1])),
                          q[6] ^ mu(x, q[6] ^ q[5] ^ q[7] ^ mu(x, q[7])), ti[V + 1]);
            u128 rr[16];
            memcpy(rr, r, 256);
            rr[V] = r[V + 1];
            rr[V + 1] = x;
            eqt(e, rr, V + 2);
            mats(c, e, H / 2);
        }
        etab(t, V + 3);
        q[0] = kap;
        q[1] = 0;
        LAP(1)
        for (long g = 0; g < NBk; g += 4) {
            Z Rr[4] = {ZE, ZE, ZE, ZE}, *o = KS + 800 * g;
            pfp = (char *)(Ad + (g + 2) * H * 25);
            fold2(Ad + g * H * 25, bf);
            fold2(Ad + (g + 2) * H * 25, bf + 1600);
            LAP(3) for (int z = 0; z < 32; z++) {
                msg(bf + 50 * z, bf + 1600 + 50 * z, z, Rr);
                for (int i = 0; i < 50; i++)
                    _mm512_stream_si512(o + 50 * z + i, bf[50 * z + i]),
                        _mm512_stream_si512(o + 1600 + 50 * z + i, bf[1600 + 50 * z + i]);
            }
            wadd(Rr, eh + g, q);
            LAP(4)
        }
        _mm_sfence();
        for (int i = V + 2;; i++) {
            r[i] = rd(st, L->c[i], &v, q[0], q[1], ti[i]);
            Z r0 = bk(r[i]), r1 = bk(mu(r[i], (u128)1 << 64));
            long n = NBk >> (i - V);
            if (n == 1) {
                for (int z = 0; z < 32; z++) kfold(KS + 50 * z, KS + 1600 + 50 * z, KS + 50 * z, r0, r1);
                break;
            }
            etab(t, i + 2);
            q[0] = kap;
            q[1] = 0;
            for (long m = 0; m < n / 2; m++) {
                Z *s = KS + 6400 * m, *o = KS + 3200 * m, Rr[4] = {ZE, ZE, ZE, ZE};
                pfp = (char *)(s + 6400);
                for (int z = 0; z < 32; z++) {
                    kfold(s + 50 * z, s + 1600 + 50 * z, o + 50 * z, r0, r1);
                    kfold(s + 3200 + 50 * z, s + 4800 + 50 * z, o + 1600 + 50 * z, r0, r1);
                    msg(o + 50 * z, o + 1600 + 50 * z, z, Rr);
                }
                wadd(Rr, eh + 4 * m, q);
            }
        }
        LAP(4)
        for (int w = 0; w < 25; w++)
            for (int z = 0; z < 64; z++)
                for (int l = 0; l < 4; l++) {
                    u64 *p = (u64 *)(KS + 50 * (z / 2) + 2 * w) + 2 * l + (z & 1);
                    a[l][64 * w + z] = p[0] | (u128)p[8] << 64;
                }
        for (int i = 0; i < 1600; i++) a[1][i] ^= a[0][i], a[3][i] ^= a[2][i];
        u128 x = Qf(a[0], eta), y = Qf(a[1], 0);
        x ^= mu(t[nb - 1], x ^ Qf(a[2], eta));
        y ^= mu(t[nb - 1], y ^ Qf(a[3], 0));
        x = r[nb - 2] = rd(st, L->c[nb - 2], &v, x ^ kap, y, ti[nb - 2]);
        for (int i = 0; i < 1600; i++) a[0][i] ^= mu(x, a[1][i]), a[2][i] ^= mu(x, a[3][i]) ^ a[0][i];
        x = r[nb - 1] = rd(st, L->c[nb - 1], &v, Qf(a[0], eta) ^ kap, Qf(a[2], 0), ti[nb - 1]);
        u128 *s = L->s, p[320] = {0}, p2[320], p0[320];
        for (int w = 0; w < 25; w++)
            for (int z = 0; z < 64; z++) {
                int i = 64 * PI(w) + (z + RO[w]) % 64;
                p[w % 5 * 64 + z] ^= s[64 * w + z] = mu(a[0][i] ^ mu(x, a[2][i]) ^ off[i / 64], ci[i / 64]);
            }
        memcpy(p0, p, sizeof p);
        for (int k = 0; k < 8; k++)
            if (k != 6) {
                int m = (1 << k) % 5;
                for (int i = 0; i < 320; i++)
                    p2[i] =
                        p[i] ^ p[(i / 64 + 5 - m) % 5 * 64 + i % 64] ^ p[(i / 64 + m) % 5 * 64 + ((i - (1 << k)) & 63)];
                memcpy(p, p2, sizeof p);
            }
        for (int i = 0; i < 1600; i++) s[i] ^= p[i % 320] ^ p0[i % 320];
        hash(st, (Z *)s, 400, 5);
        memcpy(t, r, sizeof t);
        LAP(1)
    }
    botp(st, t);
}
static int verify(void) {
    uint32_t st[8] = {1};
    static u128 AL t[32], a[1600], b[1600], p[320];
    u128 v;
    vd = vf = vw = vm = 0;
    int e = topv(st, t);
    if (e) return e;
    for (int d = R - 1; d >= 0; d--) {
        Lay *L = pf + d;
        chalU(st, &L->n, 0);
        v = dotU(pf[d + 1].s);
        v ^= urc(d);
        for (int i = 0; i < nb; i++) {
            u128 *c = L->c[i];
            v ^= mu(t[i], c[0] ^ c[1]);
            t[i] = ch(st, c);
            v ^= mu(t[i], c[0] ^ mu(t[i], c[1]));
        }
        memset(p, 0, sizeof p);
        for (int i = 0; i < 1600; i++) p[i % 320] ^= L->s[i];
        for (int w = 0; w < 25; w++)
            for (int z = 0; z < 64; z++)
                a[64 * PI(w) + (z + RO[w]) % 64] =
                    L->s[64 * w + z] ^ p[(w + 4) % 5 * 64 + z] ^ p[(w + 1) % 5 * 64 + (z + 63) % 64];
        for (int i = 0; i < 1600; i++) {
            int y = i / 320 * 320;
            b[i] = a[i] ^ mu(a[y + (i + 64) % 320] ^ 1, a[y + (i + 128) % 320]);
        }
        if (dotU(b) != v) return d + 1;
        hash(st, (Z *)L->s, 400, 5);
    }
    return botv(st, t);
}
// weighted sum over the words of one group of 8 calls
static u128 ge(long j) {
    static Z a[25];
    Z s[26];
    for (int i = 0; i < 25; i++) s[LM[i]] = D[C * j + i];
    for (int d = 0; d < R; d++) rnd8(s, a, RC[24 - R + d], 0);
    _mm_sfence();
    for (int i = 0; i < 25; i++) OUT[C * j + i] = s[LM[i]];
    u128 e = 0;
    for (int p = 0; p < 13; p++)
        for (int l = 0; l < 8; l++)
            e ^= mu(GW(LA, j, p, l), apt(TT2, GW(D, j, p, l))) ^ mu(GW(LO, j, p, l), apt(TT2, GW(OUT, j, p, l)));
    return mu(e, gam[j / GR]);
}
// a prover that knows the weights cancels the error of a false statement: it flips one input bit in some of 128 groups,
// chosen by linear algebra
static int forge(void) {
    u128 e = px.vs, M[128], I[128];
    for (int i = 0; i < NC; i++) e ^= mu(gam[i], bb[i]);
    for (long j = 0; j < (long)NC * GR; j++) e ^= ge(j);
    for (;;) {
        for (int k = 0; k < 128; k++) {
            long j = GR * (k / 16) + k % 16;
            u128 a = ge(j);
            ((u64 *)(D + j * C))[0] ^= 1;
            M[k] = a ^ ge(j);
            ((u64 *)(D + j * C))[0] ^= 1;
            I[k] = (u128)1 << k;
        }
        if (solve(M, I)) break;
        long j = GR * (rand() % 8) + rand() % 16;
        e ^= ge(j);
        ((u64 *)(D + j * C))[1] ^= 1ULL << rand() % 64;
        ((u64 *)(D + j * C + 2))[0] ^= 1ULL << rand() % 64;
        e ^= ge(j);
    }
    u128 x = app(I, e);
    for (int k = 0; k < 128; k++)
        if (x >> k & 1) ((u64 *)(D + (GR * (k / 16) + k % 16) * C))[0] ^= 1;
    keep = 1;
    prove(-1, 0, 0);
    int r = !verify();
    keep = 0;
    prove(-1, 0, 0);
    return r + 2 * !verify();
}
static void *al(long n) {
    void *p = mmap(0, n + (1 << 22), 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    madvise(p, n + (1 << 22), MADV_HUGEPAGE);
    memset(p, 0, n);
    return p;
}
static int cmp(const void *a, const void *b) {
    double x = *(double *)a, y = *(double *)b;
    return x < y ? -1 : x > y;
}
// arguments: log2 of the calls, repetitions, tests
int main(int c, char **v) {
    nb = atoi(v[1]);
    int reps = atoi(v[2]), nt = atoi(v[3]);
    ng = nb - V - 3;
    NBk = 1L << ng;
    long B = 1L << nb, S = B * 208;
    lm = nb - 3;
    m = B / 8;
    n = 2 * m;
    P3[0] = 1;
    for (int i = 1; i < 9; i++) P3[i] = 3 * P3[i - 1];
    bw_init(WIDE);
    GR = WIDE ? 64 : 41;
    NC = m / GR;
    bw_make(NC, -1);
    rec = bw_rec(rq);
    bw_front(0, 1);
    col_ptr(cp, cq);
    nj = cq[0];
    jS = cq[1];
    R = cq[4];
    if ((nj + 7) / 8 != GR) abort();
    memcpy(TF, cp[5], 2048);
    for (int i = 0; i < 25; i++) LM[i] = i < cq[2] ? i : i < 24 ? i + 1 : cq[2];
    while (1 << LC < NC) LC++;
    for (int o = 0; o < 128; o++) SO[SJ(o) / 8][o % 64 / 8][SJ(o) % 8] = o + 1;
    u64 tt = now_ns();
    table();
    tt = now_ns() - tt;
    A = al(B * 200 * R);
    D = al(S);
    OUT = al(S);
    LA = al(S);
    LO = al(S);
    PA = al(S);
    Bw = al(S);
    E = al(2 * S);
    NH = al(64 * n);
    ej = al(16 * m);
    a1 = al(16 * n);
    b1 = al(16 * m);
    row = al(16 * m);
    cols = al(NQ * C * 64);
    KS = al(NBk * 51200);
    eh = al(NBk * 128 + 4096);
    TT = al(P3[V] * 192);
    {
        u128 M[128], I[128];
        for (int k = 0; k < 128; k++) {
            for (int i = 0; i < 128; i++) I[i] = (u128)1 << i, M[i] = mu(I[i], I[i]) ^ I[i];
            M[0] = (u128)1 << k;
            if (solve(M, I)) break;
        }
        be[0] = 1;
        for (int i = 1; i < 16; i++) {
            be[i] = app(I, be[i - 1]);
            if ((mu(be[i], be[i]) ^ be[i]) != be[i - 1]) abort();
        }
        for (int i = 0; i < 128; i++) M[i] = TF[i], TBk[i] = (u128)1 << i;
        if (!solve(M, TBk)) abort();
        for (int h = 0; h < 2; h++)
            for (int a = 0; a < 256; a++)
                for (int j = 0; j < 4; j++) {
                    u8 col[8];
                    for (int b = 0; b < 8; b++)
                        col[b] = app(TBk, mu(om(a << 8 * h), TF[64 * (j & 1) + b])) >> 64 * (j / 2);
                    TW[h][a][j] = mat(col);
                }
        u8 p[64];
        for (int i = 0; i < 64; i++) p[i] = i % 8 * 8 + i / 8;
        PM = _mm512_loadu_si512(p);
    }
    tab(TT2, TF, 16);
    printf("wallets %d calls %d stub %d B upload %d B ", NC, nj, rq[0] - 320, rq[0] - 320 - cq[3] + rq[1]);
    double b[12], tot[64], vt[64], vs[3] = {1e18, 1e18, 1e18};
    int r0 = 0;
    for (int i = 0; i < 12; i++) b[i] = 1e18;
    for (int k = 0; k < reps; k++) {
        memset(tm, 0, sizeof tm);
        front(1);
        prove(-1, 0, 0);
        tot[k] = 0;
        for (int i = 0; i < 12; i++) {
            double x = tm[i] / 1e3 / NC;
            tot[k] += x;
            if (x < b[i]) b[i] = x;
        }
        memset(LA, 0, S);
        memset(LO, 0, S);
        memset(gg, 0, sizeof gg);
        memset(bb, 0, sizeof bb);
        u64 a = now_ns();
        r0 |= verify();
        vt[k] = (now_ns() - a) / 1e3 / NC;
        if (vf < vs[0]) vs[0] = vf;
        if (vw < vs[1]) vs[1] = vw;
        if (vd < vs[2]) vs[2] = vd;
    }
    struct rusage ru;
    qsort(tot, reps, 8, cmp);
    qsort(vt, reps, 8, cmp);
    long by = R * (25604 + 32L * nb) + 25600 + 32 * (14 + lm) + 64 + 16 * m + NQ * (1664 + 32 * (lm - 3)) + 512 + 2064 +
              32 * LC + 28;
    printf("nb=%d R=%d verify=%d proof %ld B\n", nb, R, r0, by);
    fprintf(
        stderr,
        "wallets %d nb=%d R=%d | prover, us per wallet: check %.0f weights %.0f commit %.0f trace %.0f outsum %.0f top %.0f fixed %.0f head %.0f folds %.0f mid %.0f tail %.0f open %.0f | total min %.0f med %.0f | validator: challenges %.0f weights %.0f dense %.0f total min %.0f med %.0f | table, once: %.0f us | peak memory %ld MB\n",
        NC, nb, R, b[10], b[11], b[6], b[0], b[7], b[8], b[1], b[2], b[3], b[5], b[4], b[9], tot[0], tot[reps / 2],
        vs[0] / 1e3 / NC, vs[1] / 1e3 / NC, vs[2] / 1e3 / NC, vt[0], vt[reps / 2], tt / 1e3,
        (getrusage(RUSAGE_SELF, &ru), ru.ru_maxrss / 1000));
    int x = 0, y = 0, z = 0;
    for (int k = 0; k < nt; k++) {
        prove(k % R, rand() % (NBk * H), 1ULL << 20 | rand() % 200 << 6 | rand() % 64);
        x += !verify();
    }
    if (!nt) return 0;
    prove(-1, 0, 0);
    for (int k = 0; k < nt; k++) {
        char *p = rec + 2048 * (rand() % NC) + rand() % rq[0];
        int f = 1 << rand() % 8;
        *p ^= f;
        z += !verify();
        *p ^= f;
    }
    printf("record flips accepted %d/%d\n", z, nt);
    z = 0;
    for (int k = 0; k < nt; k++) {
        char *p = bw_cache() + rand() % 368640;
        *p ^= 1;
        table();
        z += !verify();
        *p ^= 1;
    }
    table();
    printf("other tables accepted %d/%d\n", z, nt);
    z = 0;
    {
        for (int k = 0; k < nt; k++) {
            int i = rand() % NC;
            bw_make(NC, i);
            front(0);
            prove(-1, 0, 0);
            z += !verify();
            bw_make(NC, -1);
        }
        printf("batches with one false statement accepted %d/%d\n", z, nt);
        int f[2] = {0};
        for (int k = 0; k < 10; k++) {
            bw_make(NC, k);
            front(0);
            prove(-1, 0, 0);
            z = forge();
            f[0] += z & 1;
            f[1] += z / 2;
            bw_make(NC, -1);
        }
        printf("error cancelled under known weights: accepted %d/10 if the weights are kept, %d/10 with step 0\n", f[0],
               f[1]);
    }
    front(1);
    prove(-1, 0, 0);
    int w = 0;
    for (int k = 0; k < nt; k++) {
        long J = rand() % nj;
        int ci = rand() % NC, sl = rand() % 25;
        long jj = GR * ci + J / 8;
        {
            int no = 0;
            for (int q = 0; q < 13; q++) no += !!GW(LO, jj, q, J % 8);
            if (!no) {
                k--;
                continue;
            }
        }
        u8 *p = (u8 *)(D + jj * C + sl) + J % 8 * 8 + rand() % 8;
        *p ^= 2;
        prove(-1, 0, 0);
        if (!verify()) {
            w++;
            int no = 0, ni = 0;
            for (int q = 0; q < 13; q++) no += !!GW(LO, jj, q, J % 8), ni += !!GW(LA, jj, q, J % 8);
            printf("accepted: wallet %d call %ld slot %d Lin!=0:%d, nonzero Lin words %d, Lout words %d\n", ci, J, sl,
                   !!GW(LA, jj, sl / 2, J % 8), ni, no);
        }
        *p ^= 2;
    }
    {
        long fr = 0, dc = 0;
        for (int i = 0; i < NC; i++)
            for (int J = 0; J < nj; J++) {
                int no = 0;
                for (int q = 0; q < 13; q++) no += !!GW(LO, GR * i + J / 8, q, J % 8);
                if (!no) {
                    dc++;
                    for (int q = 0; q < 13; q++) fr += !GW(LA, GR * i + J / 8, q, J % 8);
                }
            }
        printf("calls with L_out=0: %ld, free words in them %ld (over %d wallets)\n", dc, fr, NC);
    }
    printf("input-bit flips outside these calls (honest prover run on a changed body) accepted %d/%d\n", w, nt);
    prove(-1, 0, 0);
    for (int k = 0; k < 7 * nt; k++) {
        Lay *L = pf + rand() % R;
        int j = k % 7;
        u8 *p = j == 0   ? (k & 8    ? (u8 *)L->c + rand() % (32 * nb)
                            : k & 16 ? (u8 *)&L->n
                                     : (u8 *)(px.n + rand() % 7))
                : j == 1 ? (u8 *)L[1].s + rand() % 25600
                : j == 2 ? (u8 *)&px + rand() % 64
                : j == 3 ? (u8 *)px.co + rand() % (32 * (7 + lm))
                : j == 4 ? (k & 8    ? (u8 *)px.ci + rand() % 224
                            : k & 16 ? (u8 *)px.sp + rand() % 2048
                                     : (u8 *)&px.vs + rand() % (16 + 32 * LC))
                : j == 5 ? (u8 *)row + rand() % (16 * m)
                : k & 8  ? (u8 *)cols + rand() % (NQ * C * 64)
                : k & 16 ? (u8 *)pth[rand() % NQ] + rand() % (32 * (lm - 3))
                         : (u8 *)tp16 + rand() % 512;
        *p ^= 4;
        y += !verify();
        *p ^= 4;
    }
    printf("false outputs accepted %d/%d, proof flips %d/%d, honest verify=%d\n", x, nt, y, 7 * nt, verify());
    for (int k = 0; k < 5; k++) {
        int f[2] = {0};
        for (int i = 0; i < 10; i++) {
            lazy = k < 3 ? 1 << k : 0;
            other = k < 3 ? 0 : k - 2;
            if (k != 2) bw_make(NC, i);
            notab = other;
            front(1);
            prove(-1, 0, 0);
            f[1] += !verify();
            lazy = notab = 0;
            f[0] += !verify();
            other = 0;
            bw_make(NC, -1);
        }
        printf("%s: accepted %d/10, with the check off %d/10\n",
               k == 0   ? "no grinding in a wallet's inner round"
               : k == 1 ? "no grinding in a wallet's last round"
               : k == 2 ? "no grinding in the block proof"
               : k == 3 ? "another digest in a record"
                        : "another digest in a statement",
               f[0], f[1]);
    }
}
