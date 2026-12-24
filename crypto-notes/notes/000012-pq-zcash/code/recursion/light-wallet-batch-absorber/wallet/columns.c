// Hashed columns: commitment, test rows and query.
#include "../../../shared/gate-statement/clock.h"
#include "columns_hash.h"
#define MB 40
INL void f16y(Z *x, int base) {
    _Pragma("unroll") for (int i = 0; i < 8; i++) x[i + 8] = x[i];
    _Pragma("unroll") for (int l = 2; l >= 0; l--) {
        _Pragma("unroll") for (int i = 0; i < 16; i++) if (!(i >> l & 1)) {
            int m = (base >> l) + ((i >> l + 1) << 1);
            BF(x[i], x[i + (1 << l)], m, 0)
        }
    }
}
static int NS, MP, M, k, t, t0, D, kg, tg, Dg, R0, hs, hb, nb, NZ, RP, zz, gb, TO, nl, ar[12], rkbad, cheat, vc[6];
static uint32_t cdf[130];
static Z AL C[MX * 9], A[256 * 9], Wk[MB][64], Bk[MB][64], B0[MB][64], dg[12][MX], rnd[80], sdz[32], slt[MX / 4],
    ut[8 * 64], mk[11];
static __mmask64 mh;
typedef struct {
    uint32_t salt[8], root[DB / 4], hu[DB / 4], hy[DB / 4], hs[DB / 4];
    Z ut[8 * 64], y[64], col[200 * 8];
    u128 c[8][2], sd[64];
    u8 nd[700][DB];
    u128 claim;
    uint32_t nonce, pd;
} Proof;
static Proof AL pf;
static u64 tm[12];
#define LAP(i)             \
    {                      \
        u64 t_ = now_ns(); \
        tm[i] = t_ - t1;   \
        t1 = t_;           \
    }
static uint32_t ctr;
static void prg(Z *o, int n) {
    Z c = X(_mm512_setr_epi32(0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0), mk[0]);
    for (int i = 0; i < n; i += 4) {
        Z y[4];
        _Pragma("unroll") for (int j = 0; j < 4; j++) y[j] = X(c, _mm512_set4_epi32(0, 0, 0, ctr++));
        _Pragma("unroll") for (int r = 1; r < 10; r++) {
            _Pragma("unroll") for (int j = 0; j < 4; j++) y[j] = _mm512_aesenc_epi128(y[j], mk[r]);
        }
        for (int j = 0; j < 4 && i + j < n; j++) o[i + j] = _mm512_aesenclast_epi128(y[j], mk[10]);
    }
}
static __mmask8 cm_[8], sm;
static void expand(const Z *sd, int g, Z *o, const uint32_t *iv) {
    Z AL rk[11];
    sched(sd, rk);
    Z s = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)iv));
    for (int a = 0; a < 4; a++) {
        Z y[8],
            r0 = X3(s, B128((u128 *)rk + a),
                    _mm512_setr_epi32(0, 4 * g + a, 0, 0, 1, 4 * g + a, 0, 0, 2, 4 * g + a, 0, 0, 3, 4 * g + a, 0, 0));
#define EXP(n)                                                                                                       \
    {                                                                                                                \
        _Pragma("unroll") for (int z = 0; z < n; z++) y[z] = X(r0, _mm512_set4_epi32(0, 0, 0, 4 * z));               \
        _Pragma("unroll") for (int r = 1; r < 10; r++) {                                                             \
            Z q = B128((u128 *)(rk + r) + a);                                                                        \
            _Pragma("unroll") for (int z = 0; z < n; z++) y[z] = _mm512_aesenc_epi128(y[z], q);                      \
        }                                                                                                            \
        Z q = B128((u128 *)(rk + 10) + a);                                                                           \
        _Pragma("unroll") for (int z = 0; z < n; z++) if (z < NZ) o[a * NS + z] = _mm512_aesenclast_epi128(y[z], q); \
    }
        if (NZ <= 5) EXP(5) else if (NZ == 6) EXP(6) else EXP(8) Z *l = o + a * NS + NZ - 1;
        *l = _mm512_maskz_mov_epi64(cm_[0], *l);
        l = o + a * NS + (nb - 1) / 4;
        *l = _mm512_maskz_mov_epi8(mh, *l);
    }
}
static void leaves(int q, const uint32_t *iv, int fft) {
    Z *c = C + 16 * q * NS;
#if KR
    Z w[2][64];
#else
    Z *cv = dg[0] + 8 * q, m[16];
    for (int i = 0; i < 8; i++) cv[i] = _mm512_set1_epi32(iv[i]);
#endif
    for (int z = 0; z < NZ; z++) {
        Z x[16];
        for (int i = 0; i < 16; i++) x[i] = c[i * NS + z];
        if (fft) {
            if (q < 16)
                f16x(x, 16 * q, 0);
            else if (q < 32)
                f16x(x, 16 * q, 1);
            else if (q < 64)
                f16x(x, 16 * q, 2);
            else
                f16x(x, 16 * q, 3);
            if (z == NZ - 1)
                for (int i = 0; i < 16; i++) x[i] = _mm512_mask_mov_epi64(x[i], sm, B128((u128 *)slt + 16 * q + i));
            for (int i = 0; i < 16; i++) c[i * NS + z] = x[i];
        }
#if KR
        trq(x, w[0] + 8 * z);
        trq(x + 8, w[1] + 8 * z);
    }
    spg(w[0], 2 * nb + SALTW, iv, 2 * q, 1, dg[0] + 2 * DW * q);
    spg(w[1], 2 * nb + SALTW, iv, 2 * q + 1, 1, dg[0] + 2 * DW * q + DW);
#else
        trd(x, m);
        b3(cv, m, q, 256 | z, cv);
    }
#endif
}
static void level(int l, int n, const uint32_t *iv) {
    for (int q = 0; q < n / ar[l]; q++) nodeh(dg[l] + q * ar[l] * DW, ar[l], iv, q, 2 + l, dg[l + 1] + q * DW);
}
static void test(Z *o, Z (*W)[64], int ng, int so) {
    int rw = nb - hs;
    Z AL r[8 * MB][2];
    for (int i = 0; i < hs * rw; i++) r[i][0] = B128((u128 *)rnd + i), r[i][1] = sw(r[i][0]);
    for (int g = 0; g < ng; g++) {
        Z a[MB], s[MB];
        for (int b = 0; b < rw; b++) a[b] = W[b][g], s[b] = sw(a[b]);
        a[rw] = s[rw] = _mm512_setzero_si512();
        for (int i = 0; i < hs; i++) {
            Z l = _mm512_setzero_si512(), m = l, h = l;
            Z(*p)[2] = r + i * rw;
            for (int b = 0; b < rw; b += 2) {
                l = X3(l, CL(a[b], p[b][0], 0), CL(a[b + 1], p[b + 1][0], 0));
                h = X3(h, CL(a[b], p[b][0], 17), CL(a[b + 1], p[b + 1][0], 17));
                m = X3(m, CL(s[b], p[b][1], 0), CL(s[b + 1], p[b + 1][1], 0));
            }
            o[i * so + g] = X(red(l, X3(m, l, h), h), W[rw + i][g]);
        }
    }
    if (hb < 16)
        for (int g = 0; g < ng; g += 16) {
            Z a[16], b[16];
            memcpy(a, o + (hs - 1) * so + g, 1024);
            tr16(a);
            conv(a, 1, BM, b);
            for (int i = 0; i < 16 && g + i < ng; i++)
                o[(hs - 1) * so + g + i] = _mm512_maskz_mov_epi8(((1ULL << hb / 2) - 1) * 0x0101010101010101ULL, b[i]);
        }
}
static u64 t1;
// the first query holds the root, the parameters, the salt, the statement and the table's digest
static const char *xq, *xd;
void col_x(const void *x, const void *d) {
    xq = x;
    xd = d;
}
static void absd(uint32_t *st, const uint32_t *d, int dom) {
    h1(st, d, 32, dom);
    if (DB > 32) h1(st, d + 8, 32, 64 + dom);
}
static void first(uint32_t *st) {
    uint32_t p[8] = {M, k, t, t0, nb << 16 | hs << 8 | hb, zz << 8 | gb, TO << 16 | RT << 8 | DW, KR};
    for (int l = 0; l < nl; l++) p[7] = p[7] * 8 + ar[l];
    memcpy(st, IV, 32);
    absd(st, pf.root, 1);
    h1(st, p, 32, 2);
    h1(st, pf.salt, 32, 3);
    for (int i = 0; i < 4; i++) sx_sha(st, xq + 64 * i);
    sx_sha(st, xd);
}
void col_pre(const void *sd, void *cell, int from) {
    t1 = now_ns();
    Z s = bk(((u128 *)sd)[0]);
    memcpy(pf.salt, (char *)sd + 32, 32);
    sched(&s, mk);
    ctr = 0;
    prg((Z *)cell + from / 4, (R0 - 1) * kg - from / 4);
    prg(sdz, t0 / 4);
    prg(slt + t0 / 4, (M - t0) / 4);
    for (int b = 0; b < nb; b++) {
        int f = b && b < R0;
        if (!f) prg(Wk[b], kg);
        prg(Wk[b] + kg + t0 / 4, tg - t0 / 4);
    }
}
void col_commit(const void *cell, uint32_t *st) {
    const uint32_t *iv = pf.salt;
    for (int b = 1; b < R0; b++) memcpy(Wk[b], (Z *)cell + (b - 1) * kg, 64 * kg);
    for (int b = nb; b < 4 * NZ; b++) memset(Wk[b], 0, 64 * Dg);
    for (int g = 0; g < t0 / 4; g++) expand(sdz + g, g, C + 4 * g * NS, iv);
    memcpy(A, C, 64 * NS * t0);
    LAP(0)
    for (int l = 0; 1 << l < t0; l++)
        for (int m = 0; m < t0; m += 2 << l) {
            Z w = B64(TW[m >> l][0]);
            Z *a = A + m * NS, *b = a + (NS << l);
            for (int i = 0; i < NS << l; i++) {
                Z y = X(a[i], b[i]);
                b[i] = y;
                a[i] = X(a[i], AF(y, w));
            }
        }
    for (int j = 0; j < t0; j += 16)
        for (int z = 0; z < NZ; z++) {
            Z a[16], o[16];
            for (int i = 0; i < 16; i++) a[i] = A[(j + i) * NS + z];
            tr16(a);
            conv(a, 1, FM, o);
            for (int g = 0; g < 4 && j + 4 * g < t0; g++) {
                tr4(o + 4 * g);
                for (int i = 0; i < 4; i++) Wk[4 * z + i][kg + j / 4 + g] = o[4 * g + i];
            }
        }
    for (int j = t0; j < D; j += 16)
        for (int z = 0; z < NZ; z++) {
            Z a[16], o[16];
            for (int g = 0; g < 4; g++) {
                int c = j / 4 + g;
                c = c < tg ? kg + c : c < Dg ? c - tg : 0;
                for (int i = 0; i < 4; i++) a[4 * g + i] = Wk[4 * z + i][c];
                tr4(a + 4 * g);
            }
            tr16(a);
            conv(a, 1, BM, o);
            for (int i = 0; i < 16 && j + i < D; i++)
                A[(j + i) * NS + z] = z == (nb - 1) / 4 ? _mm512_maskz_mov_epi8(mh, o[i]) : o[i];
        }
    LAP(1)
    for (int j = 0; j < 16; j++)
        for (int z = 0; z < NZ; z++)
            for (int s = 0; 256 * s < M; s++) {
                Z x[16];
                if (D > 128) {
                    for (int i = 0; i < 16; i++) x[i] = A[(16 * i + j) * NS + z];
                    f16x(x, 16 * s, 0);
                } else {
                    for (int i = 0; i < 8; i++) x[i] = A[(16 * i + j) * NS + z], x[i + 8] = _mm512_setzero_si512();
                    f16y(x, 16 * s);
                }
                for (int i = 0; i < 16; i++)
                    if (s || 16 * i >= t0) C[(256 * s + 16 * i + j) * NS + z] = x[i];
            }
    LAP(2) for (int q = 0; q < M / 16; q++) leaves(q, iv, 16 * q >= t0);
    if (cheat == 2) {
        for (int i = 0; i < pf.pd; i++) ((u8 *)(C + (M - 1 - i) * NS))[17] ^= 1;
        pf.pd = 0;
        for (int q = 0; q < M / 16; q++) leaves(q, iv, 0);
    }
    LAP(3) for (int l = 0, n = M / LN; l < nl; n /= ar[l++]) level(l, n, iv);
    top(pf.root, dg[nl], iv, 20);
    first(st);
    LAP(4)
    xof(st, rnd, (hs * (nb - hs) + 3) / 4, 3);
    test(ut, Wk, Dg, Dg);
    LAP(5) bigh(pf.hu, ut, hs * Dg, iv, 30);
    absd(st, pf.hu, 5);
    for (int s = 0; s < hs; s++) memcpy(pf.ut + s * kg, ut + s * Dg, 64 * kg);
    LAP(6)
}
static uint16_t qm[12][MX / 8], qi[256];
static int nsib, nrec;
int lazy; // tests: 1 the inner round, 2 the last round; a prover takes a nonce that fails the grinding, and a verifier
          // does not test it
static int query(const uint32_t *st, uint32_t *nonce, int P) {
    Z key[8], m[16], o[8];
    for (int i = 0; i < 8; i++) key[i] = _mm512_set1_epi32(st[i]);
    for (int i = 0; i < 16; i++) m[i] = _mm512_setzero_si512();
    for (uint32_t c = P ? 0 : *nonce / 16;; c++) {
        b3(key, m, c, 13, o);
        int g = _mm512_testn_epi32_mask(o[1], _mm512_set1_epi32((1 << gb) - 1));
        if (lazy & 2) g = P ? ~g : -1;
        g &= _mm512_cmplt_epu32_mask(o[0], _mm512_set1_epi32(cdf[zz]));
        if (!P) g &= 1 << *nonce % 16;
        for (; g; g &= g - 1) {
            int l = __builtin_ctz(g), a = zz;
            uint32_t s[8];
            for (int i = 0; i < 8; i++) s[i] = ((uint32_t *)(o + i))[l];
            while (s[0] < cdf[a + 1]) a++;
            xof(s, rnd, 8, 11);
            uint16_t *r = (uint16_t *)rnd;
            u8 b[MX];
            memset(b, 0, M);
            int p = 0, n = 0;
            for (; n < a && p < 256; p++) {
                int i = r[p] & (t0 - 1);
                qi[n] = i;
                n += !b[i];
                b[i] = 1;
            }
            memset(b, 1, t0);
            memset(b + M, 1, MP - M);
            for (; n < t && p < 256; p++) {
                int i = r[p] & (MP - 1);
                qi[n] = i;
                n += !b[i];
                b[i] = 1;
            }
            if (n < t) continue;
            memset(qm[0], 0, M / LN * 2);
            for (int i = 0; i < t; i++) qm[0][qi[i] / LN] |= 1 << qi[i] % LN;
            nsib = nrec = 0;
            for (int v = 0, w = M / LN; v < nl; w /= ar[v++])
                for (int q = 0; q < w / ar[v]; q++) {
                    int u = 0, e = 0;
                    for (int j = 0; j < ar[v]; j++)
                        u |= qm[v][q * ar[v] + j], e += __builtin_popcount(qm[v][q * ar[v] + j]);
                    qm[v + 1][q] = u;
                    nsib += ar[v] * __builtin_popcount(u) - e;
                    nrec += NC_(ar[v]) * __builtin_popcount(u);
                }
            nsib += LN - __builtin_popcount(qm[nl][0]);
            if (nsib <= TO) {
                *nonce = 16 * c + l;
                return 0;
            }
        }
        if (!P) return 1;
    }
}
#if KR
#define CPY(v, q, l, P)                                                   \
    {                                                                     \
        u64 *d = (u64 *)(dg[v] + DW * (q)) + (l), *e = (u64 *)pf.nd[n++]; \
        for (int w = 0; w < DW; w++)                                      \
            if (P)                                                        \
                e[w] = d[8 * w];                                          \
            else                                                          \
                d[8 * w] = e[w];                                          \
    }
#else
#define CPY(v, q, l, P)                                                                                           \
    {                                                                                                             \
        uint32_t *d = (uint32_t *)(dg[v] + 8 * (q)) + (l);                                                        \
        if (P)                                                                                                    \
            _mm256_storeu_si256(pf.nd[n++],                                                                       \
                                _mm256_i32gather_epi32(d, _mm256_setr_epi32(0, 16, 32, 48, 64, 80, 96, 112), 4)); \
        else {                                                                                                    \
            for (int w = 0; w < 8; w++) d[16 * w] = ((uint32_t *)pf.nd[n])[w];                                    \
            n++;                                                                                                  \
        }                                                                                                         \
    }
#endif
int fast; // 1: derive the challenges and coefficients from the record alone
static int sibs(int P) {
    int n = 0;
    for (int v = 0, w = M / LN; v <= nl; v++) {
        for (int q = 0; q < w; q++)
            for (int u = (v < nl ? qm[v + 1][q / ar[v]] : (1 << LN) - 1) & ~qm[v][q]; u; u &= u - 1)
                CPY(v, q, __builtin_ctz(u), P) if (v < nl) {
                    if (!P && !fast) level(v, w, pf.salt);
                    w /= ar[v];
                }
    }
    return n;
}
#include "columns_open.h"
