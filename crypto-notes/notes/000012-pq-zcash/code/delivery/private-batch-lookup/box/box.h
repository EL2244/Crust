// the box: residue test at a wide modulus, exact code BR and sparse code BR16 (p = 257), k blocks (panels) a mask.
// Server side needs AVX-512 VNNI. server: tab, tput, build, masks, kparse, answer (or scanall + finish by ranges,
// drop).  client: tab(srv 0), keys, ask, decode
#include "arith.h"
#if VL == 8
#include "../../../shared/private-read/kernels.h"
#endif
#define TD \
    5 // key 1: TD digits of ZB bits, DR dropped; ring keys: 2 digits of 17 bits, 19 dropped; key 1 is sent as 32 bits +
      // XB refining bits
#define ZB 8
#define LQ 53
#define XB 6
#define DR (LQ - TD * ZB)
#define D2 (LQ - 34)
#define KM 32 // most blocks a mask
static int LP =
    -1; // >= 0: BR16's code spans at least 2,048 << LP rows (a quiet window keeps its image's shape); set before tab()
static int MB = 31, BIG, WIDE; // mask bits; BIG: half a bit more a row
#define RB 38
#define BB 9
#define DL ((Q - 1) / 257)
#define OF1 (((1LL << TD * ZB) - 1) / ((1 << ZB) - 1) << ZB - 1 << DR | 1 << DR - 1)
#define OF2 (1LL << LQ - 1 | 1LL << LQ - 18 | 1 << D2 - 1)
typedef i64 vl __attribute__((vector_size(8 * VL)));
IL vl rep(vd x, i64 of) {
    vl y = x + of;
    return y - ((y >= Q) & Q);
} // (x + of) mod q in [0, q)
typedef struct {
    double k1[TD][N][2], k2[2][N][2], ks[2][N][2];
    u32 seed[8];
} Par;
typedef struct {
    u32 *U;
    i32 *V;
    int bad;
    double a0[N], a1[N], dA[2][N], dB[2][N], dS[2][N];
    u64 c[N];
} Blk;
// R rows of L bytes from row index r0, G slots, K blocks, segment seg of A.  BR: words of l bytes.  BR16: l = 16, G =
// 8c, r0 = 0.  Inner row z = r + off.
typedef struct {
    size_t R, Rp, off, base, R2;
    int L, l, c, G, K, k, seg, u2;
    u8 *T, *h, *u;
    u32 *pi;
    double *a, (*A)[2];
    Blk *B;
} Tab;
static Par *par(const u32 *seed) {
    init();
    gini();
    Par *p = al(sizeof(Par));
    memcpy(p->seed, seed, 32);
    double t[N];
    for (int k = 0; k < TD + 4; k++) {
        uni(t, seed, 2, k);
        double(*o)[2] = k < TD ? p->k1[k] : k < TD + 2 ? p->k2[k - TD] : p->ks[k - TD - 2];
        for (int i = 0; i < N; i++) o[i][0] = t[i], o[i][1] = t[i] / Q;
    }
    return p;
}
static Tab *tab(const Par *p, const u32 *salt, size_t r0, size_t R, int L, int l, int G, int k, int seg, int srv) {
    Tab *t = calloc(1, sizeof *t);
    t->R = R;
    t->off = r0 % N;
    t->base = r0 - t->off;
    t->Rp = (t->off + R + N - 1) / N * N;
    t->L = L;
    t->l = l;
    t->G = G;
    t->k = k;
    t->seg = seg;
    t->K = (size_t)G * L / N;
    size_t rs = R;
    if (l == 16) {
        int c = t->c = G / 8;
        size_t m = LP < 0 ? 256 : 2048 << LP;
        while (m < R) m *= 2;
        t->R2 = m;
        rs = m / c;
        t->pi = al(32 * m);
        t->h = al(8 * m);
        t->u = al(8 * m);
        u64 *x = al(8 * m);
        if (L % 64 || N % G || G < 32 || r0 || m > 1 << 22) goto bad; // 8 regular segments from salt (8 words)
        for (int j = 0; j < 8; j++) {
            u32 *v = t->pi + j * m;
            xof(x, 8 * m, salt, 3, G, m + j);
            for (size_t i = 0; i < m; i++) {
                size_t y = (unsigned __int128)x[i] * (i + 1) >> 64;
                v[i] = v[y];
                v[y] = i;
            }
            for (size_t i = 0; i < m; i++) t->h[j * m + v[i]] = i / rs;
        }
        xof(t->u, 8 * m, salt, 4, G, m);
        free(x);
    } else if (l < N || l & l - 1 || L % l || R > 16ULL * l || t->Rp > 1 << 22) {
    bad:
        puts("bad shape");
        exit(1);
    }
    t->u2 = ceil(37 + BIG + log2(rs));
    t->a = al(8 * t->Rp + 8 * N * VL);
    for (size_t j = 0; j < t->Rp / N; j++) uni(t->a + j * N, p->seed, 16 + seg, (t->base / N + j) % 2048);
    if (srv) {
        t->T = al(R * L + 4096);
        t->B = al(sizeof(Blk) * t->K);
        memset(t->B, 0, sizeof(Blk) * t->K);
        t->A = al(16 * t->Rp);
        for (size_t j = 0; j < t->Rp / N; j++)
            for (int v = 0; v < N; v++) {
                double x = t->a[j * N + PS[2 * N - EX[v]]];
                t->A[j * N + v][0] = x;
                t->A[j * N + v][1] = x / Q;
            }
    }
    return t;
}
// exchanges the bits under mask with those s places higher
IL u64 dsw(u64 word, u64 mask, int s) {
    u64 d = (word >> s ^ word) & mask;
    return word ^ d ^ d << s;
}
IL u64 t8(u64 x) { // 8 x 8 bit transpose
    return dsw(dsw(dsw(x, 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28);
}
static void trin(u8 *restrict d, const u8 *restrict s, int L, int l) {
    int e = l / 8;
    for (int w = 0; w < L; w += l)
        for (int i = 0; i < e; i++) {
            u64 x = 0;
            for (int b = 0; b < 8; b++) x |= (u64)s[w + b * e + i] << 8 * b;
            x = t8(x);
            memcpy(d + w + 8 * i, &x, 8);
        }
} // byte pos holds bits pos + l b
static void trout(u8 *restrict d, const u8 *restrict s, int L, int l) {
    int e = l / 8;
    for (int w = 0; w < L; w += l)
        for (int i = 0; i < e; i++) {
            u64 x;
            memcpy(&x, s + w + 8 * i, 8);
            x = t8(x);
            for (int b = 0; b < 8; b++) d[w + b * e + i] = x >> 8 * b;
        }
}
static void tput(Tab *t, size_t r, const u8 *x) { trin(t->T + r * t->L, x, t->L, t->l); }
// Lemma 2: the greatest norm over the secrets (that of s), at the ranges that the tie proves.  ent = entries of the
// largest coded table, K = cap on panels, at most 16 passes
static double beta(double ent, int K, int k) {
    double nh = 2 * N / M_PI + 1, B0 = 4224, Bd = 1.012 * 0x1p16, Br = 1.012 * 0x1p18, Bc = 1.127 * pow(2, LQ - MB - 1);
    double x = B0 * pow(N, 1.5) * sqrt(K) + 2 * nh * Br * sqrt(K) +
               nh * sqrt(K * Br * Br + (ceil(K / (double)k) + 16) * Bc * Bc);
    return sqrt(0x1p14 * (ent + TD * pow(N, 3) * K) + 8. * K * nh * nh * Bd * Bd + x * x);
}
static double sfl(double b) {
    return ceil(b / sqrt(2 * M_PI) / sqrt(1 / (W0 * W0 + 64) - 1 / (16 * W0 * W0)) * 0x1p-29) * 0x1p29;
} // sd of the flood
static double margin(const Tab *t, double sf, double nu) {
    double a = 128 * sqrt(t->c ? t->R2 / t->c : t->R) * Q / floor(pow(2, t->u2 / 2.)), b = nu * Q * 0x1p-32,
           c = 65536 * sqrt(4. * t->k * N) * Q / pow(2, RB);
    return (.993 * DL / 2 - Q / 1024.) / sqrt((a * a + b * b + c * c) / 12 + sf * sf);
}
// code BR: len bytes times 2^e
IL void rotb(u8 *restrict d, const u8 *restrict s, int len, int e) {
    int f = e & 7;
    u8 x = e & 8 ? 255 : 0;
#if VL == 8
    __m128i a = _mm_cvtsi32_si128(f), b = _mm_cvtsi32_si128(8 - f);
    __m512i m = _mm512_set1_epi8(255 << f), X = _mm512_set1_epi8(x ^ (255 >> (8 - f)));
    for (int i = 0; i < len; i += 64) {
        __mmask64 k = len - i >= 64 ? ~0ULL : (1ULL << (len - i)) - 1;
        __m512i v = _mm512_maskz_loadu_epi8(k, s + i);
        _mm512_mask_storeu_epi8(d + i, k,
                                _mm512_ternarylogic_epi32(m,_mm512_sll_epi16(v,a),_mm512_srl_epi16(v,b),0xCA)^ X);
    }
#else
    for (int i = 0; i < len; i++) d[i] = (s[i] << f | (u8)~s[i] >> (8 - f)) ^ x;
#endif
}
IL void code(u8 *d, const u8 *X, u32 E, int l, int i, int len) {
    int s = E & l - 1, e = E / l & 15, w = s - i;
    w = w < 0 ? 0 : w > len ? len : w;
    if (w) rotb(d, X + i + l - s, w, e + 1);
    if (len > w) rotb(d + w, X + i + w - s, len - w, e);
} // bytes i.. of Y^E times one word
IL int nblk(const Tab *t, int g) { return (size_t)g * t->L / N; }
IL int last(const Tab *t, int g, int b) {
    int e = b / t->k * t->k + t->k - 1, K = nblk(t, g);
    return e < K ? e : K - 1;
}
IL size_t col(const Tab *t, int b, int i) {
    if (!t->c) return (size_t)b * N + i;
    int w = N / t->G;
    return (size_t)(i / w) * t->L + b * w + i % w;
} // column i of block b as slot L + byte
#if VL == 8
static void tile(const Tab *t, u8 *D, size_t z0, int blk, int b) {
    size_t c = col(t, blk, 64 * b);
    int L = t->L, l = t->l, j = c / L, y = c % L; // 2,048 rows x 64 columns
    if (t->c) {
        int w = N / t->G, s0 = j % t->c, ns = 64 / w;
        j /= t->c;
        memset(D, 128, 64 * N);
        const u8 *h = t->h + j * t->R2, *u = t->u + j * t->R2;
        u8 x[64];
        for (size_t z = z0; z < z0 + N && z < t->R; z++) {
            u32 s = h[z] - s0;
            if (z + 64 < t->R && (u32)(h[z + 64] - s0) < ns) _mm_prefetch(t->T + (z + 64) * L + y, _MM_HINT_T0);
            if (s < ns) {
                const u8 *X = t->T + z * L + (y & ~15);
                for (int i = 0; i < w || !i; i += 16) code(x + i, X + i, u[z], 16, 0, 16);
                u8 *o = D + (z - z0) / 4 * 256 + s * w * 4 + (z & 3);
                for (int i = 0; i < w; i++) o[4 * i] = x[(y & 15) + i];
            }
        }
        return;
    }
    u8 x[4][64] __attribute__((aligned(64)));
    __m512i P = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    int i = y & l - 1;
    y -= i;
    for (int r = 0; r < N; r += 4) {
        __m512i v[4];
        for (int e = 0; e < 4; e++) {
            size_t z = z0 + r + e - t->off, f = z + 12;
            if (f < t->R) {
                const u8 *p = t->T + f * L + y + (i - j * (t->base + t->off + f) & l - 1);
                _mm_prefetch(p, _MM_HINT_T0);
                _mm_prefetch(p + 63, _MM_HINT_T0);
            }
            if (z < t->R)
                code(x[e], t->T + z * L + y, j * (t->base + t->off + z), l, i, 64);
            else
                memset(x[e], 128, 64);
        }
        for (int e = 0; e < 4; e++) v[e] = _mm512_permutexvar_epi32(P, *(__m512i *)x[e]);
        __m512i t0 = _mm512_unpacklo_epi8(v[0], v[1]), t1 = _mm512_unpackhi_epi8(v[0], v[1]),
                t2 = _mm512_unpacklo_epi8(v[2], v[3]), t3 = _mm512_unpackhi_epi8(v[2], v[3]), *o = (__m512i *)D + r;
        o[0] = _mm512_unpacklo_epi16(t0, t2);
        o[1] = _mm512_unpackhi_epi16(t0, t2);
        o[2] = _mm512_unpacklo_epi16(t1, t3);
        o[3] = _mm512_unpackhi_epi16(t1, t3);
    }
}
#define HS (N + 8)
#define XS (N + 32)
#define GS (N + 1)
static double NU;
static int UMX; // greatest row norm^2 of U; a 16-bit wrap
static void hint(const Tab *t, int blk, i64 *H) {
    static __thread vd *a, *s;
    static __thread u8 *D;
    if (!a) a = al(N * 64), s = al(8 * N * 64), D = al(N * 64);
    for (int b = 0; b < 32; b++) {
        memset(s, 0, 8 * N * 64);
        for (size_t j = 0; j * N < t->off + t->R; j++) {
            tile(t, D, j * N, blk, b);
            double(*A)[2] = t->A + j * N;
            for (int c = 0; c < 8; c++) {
                for (int i = 0; i < N / 4; i++) {
                    vi w = *(const vi *)(D + i * 256 + c * 32) ^ (i32)0x80808080;
                    a[4 * i] = I2D(w << 24 >> 24);
                    a[4 * i + 1] = I2D(w << 16 >> 24);
                    a[4 * i + 2] = I2D(w << 8 >> 24);
                    a[4 * i + 3] = I2D(w >> 24);
                }
                ntt(a);
                vd *o = s + c * N;
                if ((j & 31) == 31)
                    for (int v = 0; v < N; v++) o[v] = rd(o[v] + mw(a[v], A[v][0], A[v][1]));
                else
                    for (int v = 0; v < N; v++) o[v] += mw(a[v], A[v][0], A[v][1]);
            }
        }
        for (int v = 0; v < N; v++)
            for (int c = 0; c < 8; c++)
                *(vd *)(H + (size_t)v * HS + 64 * b + 8 * c) = rd(mw(rd(s[c * N + v]), NI[0], NI[1]));
    }
}
IL void rot(i16 *restrict o, const i16 *restrict t, int r) {
    int s = r >> 11 & 1;
    r &= N - 1;
    if (s) {
        for (int i = 0; i < N - r; i++) o[r + i] = -t[i];
        memcpy(o, t + N - r, 2 * r);
    } else {
        memcpy(o + r, t, 2 * (N - r));
        for (int i = 0; i < r; i++) o[i] = -t[N - r + i];
    }
}
static void dif(i16 *P, int n, i16 *restrict t) {
    if (n < 2) return;
    int h = n / 2, st = 2 * N / n;
    for (int j = 0; j < h; j++) {
        i16 *restrict a = P + (size_t)j * XS, *restrict b = a + (size_t)h * XS;
        for (int i = 0; i < N; i++) {
            i16 x = a[i], y = b[i];
            t[i] = x - y;
            a[i] = x + y;
        }
        rot(b, t, st * j);
    }
    dif(P, h, t);
    dif(P + (size_t)h * XS, h, t);
}
static i64 sq(const i16 *P) {
    i64 s = 0;
    for (int j = 0; j < N; j++)
        for (int i = 0; i < N; i++) s += (i32)P[(size_t)j * XS + i] * P[(size_t)j * XS + i];
    return s;
}
static void dif4(i32 *P, int n, i32 *t) {
    if (n < 2) return;
    int h = n / 2, st = 2 * N / n;
    for (int j = 0; j < h; j++) {
        i32 *a = P + (size_t)j * N, *b = a + (size_t)h * N;
        int r = st * j;
        for (int i = 0; i < N; i++) t[i] = a[i] - b[i], a[i] += b[i];
        for (int i = 0; i < N; i++) b[i + r & N - 1] = i + r & N ? -t[i] : t[i];
    }
    dif4(P, h, t);
    dif4(P + (size_t)h * N, h, t);
}
static void wide(const u8 *X, Blk *B) {
    i32 *P = al(4 * N * N), t[N];
    if (!B->V) B->V = al(4L * TD * N * N);
    for (int k = 0; k < TD; k++) {
        for (int i = 0; i < N * N; i++) P[i] = X[(size_t)k * N * N + i] - (1 << ZB - 1);
        dif4(P, N, t);
        for (int i = 0; i < N; i++) {
            i32 *o = B->V + ((size_t)k * N + i) * N, *s = P + (size_t)PS[2 * i + 1] * N;
            for (int c = 0; c < N; c++) {
                int y = c + i & N - 1;
                o[y] = c + i & N ? -s[c] : s[c];
            }
        }
    }
    free(P);
} // 32-bit entries, read with all 32 + XB bits
static void compile(const u8 *X, Blk *B) {
    if (WIDE) {
        wide(X, B);
        return;
    }
    u32 *U = B->U;
    static __thread i16 *P;
    if (!P) P = al(2 * N * XS);
    i16 t[3][N] __attribute__((aligned(64)));
    float nu[N] = {0}; // liveness tests only
    for (int k = 0; k < TD; k++) {
        for (int j = 0; j < N; j++)
            for (int i = 0; i < N; i++) P[(size_t)j * XS + i] = X[((size_t)k * N + j) * N + i] - (1 << ZB - 1);
        i64 s0 = sq(P);
        dif(P, N, t[2]);
        if (sq(P) != s0 * N) B->bad = 1;
        for (int i = 0; i < N; i += 2) {
            for (int e = 0; e < 2; e++) rot(t[e], P + (size_t)PS[2 * (i + e) + 1] * XS, i + e);
            for (int b = 0; b < 32; b++) {
                u32 *o = U + uof(k * N + i, 64 * b);
                for (int c = 0; c < 64; c++) {
                    i32 x = t[0][64 * b + c], y = t[1][64 * b + c];
                    o[c] = (u16)x | (u32)y << 16;
                    nu[64 * b + c] += (float)x * x + (float)y * y;
                }
            }
        }
    }
    for (int c = 1; c < N; c++) *nu = fmaxf(*nu, nu[c]);
    mxa(&NU, *nu);
    if (*nu > 1.444e11) B->bad = 1;
    if (B->bad) UMX = 1;
}
static void chain(const Par *p, const Tab *t, int b0, int nb) {
    static __thread vd *AG, *bf, *a, *d;
    static __thread u8 *X[VL];
    static __thread i64 *H;
    if (!AG) {
        AG = al(64L * N * GS);
        bf = al(64 * 8 * N);
        a = al(N * 64);
        d = al(TD * N * 64);
        H = al(8 * N * HS);
        for (int l = 0; l < VL; l++) X[l] = al(TD * N * N), memset(X[l], 1 << ZB - 1, TD * N * N);
    }
    for (int l = 0; l < nb; l++) {
        hint(t, b0 + l, H);
        for (int u = 0; u < N; u += 8) {
            for (int c = 0; c < N; c++) {
                vd x;
                for (int z = 0; z < 8; z++) {
                    int e = P5[u + z & 1023];
                    x[z] = H[(size_t)PS[u & 1024 ? e : 2 * N - e] * HS + c];
                }
                a[c] = x;
            }
            ntt(a);
            for (int w = 0; w < N; w++) {
                vd x = rd(a[w]);
                i64 *o = (i64 *)(AG + (size_t)w * GS + u) + l;
                for (int z = 0; z < 8; z++) o[8 * z] = x[z];
            }
        }
    }
    for (int s = 0; s < 2; s++) {
        for (int l = 1023; l >= 0; l--) {
            if ((l & 7) == 7)
                for (int w = 0; w < N; w++) {
                    int g = LG[w];
                    const vd *r = AG + (size_t)w * GS + ((g ^ s << 10) & 1024);
                    for (int z = 0; z < 8; z++) bf[z * N + w] = r[g + l - 7 + z & 1023];
                }
            const vd *ag = bf + (l & 7) * N;
            if (l == 1023) {
                memcpy(a, ag, 64 * N);
                continue;
            }
            intt(a);
            int g = s ? 2 * N - P5[l] : P5[l];
            for (int i = 0; i < N; i += 8) {
                vl y[8];
                for (int z = 0; z < 8; z++) y[z] = rep(a[i + z], OF1) >> DR;
                for (int k = 0; k < TD; k++) {
                    vl w = {0};
                    for (int z = 0; z < 8; z++) {
                        vl x = y[z] >> ZB * k & (1 << ZB) - 1;
                        w |= x << 8 * z;
                        d[k * N + i + z] = x - (1 << ZB - 1);
                    }
                    for (int z = 0; z < nb; z++) *(i64 *)(X[z] + ((size_t)k * N + g / 2) * N + i) = w[z];
                }
            }
            for (int k = 0; k < TD; k++) ntt(d + k * N);
            for (int w = 0; w < N; w++) {
                int z = PS[EX[w] * g & 2 * N - 1];
                vd x = ag[w];
                for (int k = 0; k < TD; k++) x += mw(d[k * N + w], p->k1[k][z][0], p->k1[k][z][1]);
                a[w] = rd(x);
            }
        }
        for (int l = 0; l < nb; l++) {
            double *o = s ? t->B[b0 + l].a1 : t->B[b0 + l].a0;
            for (int w = 0; w < N; w++) o[w] = rd(S1(a[w][l]))[0];
        }
    }
    for (int l = 0; l < nb; l++) {
        Blk *B = t->B + b0 + l;
        if (!B->U) B->U = al(2 * TD * N * N);
        B->bad = 0;
        compile(X[l], B);
    }
}
static void dig2(vd *a, vd *d, u64 *c) {
    intt(a);
    for (int i = 0; i < N; i++) {
        vl y = rep(a[i], OF2) >> D2;
        if (c) c[i] = y[0];
        d[i] = (y & 131071) - 65536;
        d[N + i] = (y >> 17) - 65536;
    }
    ntt(d);
    ntt(d + N);
    for (int i = 0; i < 2 * N; i++) d[i] = rd(d[i]);
}
static void share(const Par *p, Tab *t, int b0, int b1) {
    vd *a = al(64 * N), *c = al(64 * N), *d = al(128 * N);
    int k = t->k; // k | b0; any prefix of a group is a group
#define DK(K_, z) (mw(d[w], p->K_[0][z][0], p->K_[0][z][1]) + mw(d[N + w], p->K_[1][z][0], p->K_[1][z][1]))
#define ST(o) \
    for (int w = 0; w < 2 * N; w++) B->o[w / N][w % N] = d[w][0];
    for (int b = b0; b < b1; b++) {
        Blk *B = t->B + b;
        if (b % k) {
            ST(dS)for (int w = 0; w < N; w++) c[w] = rd(DK(ks,w)), a[w] = S1(B->a0[w]) - c[w];
            dig2(a, d, 0);
            ST(dA)for (int w = 0; w < N; w++) a[w] = rd(S1(B->a1[w]) + DK(k2,PS[2*N-EX[w]]));
        } else {
            memset(B->dA, 0, 16 * N);
            for (int w = 0; w < N; w++) c[w] = S1(B->a0[w]), a[w] = S1(B->a1[w]);
        }
        dig2(a, d, 0);
        ST(dB)for (int w = 0; w < N; w++) a[w] = rd(c[w] + DK(k2,w));
        dig2(a, d, B->c);
    }
    free(a);
    free(c);
    free(d);
}
static struct {
    const Par *p;
    Tab *t;
    int b0, b1, s;
} BJ;
static void bj(void *x, int i) {
    int b = BJ.b0 + BJ.s * i, m = BJ.b1 - b;
    chain(BJ.p, BJ.t, b, m < BJ.s ? m : BJ.s);
}
static void piece(const Par *p, Tab *t, int b0, int b1, int th) {
    BJ.p = p;
    BJ.t = t;
    BJ.b0 = b0;
    BJ.b1 = b1;
    BJ.s = (b1 - b0 + th - 1) / th;
    if (BJ.s > 8) BJ.s = 8;
    pfor(th, (b1 - b0 + BJ.s - 1) / BJ.s, bj, 0);
} // blocks [b0, b1)
static void build(const Par *p, Tab *t, int b0, int b1, int th) {
    piece(p, t, b0, b1, th);
    if (!WIDE) {
        WIDE = 1;
        for (int b = b0; b < b1; b++)
            if (t->B[b].bad) piece(p, t, b, b + 1, 1);
        WIDE = 0;
    }
    share(p, t, b0, b1);
} // a block that fails the server's own test is built again, wide; fix th at the first call
static void drop(Tab *t, int b0, int b1) {
    for (int b = b0; b < b1; b++) {
        free(t->B[b].U);
        if (t->B[b].V) free(t->B[b].V);
        t->B[b].U = 0;
        t->B[b].V = 0;
    }
}
#endif
static long b_key(int k) {
    return TD * N * (32 + XB) / 8 + (2 * k - 1) * 2 * N * RB / 8;
} /* key 1, ring keys, refining bits */
static long b_up(const Tab *t) { return ((t->R + 1) / 2 * t->u2 + 7) / 8; }
static long b_down(const Tab *t, int g) { return (long)g * t->L * BB / 8; }
static long b_mask(const Tab *t, int g) { return (nblk(t, g) + t->k - 1) / t->k * (N * MB / 8); }
static void masks(const Tab *t, int g, u8 *o) {
    u64 z[N];
    for (int b = 0; b < nblk(t, g); b += t->k) {
        for (int i = 0; i < N; i++) z[i] = t->B[last(t, g, b)].c[i] >> 34 - MB;
        o = put(o, z, N, MB);
    }
}
// client
// cap: blocks a key set.  A Sec that is rebuilt must get its (ns, nb, seg, g) back
typedef struct {
    int k, ns, nb, cap, seg[16], g[16];
    u32 sd[8];
    double S[KM][N][2];
} Sec;                                         // sd = G(z, hk, name, index of the key set): one a set
IL i64 mq(i64 x) { return x + (x >> 63 & Q); } // |x| < q -> [0, q): what is sent is a function of x mod q
IL u64 sw(i64 x, int bits) { return (u64)llrint(mq(x) * ((double)(1LL << bits) / Q)) & (1ULL << bits) - 1; }
static void keys(const Par *p, Sec *o, const u32 *sd, int k, u8 *up) {
    static __thread vd *a;
    if (!a) a = al(N * sizeof(vd));
    i16 e[VL][N];
    u64 y[N];
    o->k = k;
    o->ns = o->nb = 0;
    o->cap = k < 4 ? 256 : k < 8 ? 384 : BIG ? 2048 : 512;
    memcpy(o->sd, sd, 32);
    for (int j = 0; j < k; j += VL) {
        for (int l = 0; l < VL; l++) gau(e[l], sd, 0, j + l);
        for (int i = 0; i < N; i++) {
            vd x;
            for (int l = 0; l < VL; l++) x[l] = e[l][i];
            a[i] = x;
        }
        ntt(a);
        for (int i = 0; i < N; i++) {
            vd x = rd(a[i]);
            for (int l = 0; l < VL && j + l < k; l++) o->S[j + l][i][0] = x[l], o->S[j + l][i][1] = (double)x[l] / Q;
        }
    }
    int n = TD + 4 * k - 2;
    u8 *xp = up + b_key(k) - TD * N * XB / 8;
    if (up)
        for (int k0 = 0; k0 < n; k0 += VL) {
            for (int l = 0; l < VL; l++)
                gau(e[l], sd, 1, k0 + l); // order: key 1, key 2, then for j >= 1: shift S_(j-1) -> S_j, zero under S_j
            for (int i = 0; i < N; i++) {
                vd x = {0}, s = {0}, m = {0}, z = {0};
                for (int l = 0; l < VL && k0 + l < n; l++) {
                    int h = k0 + l, u = h - TD + 2, j = h < TD ? 0 : u / 4, g = u & 1;
                    s[l] = o->S[j][i][0];
                    if (h < TD)
                        x[l] = p->k1[h][i][0], m[l] = o->S[0][PS[EX[i] * 5 & 2 * N - 1]][0], z[l] = 1LL << DR + ZB * h;
                    else {
                        z[l] = 1LL << D2 + 17 * g;
                        if (u & 2)
                            x[l] = p->k2[g][i][0], m[l] = j ? 0 : o->S[0][PS[2 * N - EX[i]]][0];
                        else
                            x[l] = p->ks[g][i][0], m[l] = o->S[j - 1][i][0];
                    }
                }
                a[i] = rd(mv(m, z) - mv(x, s));
            }
            intt(a);
            for (int l = 0; l < VL && k0 + l < n; l++) {
                int b = k0 + l < TD ? 32 : RB;
                for (int i = 0; i < N; i++)
                    y[i] = sw(a[i][l] + e[l][i] - (b < RB ? Q >> 33 + XB : 0), b < RB ? 32 + XB : b) +
                           (b < RB ? 1 << XB - 1 : 0);
                if (b < RB) {
                    u64 z[N];
                    for (int i = 0; i < N; i++) z[i] = y[i] & (1 << XB) - 1, y[i] = (u32)(y[i] >> XB);
                    xp = put(xp, z, N, XB);
                }
                up = put(up, y, N, b);
            }
        }
}
IL int m7(int x) {
    x %= 257;
    return x < 0 ? x + 257 : x;
}
IL int c7(int x) {
    x = m7(x);
    return x > 128 ? x - 257 : x;
}
static int p7(int b, int e) {
    int r = 1;
    for (; e; e >>= 1, b = b * b % 257)
        if (e & 1) r = r * b % 257;
    return r;
}
static i16 G3[256], IV[257], P2[16];
static void fini() {
    if (*G3) return;
    for (int i = 0; i < 257; i++) IV[i] = p7(i, 255);
    for (int i = 0; i < 16; i++) P2[i] = p7(2, i);
    for (int i = 255; i >= 0; i--) G3[i] = p7(3, i);
} // roots of Y^16 - 2: 3^(3 + 16 t)
IL void axp(i16 *restrict d, const i16 *restrict s, int n, i16 m) {
    for (int i = 0; i < n; i++) {
        i16 x = d[i] - s[i] * m;
        d[i] = (x & 255) - (x >> 8);
    }
} // |s|, |m| <= 128; d stays in [-66, 322]
IL void nrm(i16 *d, int n, i16 m) {
    for (int i = 0; i < n; i++) {
        i16 x = d[i];
        x -= x > 128 ? 257 : 0;
        x *= m;
        x = (x & 255) - (x >> 8);
        d[i] = x > 128 ? x - 257 : x;
    }
} // times m, centred
typedef struct {
    int u, w, over;
    u32 *s;
    i16 *M;
    u16 *p;
    int U, n, *m;
    u32 *r;
} Need; // s: the n rows given; r: the u distinct ones below R (m: place of s[i] in r, then first place of r[j] in s), U
        // - u DUMMIES (not asked, no part in rank or verdict); BR16: LU at each root
static Need needp(const Tab *t, const u32 *s, int u, int U) {
    fini();
    Need o = {0, (U + 31) & ~31, 0, calloc(16, U + 1)};
    o.U = U;
    o.n = u;
    o.r = o.s + U + 1;
    o.m = (int *)o.r + U + 1;
    memcpy(o.s, s, 4 * u);
    for (int i = 0; i < U; i++) {
        int f = o.u, ok = i < u & o.s[i] < t->R;
        for (int j = 0; j < U; j++) f = j < o.u & o.r[j] == o.s[i] ? j : f;
        o.m[i] = ok ? f : U;
        ok &= f == o.u;
        o.r[o.u] = o.s[i] & -ok;
        o.m[U + o.u] = i;
        o.u += ok;
        o.s[i] &= -(o.m[i] < U);
    }
    u = o.u; // a repeat shares its row; a row past R comes back as zeros
    if (!t->c) {
        for (int x = 0, n = u; x < 2 * U; x++) {
            int f = n < U;
            for (int i = 0; i < U; i++) f &= i >= u | o.r[i] != x;
            o.r[n] = x;
            n += f;
        }
        return o;
    } // BR: dummies take the least free nodes
    int S = t->G, w = o.w;
    o.M = al(32L * S * w + 64);
    o.p = al(32 * S);
    memset(o.M, 0, 32L * S * w);
    for (int r = 0; r < 16; r++) {
        i16 *M = o.M + (size_t)r * S * w;
        u16 *p = o.p + r * S;
        for (int i = 0; i < S; i++) p[i] = i;
        for (int i = 0; i < U; i++)
            for (int j = 0; j < 8; j++)
                M[(j * t->c + t->h[j * t->R2 + o.r[i]]) * w + i] =
                    (i < u) * c7(G3[(3 + 16 * r) * t->u[j * t->R2 + o.r[i]] & 255]);
        for (int i = 0; i < U; i++) {
            M[p[i] * w + i] += i >= u;
            int f = S;
            for (int h = S - 1; h >= i; h--) f = m7(M[p[h] * w + i]) ? h : f;
            o.over |= f == S;
            f -= f == S;
            u16 x = p[f];
            p[f] = p[i];
            p[i] = x;
            i16 *a = M + x * w;
            int v = c7(IV[m7(a[i])]);
            nrm(a + i + 1, w - i - 1, v);
            a[i] = v;
            for (f = i + 1; f < S; f++) {
                i16 *b = M + p[f] * w;
                int m = b[i] = c7(b[i]);
                axp(b + i + 1, a + i + 1, w - i - 1, m);
            }
        }
    }
    if (o.over) o.u = 0;
    return o;
} // over: the empty set is asked.  Steps depend on (S, U) alone
static Need need(const Tab*t,const u32*s,int u){ return needp(t, s, u, u); }
static void nfree(Need *o) {
    free(o->s);
    if (o->M) free(o->M), free(o->p);
}
static int ask(const Tab *t, Sec *o, const Need *d, u8 *up) {
    for (int i = 0; i < o->ns; i++)
        if (o->seg[i] == t->seg) return 0;
    if (t->seg < 0 || d->U > t->G || o->ns == 16 || t->k != o->k || o->nb + t->K > o->cap) return 0;
    o->nb += t->K;
    o->g[o->ns] = 0;
    o->seg[o->ns++] = t->seg; // 0: this segment has served under s, or the set is full
    static __thread vd *a;
    if (!a) a = al(N * sizeof(vd));
    u64 *q = al(8 * t->Rp + 8), m = pow(2, t->u2 / 2.);
    u8 *u = al(t->Rp);
    memset(u, 0, t->Rp);
    for (int i = 0; i < d->u; i++) u[t->off + d->r[i]] = 1;
    i16 e[N];
    for (size_t j = 0; j < t->Rp / N; j += VL) {
        for (int i = 0; i < N; i++) {
            vd x;
            for (int l = 0; l < VL; l++) x[l] = t->a[(j + l) * N + i];
            a[i] = mw(x, o->S[0][i][0], o->S[0][i][1]);
        }
        intt(a);
        for (int l = 0; l < VL && j + l < t->Rp / N; l++) {
            gau(e, o->sd, 16 + t->seg, j + l);
            for (int i = 0; i < N; i++) {
                i64 y = llrint(mq(e[i] - a[i][l] + DL * u[(j + l) * N + i]) * ((double)m / Q));
                q[(j + l) * N + i] = y & -(i64)(y != m);
            }
        }
    }
    for (size_t i = 0; i < t->R; i += 2) q[i / 2] = q[t->off + i] * m + (i + 1 < t->R ? q[t->off + i + 1] : 0);
    put(up, q, (t->R + 1) / 2, t->u2);
    free(q);
    free(u);
    return 1;
}
#if VL == 8
typedef struct {
    int C, k;
    Co c1;
    vd *y;
    const u8 *const *up;
} Keys; // a cohort's keys, parsed once a session
static Keys kparse(const u8 *const *up, int C, int k) {
    Keys o = {C, k};
    o.up = up;
    const u32 **v = malloc(8 * C);
    for (int c = 0; c < C; c++) v[c] = (const u32 *)up[c];
    o.c1 = cohort(v, C, TD * N, 1, 32);
    free(v);
    int G = (C + 7) / 8, n = 4 * k - 2;
    o.y = al(64L * N * G * n);
    u64 z[N];
    for (int g = 0; g < G; g++)
        for (int h = 0; h < n; h++) {
            vd *y = o.y + ((size_t)g * n + h) * N;
            memset(y, 0, 64 * N);
            for (int l = 0; l < 8 && 8 * g + l < C; l++) {
                get(up[8 * g + l] + TD * 4 * N + h * (N * RB / 8), z, N, RB);
                for (int i = 0; i < N; i++)
                    y[i][l] = rint(((i64)(z[i] << 64 - RB) >> 64 - RB) * ((double)Q / (1LL << RB)));
            }
            ntt(y);
            for (int i = 0; i < N; i++) y[i] = rd(y[i]);
        }
    return o;
}
static void kfree(Keys *k) {
    cofree(&k->c1);
    free(k->y);
}
static double T_q, T_s, T_p, T_f;
static __m512i RT[18][4], SH[16];
typedef struct {
    const u8 *p;
    int n, e, c, h;
} St; // segment: n bytes at p times 2^e, ending at column c
IL void seek(const Tab *t, St *s, size_t z, size_t c) {
    int l = t->l, j = c / t->L, y = c - (size_t)j * t->L, i = y & l - 1;
    if (z - t->off >= t->R || j >= t->G) {
        s->n = 1 << 30;
        s->p = t->T;
        s->e = 17;
        return;
    }
    u32 E = j * (t->base + z);
    int h = E & l - 1, e = E >> __builtin_ctz(l) & 15;
    const u8 *X = t->T + (z - t->off) * t->L + y;
    if (i < h)
        s->p = X + l - h, s->n = h - i, s->e = e + 1;
    else
        s->p = X - h, s->n = l - i, s->e = e;
    s->c = c + s->n;
}
IL __m512i rz(__m512i y, int e) {
    const __m512i *R = RT[e];
    return _mm512_ternarylogic_epi32(R[2],_mm512_sllv_epi16(y,R[0]),_mm512_srlv_epi16(y,R[1]),0xCA)^ R[3];
}
static __attribute__((noinline)) __m512i edge(const Tab *t, St *z, size_t r) {
    __m512i v = _mm512_setzero_si512();
    for (int o = 0; o < 64;) {
        int m = z->n < 64 - o ? z->n : 64 - o;
        __mmask64 k = (m < 64 ? (1ULL << m) - 1 : ~0ULL) << o;
        v = _mm512_mask_mov_epi8(v, k, rz(_mm512_maskz_loadu_epi8(k, z->p - o), z->e));
        o += m;
        z->p += m;
        if (!(z->n -= m)) seek(t, z, r, (u32)z->c);
    }
    for (int i = 0; i < 4; i++) _mm_prefetch(z->p + 64 * i, _MM_HINT_T1);
    return v;
}
// nr rows in chunks of RC, nt tiles from column c0.  RC = 256: cohorts; 32: all slots while the rows are in cache.  ls:
// rows of one BR16 slot, ex their exponents
IL void scanc(const int RC, const int B16, const Tab *t, size_t nr, const u32 *ls, const u8 *ex, size_t c0, long nt,
              const Co *o, u32 *Y, size_t ys) {
    int G = o->G;
    St s[2][RC];
    __m512i d[RC], P = _mm512_setr_epi32(0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15);
    long pn = RC * (long)t->L / 64 / nt + 1;
#define SK(x, z)                         \
    if (!B16)                            \
        seek(t, x, z, c0);               \
    else {                               \
        size_t y = (z) < nr ? ls[z] : 0; \
        (x)->p = t->T + y * t->L;        \
        (x)->e = ex[y] >> 4;             \
        (x)->h = ex[y] & 15;             \
    }
    for (int i = 0; i < RC; i++) SK(s[0]+i,i)
    for (size_t r = 0, k = 0; r < nr; r += RC, k++) {
        St *u = s[k & 1], *w = s[~k & 1];
        for (int i = 0; i < RC; i++)
            SK(w+i,r+RC+i)const u8 *nx = t->T + (r + RC >= t->off && r + 2 * RC <= t->R ? r + RC - t->off : 0) * t->L;
        for (long b = 0; b < nt; b++) {
            const St *f = b + 2 < nt ? u : w;
            int fo = b + 2 == nt ? 0 : B16 ? 64 : 127;
            if (RC < 256)
                for (int i = 0; i < pn; i++) _mm_prefetch(nx + (b * pn + i) * 64, _MM_HINT_T2);
            for (int i = 0; i < RC; i += 4) {
                __m512i v[4];
                _Pragma("unroll") for (int l = 0; l < 4; l++) {
                    St *z = u + i + l;
                    if (B16) {
                        __m512i y = _mm512_shuffle_epi8(_mm512_load_si512(z->p), SH[z->h]);
                        v[l] = _mm512_mask_mov_epi8(rz(y, z->e), 0x0001000100010001ULL * ((1 << z->h) - 1),
                                                    rz(y, z->e + 1));
                        z->p += 64;
                        if (G < 4) _mm_prefetch(f[i + l].p + fo, _MM_HINT_T1);
                    } else if (z->n > 64) {
                        v[l] = rz(_mm512_loadu_si512(z->p), z->e);
                        if (RC < 256) _mm_prefetch(z->p + 192, _MM_HINT_T0);
                        z->p += z->e < 17 ? 64 : 0;
                        z->n -= 64;
                    } else
                        v[l] = edge(t, z, r + i + l);
                    v[l] = _mm512_permutexvar_epi32(P, v[l]);
                }
                __m512i t0 = _mm512_unpacklo_epi8(v[0], v[1]), t1 = _mm512_unpackhi_epi8(v[0], v[1]),
                        t2 = _mm512_unpacklo_epi8(v[2], v[3]), t3 = _mm512_unpackhi_epi8(v[2], v[3]);
                d[i] = _mm512_unpacklo_epi16(t0, t2);
                d[i + 1] = _mm512_unpackhi_epi16(t0, t2);
                d[i + 2] = _mm512_unpacklo_epi16(t1, t3);
                d[i + 3] = _mm512_unpackhi_epi16(t1, t3);
            }
            for (int g = 0; g < G; g++) {
                const i32 *q = o->q + ((r / 256 * G + g) * KB + r % 256 / 4) * 6;
                __m512i A[24];
                for (int i = 0; i < 24; i++) A[i] = _mm512_setzero_si512();
                for (int i = 0; i < RC / 4; i++) {
                    __m512i d0 = d[4 * i], d1 = d[4 * i + 1], d2 = d[4 * i + 2], d3 = d[4 * i + 3];
                    if (RC == 256 && g < 4) {
                        _mm_prefetch(f[g * 64 + i].p + fo, _MM_HINT_T1);
                        if (!fo) _mm_prefetch(f[g * 64 + i].p + 63, _MM_HINT_T1);
                    }
                    _Pragma("unroll") for (int l = 0; l < 6; l++) {
                        __m512i y = _mm512_set1_epi32(q[6 * i + l]);
                        A[4 * l] = _mm512_dpbusd_epi32(A[4 * l], d0, y);
                        A[4 * l + 1] = _mm512_dpbusd_epi32(A[4 * l + 1], d1, y);
                        A[4 * l + 2] = _mm512_dpbusd_epi32(A[4 * l + 2], d2, y);
                        A[4 * l + 3] = _mm512_dpbusd_epi32(A[4 * l + 3], d3, y);
                    }
                }
                _Pragma("unroll") for (int l = 0; l < 6; l++) {
                    __m512i *y = (__m512i *)(Y + o->cl[6 * g + l] * ys + b * 64);
                    __m128i h = _mm_cvtsi32_si128(o->sh[6 * g + l]);
                    for (int m = 0; m < 4; m++) y[m] = _mm512_add_epi32(y[m], _mm512_sll_epi32(A[4 * l + m], h));
                }
            }
        }
    }
}
static u32 *scanall(const Tab *t, const u8 *const *up, int C, int g) {
    double t0 = now();
    size_t ys = (size_t)g * t->L + 16, Rp = t->Rp;
    u32 *w = al(4 * Rp * C), *Y = al(4 * ys * C);
    const u32 **v = malloc(8 * C);
    u64 *z = al(4 * Rp + 64), m = pow(2, t->u2 / 2.);
    int bits = t->u2 & 1 ? 32 : t->u2 / 2, L = t->L; // Y[client][slot L + byte]
    if (!SH[0][0]) {
        for (int e = 0; e < 17; e++) {
            int f = e & 7;
            RT[e][0] = _mm512_set1_epi16(f);
            RT[e][1] = _mm512_set1_epi16(8 - f);
            RT[e][2] = _mm512_set1_epi8(255 << f);
            RT[e][3] = _mm512_set1_epi8((e & 8 ? 255 : 0) ^ (255 >> (8 - f)));
        }
        RT[17][0] = RT[17][1] = _mm512_set1_epi16(16);
        RT[17][3] = _mm512_set1_epi8(128);
        for (int h = 15; h >= 0; h--)
            for (int i = 0; i < 64; i++) ((u8 *)(SH + h))[i] = i - h & 15;
    }
    memset(w, 0, 4 * Rp * C);
    double im = 1. / m, sc = 0x1p32 / m;
    for (int c = 0; c < C; c++) {
        u32 *x = w + c * Rp + t->off;
        get(up[c], z, (t->R + 1) / 2, t->u2);
        for (size_t i = 0; i < t->R; i += 2) {
            i64 a = z[i / 2] * im, b = z[i / 2] - a * m;
            if (b < 0) a--, b += m;
            if (b >= m) a++, b -= m;
            x[i] = llrint(a * sc);
            if (i + 1 < t->R) x[i + 1] = llrint(b * sc);
        }
    }
    if (t->c) {
        size_t rs = t->R2 / t->c, rp = rs + 255 & ~255;
        u32 *x = al(4 * rp * C), *ls = al(4 * rp), *wt = al(4 * Rp * C);
        for (size_t i = 0; i < Rp; i += 16)
            for (int c = 0; c < C; c++)
                for (int e = 0; e < 16; e++) wt[(i + e) * C + c] = w[c * Rp + i + e];
        T_q += now() - t0;
        for (int s = 0; s < g; s++) {
            t0 = now();
            size_t n = 0;
            for (size_t i = 0; i < rs; i++) {
                u32 r = t->pi[s * rs + i];
                if (r < t->R) ls[n++] = r;
            }
            size_t np = n + 255 & ~255;
            if (!np) np = 256;
            memset(x, 0, 4 * rp * C);
            for (size_t i = 0; i < n; i++) {
                _mm_prefetch(wt + (size_t)ls[i + 8 < n ? i + 8 : i] * C, _MM_HINT_T0);
                for (int c = 0; c < C; c++) x[c * rp + i] = wt[(size_t)ls[i] * C + c];
            }
            for (int c = 0; c < C; c++) {
                u32 a = 0;
                v[c] = x + c * rp;
                for (size_t i = 0; i < n; i++) a -= v[c][i];
                for (int i = 0; i < L; i++) Y[c * ys + (size_t)s * L + i] = a * 128;
            }
            Co q = cohort(v, C, np, 0, bits);
            double t1 = now();
            T_q += t1 - t0;
            scanc(256, 1, t, n, ls, t->u + s / t->c * t->R2, 0, L / 64, &q, Y + (size_t)s * L, ys);
            cofree(&q);
            T_s += now() - t1;
        }
        free(x);
        free(ls);
        free(wt);
    } else {
        for (int c = 0; c < C; c++) {
            u32 a = 0;
            v[c] = w + c * Rp;
            for (size_t i = 0; i < Rp; i++) a -= v[c][i];
            for (size_t i = 0; i < ys; i++) Y[c * ys + i] = a * 128;
        }
        Co q = cohort(v, C, Rp, 0, bits);
        size_t nr = t->off + t->R + 255 & ~255; // rows past nr have w = 0
        double t1 = now();
        T_q += t1 - t0;
        if (C < 6)
            scanc(32, 0, t, nr, 0, 0, 0, (long)g * L / 64, &q, Y, ys);
        else
            for (int j = 0; j < nblk(t, g); j++)
                scanc(256, 0, t, nr, 0, 0, (size_t)j * N, 32, &q, Y + (size_t)j * N, ys);
        cofree(&q);
        T_s += now() - t1;
    }
    free(w);
    free(v);
    free(z);
    return Y;
}
static void finish(const Tab *t, const Keys *K, const u32 *YA, int g, int b0, int b1, u8 *const *out, u32 *raw) {
    int C = K->C, nb = nblk(t, g), n = 4 * K->k - 2;
    size_t ys = (size_t)g * t->L + 16;
    u32 *Y = al(4L * N * (C + 8)), ix[N];
    u64 z[N];
    vd *a = al(64 * N);
    for (int j = b0; j < b1; j++) {
        double t2 = now();
        for (int i = 0; i < N; i++) ix[i] = col(t, j, i);
        for (int c = 0; c < C; c++)
            for (int i = 0; i < N; i++) Y[c * N + i] = YA[c * ys + ix[i]];
        if (!t->B[j].V)
            packk((u8 *)t->B[j].U, &K->c1, Y);
        else
            for (int c = 0; c < C; c++) {
                u64 s[N] = {0};
                for (int k = 0; k < TD; k++) {
                    get(K->up[c] + b_key(K->k) - (TD - k) * N * XB / 8, z, N, XB);
                    for (int i = 0; i < N; i++) {
                        u64 y = ((u64)((const u32 *)K->up[c])[k * N + i] << XB) + z[i] - (1 << XB - 1);
                        const i32 *v = t->B[j].V + ((size_t)k * N + i) * N;
                        for (int h = 0; h < N; h++) s[h] += (2 * y + 1) * v[h];
                    }
                }
                for (int h = 0; h < N; h++) Y[c * N + h] += s[h] >> XB + 1;
            }
        double t3 = now();
        int e = last(t, g, j);
        const Blk *B = t->B + j;
        for (int c = 0; c < C; c += 8) {
            const vd *y = K->y + (size_t)c / 8 * n * N;
            for (int i = 0; i < N; i++) {
                int f = PS[2 * N - EX[i]];
                a[i] = rd(mv(y[i], S1(B->dB[0][i])) + mv(y[N + i], S1(B->dB[1][i])) + mv(y[f], S1(B->dA[0][i])) +
                          mv(y[N + f], S1(B->dA[1][i])));
            }
            for (int u = 1; j + u <= e; u++) {
                const vd *x = y + (4 * u - 2) * N;
                for (int i = 0; i < N; i++)
                    a[i] = rd(a[i] + mv(x[i], S1(B[u].dS[0][i])) + mv(x[N + i], S1(B[u].dS[1][i])) +
                              mv(x[2 * N + i], S1(B[u].dB[0][i])) + mv(x[3 * N + i], S1(B[u].dB[1][i])));
            }
            intt(a);
            for (int l = 0; l < 8 && c + l < C; l++) {
                for (int i = 0; i < N; i++) {
                    u32 x = Y[(size_t)(c + l) * N + i] + (u32)sw(a[i][l], 32);
                    if (raw) raw[((size_t)(c + l) * nb + j) * N + i] = x;
                    z[i] = x + (1u << 31 - BB) >> 32 - BB;
                }
                put(out[c + l] + (size_t)j * N * BB / 8, z, N, BB);
            }
        }
        T_p += t3 - t2;
        T_f += now() - t3;
    }
    free(Y);
    free(a);
}
static void answer(const Tab *t, const Keys *K, const u8 *const *up, int g, u8 *const *out, u32 *raw) {
    u32 *Y = scanall(t, up, K->C, g);
    finish(t, K, Y, g, 0, nblk(t, g), out, raw);
    free(Y);
} // needs t->k <= K->k; BR16: g = G
#endif
// P[slot][L] residues -> X[need][L] bytes (x = residue - 1); 0 if a residue is 0
static int solve(const Tab *t, const Need *d, i16 *P, u8 *X) {
    int L = t->L, l = t->l, u = d->U, ok = 1;
    if (t->c) {
        int W = L / 16, wp = W + 31 & ~31, S = t->G;
        i16 *E = al(32L * S * wp), *Z = al(32L * (u + 1) * wp);
        i32 V[16][16], I[16][16];
        for (int i = 0; i < 16; i++)
            for (int r = 0; r < 16; r++)
                V[i][r] = G3[(3 + 16 * r) * i & 255], I[r][i] = G3[-(3 + 16 * r) * i & 255] * 241 % 257;
        memset(E, 0, 32L * S * wp);
        for (int s = 0; s < S; s++)
            for (int w = 0; w < W; w++) {
                i32 y[16] = {0};
                for (int i = 0; i < 16; i++)
                    for (int r = 0; r < 16; r++) y[r] += P[(size_t)s * L + 16 * w + i] * V[i][r];
                for (int r = 0; r < 16; r++) E[((size_t)r * S + s) * wp + w] = y[r] % 257;
            }
        for (int r = 0; r < 16; r++) {
            const i16 *M = d->M + (size_t)r * S * d->w;
            const u16 *p = d->p + r * S;
            i16 *z = Z + (size_t)r * u * wp;
            for (int i = 0; i < u; i++) {
                i16 *a = z + i * wp;
                const i16 *m = M + p[i] * d->w;
                memcpy(a, E + ((size_t)r * S + p[i]) * wp, 2 * wp);
                for (int j = 0; j < i; j++) axp(a, z + j * wp, wp, m[j]);
                nrm(a, wp, m[i]);
            }
            for (int i = u - 1; i >= 0; i--) {
                i16 *a = z + i * wp;
                const i16 *m = M + p[i] * d->w;
                for (int j = i + 1; j < u; j++) axp(a, z + j * wp, wp, m[j]);
                nrm(a, wp, 1);
            }
        }
        for (int j = 0; j < u; j++)
            for (int w = 0; w < W; w++) {
                i32 y[16] = {0};
                for (int r = 0; r < 16; r++)
                    for (int i = 0; i < 16; i++) y[i] += (Z[((size_t)r * u + j) * wp + w] + 257) * I[r][i];
                for (int i = 0; i < 16; i++) {
                    int x = y[i] % 257;
                    ok &= x != 0 | j >= d->u;
                    X[(size_t)j * L + 16 * w + i] = x - 1;
                }
            }
        free(E);
        free(Z);
        return ok;
    }
    i16 *T = al(2 * L);
    int lb = __builtin_ctz(l);
    u32 r0 = t->base + t->off;
    for (long i = 0; i < (long)u * L; i += L) nrm(P + i, L, 1); // Bjorck-Pereyra in A_l
#define YM(a, x, E, f)                                                  \
    {                                                                   \
        int s = (E) & l - 1, e = (E) >> lb;                             \
        for (int w = 0; w < L; w += l)                                  \
            axp(a + w + s, x + w, l - s, c7(P2[e & 15]) * (f)),         \
                axp(a + w, x + w + l - s, s, c7(P2[e + 1 & 15]) * (f)); \
        nrm(a, L, 1);                                                   \
    } // a -= f Y^E x
    for (int k = 0; k < u - 1; k++)
        for (int j = u - 1; j > k; j--) {
            i16 *a = P + (size_t)j * L, *x = a - L;
            YM(a, x, r0 + d->r[k], 1)
        }
    for (int k = u - 2; k >= 0; k--) {
        for (int j = k + 1; j < u; j++) {
            i16 *x = P + (size_t)j * L;
            u32 dl =
                d->r[j] - d->r[j - k - 1]; // 1/(z - 1) = -prod (1 + z^(2^i))/2 until z^(2^i) = -1; all lb + 3 steps run
            for (int i = 0; i < lb + 3; i++, dl *= 2) {
                memcpy(T, x, 2 * L);
                YM(x, T, dl, -!!(dl & 8 * l - 1))
            }
            memcpy(T, x, 2 * L);
            memset(x, 0, 2 * L);
            YM(x, T, -(r0 + d->r[j - k - 1]) - l, 1)
        }
        for (int j = k; j < u - 1; j++)
            axp(P + (size_t)j * L, P + (size_t)(j + 1) * L, L, 1), nrm(P + (size_t)j * L, L, 1);
    }
    for (long i = 0; i < (long)u * L; i++) {
        ok &= P[i] != 0 | i >= (long)d->u * L;
        X[i] = P[i] < 0 ? P[i] + 256 : P[i] - 1;
    }
    free(T);
    return ok;
}
static double E2, EN, EM; // residual statistics in units of Th
typedef int (*Chk)(void *, int, const u8 *);
// 1 = accept; X (room for d->U rows) gets the rows in the order given; chk(ca, i, row) must test every byte; it runs
// d->U times (i < d->U, d->s[i] < R), dummies ignored
static int decode(const Tab *t, Sec *o, const Need *d, int g, double sf, const u8 *mk, const u8 *re, u8 *X, Chk chk,
                  void *ca) {
    static __thread vd *a;
    if (!a) a = al(N * sizeof(vd));
    int nb = nblk(t, g), L = t->L, k = t->k, u = d->U, ng = (nb + k - 1) / k, *cn = calloc(g, 4);
    long n = (long)g * L;
    i64 *v = al(8 * n), f[N], lf[1 << BB];
    u64 z[N];
    i16 *P = al(2 * n);
    i32 *Y = al(4 * n);
    int h_ = 0;
    while (h_ < o->ns && o->seg[h_] != t->seg) h_++;
    if (h_ == o->ns || (o->g[h_] = o->g[h_] ?: g) != g || g > t->G || g < u || t->c && g < t->G ||
        sf < sfl(beta((t->c ? 8. : g) * t->R * L, o->cap, k)))
        puts("not asked, second g, or small sf"), exit(1);
    u8 *x = al((size_t)(2 * u + 2) * L), *y = x + (size_t)u * L, *Z = y + L;
    memset(Z + (size_t)u * L, 0, L);
    double *c = al(8L * N * (ng + VL));
    for (int i = 0; i < 1 << BB; i++) lf[i] = ((u64)i * Q + (1 << BB - 1)) >> BB;
    if (t->c)
        for (int i = 0; i < 8 * u; i++) cn[i % 8 * t->c + t->h[i % 8 * t->R2 + d->r[i / 8]]] += i / 8 < d->u;
    else
        for (int i = 0; i < g; i++) cn[i] = d->u;
    for (int b = 0; b < ng; b += VL) {
        for (int l = 0; l < VL; l++) {
            if (b + l < ng) get(mk + (size_t)(b + l) * (N * MB / 8), z, N, MB);
            for (int i = 0; i < N; i++) a[i][l] = (i64)(2 * z[i] + 1 << LQ - 1 - MB) - OF2;
        }
        for (int i = 0; i < N; i++) a[i] = rd(a[i]);
        ntt(a);
        for (int i = 0; i < N; i++) {
            vd x = rd(a[i]);
            for (int l = 0; l < VL && b + l < ng; l++) c[(size_t)(b + l) * N + i] = x[l];
        }
    }
    for (int b = 0; b < nb; b += VL) {
        for (int i = 0; i < N; i++) {
            vd x = {0}, y = {0};
            for (int l = 0; l < VL && b + l < nb; l++)
                x[l] = c[(size_t)((b + l) / k) * N + i], y[l] = o->S[last(t, g, b + l) - b - l][i][0];
            a[i] = mv(x, y);
        }
        intt(a);
        for (int l = 0; l < VL && b + l < nb; l++) {
            flood(f, sf, o->sd, 16 + t->seg, b + l);
            get(re + (size_t)(b + l) * N * BB / 8, z, N, BB);
            int w = t->c ? N / g : N;
            for (int i = 0; i < N; i += w) {
                size_t h = col(t, b + l, i);
                int q = 129 * cn[h / L];
                for (int j = 0; j < w; j++) {
                    i64 x = lf[z[i + j]] + (i64)a[i + j][l] + f[i + j];
                    x += x < 0 ? Q : 0;
                    x -= x >= Q ? Q : 0;
                    v[h + j] = x;
                    P[h + j] = (((u64)x * 257 + Q / 2) / Q + q) % 257;
                }
            }
        }
    }
    int ok = solve(t, d, P, x);
    memset(Y, 0, 4 * n);
    for (int i = 0; i < u; i++) {
        trout(Z + (size_t)i * L, x + (size_t)i * L, L, t->l);
        int on = -(i < d->u);
        ok &= chk(ca, d->m[u + i], Z + (size_t)i * L) | !on;
        for (int j = 0; j < (t->c ? 8 : g); j++) {
            u32 r = d->r[i], E = t->c ? t->u[j * t->R2 + r] : j * (t->base + t->off + r);
            i32 *q = Y + (size_t)(t->c ? j * t->c + t->h[j * t->R2 + r] : j) * L;
            for (int w = 0; w < L; w += t->l) code(y + w, x + (size_t)i * L + w, E, t->l, 0, t->l);
            for (int w = 0; w < L; w++) q[w] += y[w] - 128 & on;
        }
    }
    for (long j = 0; j < n; j++) {
        int y = m7(Y[j]);
        i64 r = v[j] - DL * y + (Y[j] - y) / 257;
        r += r < -Q / 2 ? Q : 0;
        r -= r > Q / 2 ? Q : 0;
        ok &= llabs(r) < DL / 2 - g;
        double e = fabs(r * (2. / DL));
        E2 += e * e;
        EM = e > EM ? e : EM;
    }
    EN += n;
    for (int i = 0; i < u; i++) memcpy(X + (size_t)i * L, Z + (size_t)d->m[i] * L, L);
    free(v);
    free(P);
    free(c);
    free(Y);
    free(x);
    free(cn);
    return ok;
}
