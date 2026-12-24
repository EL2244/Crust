// the client alone, portable (any vector width, or scalar).  client w|r file: write | replay a small session (equal
// uploads, true decode); client s rate lgrows: times of the box steps on the tables N, Wd, Bd and F at nearby shapes,
// on junk replies (fixed steps), trials on 2^lgrows rows x 4,096 keys
#include "files.h"
#ifdef __aarch64__
#include <arm_neon.h>
typedef uint8x16_t B;
typedef uint64x2_t B2;
#define RD(v, k) v = vaesmcq_u8(vaeseq_u8(v, k))
#define ENC(v, k)                                   \
    for (int r = 0; r < NR - 1; r++)                \
        for (int c = 0; c < NB; c++) RD(v[c],k[r]); \
    for (int c = 0; c < NB; c++) v[c] = vaeseq_u8(v[c], k[NR - 1]) ^ k[NR];
#define MUL(t, s) \
    ((B2)vmull_p64((poly64_t)(t)[0], (poly64_t)(s)[0]) ^ (B2)vmull_high_p64((poly64x2_t)(t), (poly64x2_t)(s)))
#define WID(v) vmovl_u32(vget_low_u32((uint32x4_t)(v)))
#else
typedef __m128i B;
typedef u64 B2 __attribute__((vector_size(16)));
#define ENC(v, k)                                                         \
    for (int c = 0; c < NB; c++) v[c] ^= k[0];                            \
    for (int r = 1; r < NR; r++)                                          \
        for (int c = 0; c < NB; c++) v[c] = _mm_aesenc_si128(v[c], k[r]); \
    for (int c = 0; c < NB; c++) v[c] = _mm_aesenclast_si128(v[c], k[NR]);
#define MUL(t, s) (B2)(_mm_clmulepi64_si128((B)(t), (B)(s), 0) ^ _mm_clmulepi64_si128((B)(t), (B)(s), 17))
#define WID(v) (B2) _mm_cvtepu32_epi64(v)
#endif
#define NR 14
#define NB 8
typedef u32 B4 __attribute__((vector_size(16)));
// rows: nu | 0, the two 64-bit windows of s (bits 64.., 32..), x at the top of 32 bits.  Bits 96..127 of s tag =
// bits 32..63 of (t_lo s[64..] + t_hi s[32..96))
static __attribute__((noinline)) long trial(const B *K, int q, const B *nu, const B2 *s, const B4 *x, int n, u32 m,
                                            u32 *hit) {
    long h = 0;
    B4 M = {m, m, m, m};
    for (int u = 0; u < q; u++) {
        B k[NR + 1];
        for (int r = 0; r <= NR; r++) k[r] = K[u * (NR + 1) + r];
        for (int i = 0; i < n; i += NB) {
            B v[NB];
            for (int c = 0; c < NB; c++) v[c] = nu[i + c];
            ENC(v,k)B4 y[NB];
            for (int c = 0; c < NB; c++) {
                B2 t = WID(v[c]);
                y[c] = (B4)MUL(t,s[i+c]);
            }
            B4 a = __builtin_shufflevector(__builtin_shufflevector(y[0], y[1], 1, 5, 0, 4),
                                           __builtin_shufflevector(y[2], y[3], 1, 5, 0, 4), 0, 1, 4, 5),
               b = __builtin_shufflevector(__builtin_shufflevector(y[4], y[5], 1, 5, 0, 4),
                                           __builtin_shufflevector(y[6], y[7], 1, 5, 0, 4), 0, 1, 4, 5);
            B2 e = (B2)((a & M) == x[i / 4] | (b & M) == x[i / 4 + 1]);
            hit[h] = u << 20 | i;
            h += !!(e[0] | e[1]);
        }
    }
    return h;
}
static Own O;
static File F;
static int co(void *a, int i, const u8 *x) { return ochk(&O, ((u32 *)a)[i], x); }
static int cf(void *a, int i, const u8 *x) { return fchk(&F, ((u32 *)a)[i], x); }
static int c1(void *a, int i, const u8 *x) { return 1; }
static double T0;
static const char *PN_;
static void ph(const char *s) {
    double t = now();
    if (PN_) printf("%s %.1f; ", PN_, (t - T0) * 1e3);
    PN_ = s;
    T0 = now();
}
int main(int c, char **v) {
    u32 seed[8] = {1}, sd[8] = {9}, sel[512];
    static Sec S;
    u8 *ku = al(b_key(8)), *up = al(1 << 20), *re = al(1 << 20), *mk = al(1 << 20), *X = al(1 << 20), h[48], g[32];
    if (*v[1] != 's') {
        Par *p = par(seed);
        FILE *f = fopen(v[2], v[1]);
        int w = *v[1] == 'w';
        for (int j = 0; j < 2; j++) {
            int R = 3000, L = j ? 2048 : 256, G = j ? 3 : 32, U = j ? 3 : 24;
            Tab *t = tab(p, seed, 0, R, L, j ? N : 16, G, 2, j, w);
            u8 *D = al(R * L);
            xof(D, R * L, seed, 99, j, 0);
            if (!j) keys(p, &S, sd, 2, ku);
            for (int i = 0; i < U; i++) sel[i] = i * 117 + j;
            Need d = need(t,sel,U);
            ask(t, &S, &d, up);
            hk(h, 0, 0, ku, b_key(2));
            hk(h + 16, 1, 0, up, b_up(t));
#if VL == 8
            if (w) {
                for (int i = 0; i < R; i++) tput(t, i, D + i * L);
                build(p, t, 0, t->K, 1);
                masks(t, G, mk);
                Keys K = kparse(&ku, 1, 2);
                answer(t, &K, &up, G, &re, 0);
                fwrite(h, 1, 32, f);
                fwrite(mk, 1, b_mask(t, G), f);
                fwrite(re, 1, b_down(t, G), f);
            } else
#endif
                fread(g, 1, 32, f), fread(mk, 1, b_mask(t, G), f), fread(re, 1, b_down(t, G), f),
                    printf("uploads equal %d ", !memcmp(g, h, 32));
            int ok = decode(t, &S, &d, G, sfl(beta(5e10, 256, 2)), mk, re, X, c1, 0);
            for (int i = 0; i < U; i++) ok &= !memcmp(X + i * L, D + sel[i] * L, L);
            printf("decoded %d\n", ok);
        }
        B K[NR + 1], n[8] = {0};
        B2 s[8];
        B4 x[2] = {0};
        xof(K, sizeof K, seed, 1, 1, 1);
        xof(s, 128, seed, 2, 2, 2);
        for (int i = 0; i < 8; i++) n[i] = (B)(B2){s[i][0] * 3, 0};
        B y[8];
        memcpy(y, n, 128);
        ENC(y,K)u64 t = ((B2)y[5])[0];
        unsigned __int128 z = (unsigned __int128)s[5][0] << 64 | s[5][1], r = 0;
        for (int i = 0; i < 64; i++)
            if (t >> i & 1) r ^= z << i;
        x[1][1] = (u32)(r >> 102) << 6;
        s[5][1] = z >> 32;
        printf("planted hit found %ld\n", trial(K, 1, n, s, x, 8, ~63u, sel));
        return 0;
    }
    int r = atoi(v[2]), b = r > 5, n = 38400 * r,
        V[4][6] = {{b ? 22589 : 6777, b ? 832 : 768, 16, b ? 128 : 64, b ? 120 : 56, 640},
                   {b ? 16384 : 8192, b ? 1536 : 1024, 16, 32, 24, b ? 1152 : 720},
                   {b ? 29539 : 19200, b ? 32768 : 16384, N, 4, 4, b ? 32448 : 16064},
                   {b ? 128001 : 76801, b ? 3584 : 2048, 16, 128, 120}},
        o[6] = {0, 1, 2, 2, 1, 3};
    Tab *t[4];
    rb(re, 1 << 20);
    rb(mk, 1 << 20);
    static u8 cap[1 << 16];
    u8 *fl = al(11 * n + 64);
    rb(fl, 11 * n);
    B *nu = al(16 * n + 128), *K = al(16 * (NR + 1) << 12);
    B2 *s = al(16 * n + 128);
    B4 *x = al(4 * n + 64);
    u32 *hit = al(4 * n);
    rb(K, 16 * (NR + 1) << 12);
    int kk = b ? 8 : 4;
    F = shape(1228800 * r, 1 + b, 2, 256, 128);
    F.L = V[3][1];
    F.cap = cap;
    ph("par");
    Par *p = par(seed);
    for (int j = 0; j < 6; j++) {
        int *w = V[o[j]], f = j == 5;
        BIG = f;
        if (j < 3 || f) ph(f ? "F tab" : "tab"), t[o[j]] = tab(p, seed, 0, w[0], w[1], w[2], w[3], f ? kk : 4, o[j], 0);
        if (j % 3 == 0 || f) ph(f ? "F keys" : "keys"), sd[1]++, keys(p, &S, sd, f ? kk : 4, ku);
        ph(f ? "F ask" : "ask");
        for (int i = 0; i < w[4]; i++) sel[i] = i * (w[0] / w[4]) + rnd() % 40;
        Need d = need(t[o[j]],sel,w[4]);
        if (!ask(t[o[j]], &S, &d, up)) puts("refused");
        ph(f ? "F dec" : "dec");
        O = (Own){w[0], 0, w[5], (w[1] - w[5]) / 32, w[1], j, cap};
        decode(t[o[j]], &S, &d, w[3], sfl(beta(5e10, S.cap, S.k)), mk, re, X, f ? cf : co, d.s);
        nfree(&d);
    }
    ph("filter");
    {
        u64 a = 0, bp = 0;
        for (int i = 0; i < n; i++) {
            u64 y, z;
            memcpy(&y, fl + bp / 8, 8);
            y >>= bp & 7;
            int u = __builtin_ctzll(~y | 256);
            a += (u64)u << 45 | y >> u + 1 & (1ULL << 45) - 1;
            bp += u + 46;
            memcpy(&z, fl + bp / 8, 8);
            z >>= bp & 7;
            bp += 40;
            u32 m[8] = {a, a >> 32, 0, 0, 5}, k[8];
            b3c(k, sd, (u8 *)m, 32, 0, 27);
            nu[i] = (B)(B2){a, 0};
            s[i] = (B2){(u64)k[3] << 32 | k[2], (u64)k[2] << 32 | k[1]};
            ((u32 *)x)[i] = z << 6;
        }
        hk(h, 0, 0, (u8 *)nu, 16 * n);
    } // Rice, a call a row, the list's digest for the tie
    ph("marks");
    long H = trial(K, 1, nu, s, x, n, ~0u << 18, hit);
    ph("trials");
    n = 1 << atoi(v[3]);
    for (int i = 0; i < n; i += 512) H += trial(K, 4096, nu + i, s + i, x + i / 4, 512, ~63u, hit);
    double e = now() - T0;
    ph(0);
    printf("ms; %.2f ns a trial (%d rounds), passes %ld\n", e / n / 4096 * 1e9, NR, H);
}
