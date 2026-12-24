// The vector implementation, compiled once with -mavx2 and once with -mavx512bw.
//
// A vector of four polynomials is kept as 64 rows of 16 lanes. Lane 4m+a of row i is
// coefficient 4i+a of polynomial m, so each lane is an element of the subring in Y = X^4.
// The first ranking puts one key in each lane instead, on the widest vectors available.
// No branch, index or loop bound depends on a key, a ciphertext or a decoded value.
#include <immintrin.h>
#include <stdlib.h>
#include <string.h>
#include "kem.h"

enum { QINV = -3327, R_MOD = 2285, INV64 = 3277, INV2 = 1665 };
enum { CHUNK_START = 1, CHUNK_END = 2, ROOT = 8, KEYED = 16, ONE_BLOCK = 27 };
typedef struct { u32 z, zq; } konst;
static konst ZETA[64];
static const u32 BLAKE_IV[4] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a};
static const u8 SCHEDULE[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
    {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1},
    {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4},
    {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
void blake3_compress_in_place(u32 cv[8], const u8 block[64], u8 len, u64 counter, u8 flags);

typedef __m256i Y;
#define V Y
#define N(x) y_##x
#define I(x) _mm256_##x
#define S(x) _mm256_##x##_si256
#define BLEND_ODD(a, b) _mm256_blend_epi16(a, b, 0xaa)
#ifdef __AVX512VL__
#define ROR(x, n) _mm256_ror_epi32(x, n)
#define ROR16(x) ROR(x, 16)
#define ROR8(x) ROR(x, 8)
#else
#define ROR(x, n) _mm256_or_si256(_mm256_srli_epi32(x, n), _mm256_slli_epi32(x, 32 - (n)))
#define BYTES(a, b, c, d) _mm256_setr_epi8(a, b, c, d, a + 4, b + 4, c + 4, d + 4, a + 8, b + 8, \
    c + 8, d + 8, a + 12, b + 12, c + 12, d + 12, a, b, c, d, a + 4, b + 4, c + 4, d + 4, a + 8, \
    b + 8, c + 8, d + 8, a + 12, b + 12, c + 12, d + 12)
#define ROR16(x) _mm256_shuffle_epi8(x, BYTES(2, 3, 0, 1))
#define ROR8(x) _mm256_shuffle_epi8(x, BYTES(1, 2, 3, 0))
#endif
#include "lanes.h"

#ifdef __AVX512BW__
#undef V
#undef N
#undef I
#undef S
#undef BLEND_ODD
#undef ROR
#define V __m512i
#define N(x) z_##x
#define I(x) _mm512_##x
#define S(x) _mm512_##x##_si512
#define BLEND_ODD(a, b) _mm512_mask_blend_epi16(0xaaaaaaaa, a, b)
#define ROR(x, n) _mm512_ror_epi32(x, n)
#include "lanes.h"
#define API(x) avx512_##x
#define EQ32(a, b) _mm512_movm_epi32(_mm512_cmpeq_epi32_mask(a, b))
#ifdef __AVX512VNNI__
#define MAC(acc, a, b) _mm512_dpwssd_epi32(acc, a, b)
#endif
#else
#define API(x) avx2_##x
#define EQ32(a, b) _mm256_cmpeq_epi32(a, b)
#endif
#ifndef MAC
#define MAC(acc, a, b) I(add_epi32)(acc, I(madd_epi16)(a, b))
#endif

enum { KEYS = sizeof(V) / 2, HALF = KEYS / 2 };  // keys in a group, and 32-bit lanes

typedef Y rows[64];
typedef Y matrix[64][8][2];  // for each root and pair of input lanes: even and odd output lanes
typedef struct { V s[64][8][2], h[2][8]; } group;  // even and odd keys of a group
struct API(wallet) { u32 g, dt[8], sd[8]; group *keys; u32 *order; };

static const params *P;
static matrix MAT_A, MAT_AT;               // A, scaled by 2^16; A transposed, by 2^16 / 64
static rows ZU, ZV, LAST[2], UNLAST[2];    // dithers; the seventh layer of FIPS 203's NTT
static konst BY_R[2][64], BY_R64[2][64];   // 2^16 and 2^16 / 64, and these times the root

static int centered(int x) { return ((x % Q + Q) + Q / 2) % Q - Q / 2; }
static int power(int x, int e) { int r = 1; for (; e; e--) r = r * x % Q; return r; }
static konst constant(int c) {  // mulk by the result multiplies by c
    i16 z = centered(c * R_MOD);
    return (konst){(uint16_t)z * 0x10001u, (uint16_t)(z * QINV) * 0x10001u};
}
static Y lanes4(int a, int b, int c, int d) {
    return _mm256_setr_epi16(a, b, c, d, a, b, c, d, a, b, c, d, a, b, c, d);
}
static void constant4(rows out[2], int k, int low, int high) {
    konst a = constant(low), b = constant(high);
    out[0][k] = lanes4(a.z, a.z, b.z, b.z), out[1][k] = lanes4(a.zq, a.zq, b.zq, b.zq);
}

void API(setup)(const params *p) {
    P = p;
    for (int k = 0; k < 64; k++) {
        int z = zetas[64 + k], root = z * z % Q, a[4][4][8];
        ZETA[k] = constant(zetas[k]);
        BY_R[0][k] = constant(R_MOD), BY_R[1][k] = constant(R_MOD * root % Q);
        BY_R64[0][k] = constant(R_MOD * INV64 % Q);
        BY_R64[1][k] = constant(R_MOD * INV64 % Q * root % Q);
        constant4(LAST, k, 1, z), constant4(UNLAST, k, INV2, INV2 * power(z, Q - 2) % Q);
        i16 *zu = (i16 *)&ZU[k], *zv = (i16 *)&ZV[k];
        for (int l = 0; l < 16; l++) zu[l] = p->zu[l / 4][4 * k + l % 4], zv[l] = p->zv[4 * k + l % 4];
        // a[l][m][4+n] is coefficient n of the entry modulo X^4 - root; a[l][m][n] is root times it
        for (int l = 0; l < 4; l++)
            for (int m = 0; m < 4; m++)
                for (int n = 0; n < 4; n++) {
                    const i16 *y = p->A[l][m] + 4 * k + n % 2;
                    int x = n < 2 ? (y[0] + y[2]) * INV2 % Q
                                  : (y[0] - y[2] + Q) * INV2 % Q * power(z, Q - 2) % Q;
                    a[l][m][4 + n] = x, a[l][m][n] = x * root % Q;
                }
        for (int out = 0; out < 16; out++)
            for (int in = 0; in < 16; in++) {
                int l = out / 4, m = in / 4, n = 4 + out % 4 - in % 4, at = out / 2 * 2 + in % 2;
                ((i16 *)&MAT_A[k][in / 2][out % 2])[at] = centered(a[l][m][n] * R_MOD);
                ((i16 *)&MAT_AT[k][in / 2][out % 2])[at] = centered(a[m][l][n] * R_MOD % Q * INV64);
            }
    }
}

// ---- Hash streams and noise --------------------------------------------------------------

// 512 bytes of output, from block "first" on
static void stream8(u8 *out, const u32 cv[8], const u32 block[16], u32 len, u32 flags, u32 first) {
    Y m[16], w[16];
    for (int i = 0; i < 16; i++) m[i] = y_dup32(block[i]);
    Y counter = _mm256_add_epi32(y_dup32(first), _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
    y_blake3(w, 16, cv, m, counter, len, flags);
    for (int i = 0; i < 16; i += 2) {
        u64 t[8];
        _mm256_storeu_si256((Y *)t, _mm256_unpacklo_epi32(w[i], w[i + 1]));
        _mm256_storeu_si256((Y *)t + 1, _mm256_unpackhi_epi32(w[i], w[i + 1]));
        for (int l = 0; l < 8; l++) memcpy(out + 64 * l + 4 * i, t + l % 2 + l / 4 * 2 + (l & 2) * 2, 8);
    }
}

static void key_stream(u8 out[512], const u32 sd[8], u32 j, u32 part) {
    stream8(out, sd, (const u32[16]){1 | j << 8}, 3, ONE_BLOCK, 8 * part);
}

static void coin_stream(u8 out[1536], const u8 in[144]) {
    u32 cv[8], last[16] = {0};
    memcpy(cv, P->k_coin, 32), memcpy(last, in + 128, 16);
    blake3_compress_in_place(cv, in, 64, 0, KEYED | CHUNK_START);
    blake3_compress_in_place(cv, in + 64, 64, 0, KEYED);
    for (int i = 0; i < 3; i++) stream8(out + 512 * i, cv, last, 16, KEYED | CHUNK_END | ROOT, 8 * i);
}

INLINE Y cbd(Y nibbles) {
    const Y table = _mm256_setr_epi8(2, 3, 3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 0, 1, 1, 2,
                                     2, 3, 3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 0, 1, 1, 2);
    return y_sub(_mm256_shuffle_epi8(table, _mm256_or_si256(nibbles, y_dup(0x8000))), y_dup(2));
}

static void noise_rows(rows r, const u8 b[512]) {
    const Y spread = _mm256_setr_epi16(0x8000, 0x8000, 0x8001, 0x8001, 0x8002, 0x8002, 0x8003, 0x8003,
                                       0x8004, 0x8004, 0x8005, 0x8005, 0x8006, 0x8006, 0x8007, 0x8007);
    for (int i = 0; i < 64; i++) {
        u64 x;
        memcpy(&x, b + 8 * i, 8);
        Y t = _mm256_shuffle_epi8(_mm256_set1_epi64x(x), spread);
        t = _mm256_srli_epi16(_mm256_mullo_epi16(t, y_dup32(0x00010010)), 4);
        r[i] = cbd(_mm256_and_si256(t, y_dup(15)));
    }
}

// Nibbles 4i to 4i+3 of b in the top bits of lanes 0 to 3, repeated four times
INLINE Y nibbles_high(const u8 *b, int i) {
    return _mm256_mullo_epi16(y_dup(b[2 * i] | b[2 * i + 1] << 8), lanes4(4096, 256, 16, 1));
}

// ---- Products ------------------------------------------------------------------------------

static void apply(rows out, matrix M, const rows x) {
    for (int k = 0; k < 64; k++) {
        Y even = y_dup(0), odd = even;
        for (int p = 0; p < 8; p++) {
            Y pair = y_dup32(((const u32 *)&x[k])[p]);
            even = _mm256_add_epi32(even, _mm256_madd_epi16(M[k][p][0], pair));
            odd = _mm256_add_epi32(odd, _mm256_madd_epi16(M[k][p][1], pair));
        }
        out[k] = y_reduce(even, odd);
    }
}

// o[c] is the row whose dot product with a row of s gives coefficient c of the inner product
INLINE void expand(Y o[4], Y x, konst by[2][64], int k) {
    Y plain = y_mulk(x, by[0] + k), wrapped = y_mulk(x, by[1] + k);
#define PICK(a, b, c, d) _mm256_setr_epi16(a, b, c, d, a + 0x808, b + 0x808, c + 0x808, d + 0x808, \
                                           a, b, c, d, a + 0x808, b + 0x808, c + 0x808, d + 0x808)
    // Reversing each group of four lanes leaves only rotations to do.
    Y p = _mm256_shuffle_epi8(plain, PICK(0x0706, 0x0504, 0x0302, 0x0100));
    Y w = _mm256_shuffle_epi8(wrapped, PICK(0x0706, 0x0504, 0x0302, 0x0100));
    o[0] = _mm256_or_si256(_mm256_srli_epi64(p, 48), _mm256_slli_epi64(w, 16));
    o[1] = _mm256_or_si256(_mm256_srli_epi64(p, 32), _mm256_slli_epi64(w, 32));
    o[2] = _mm256_or_si256(_mm256_srli_epi64(p, 16), _mm256_slli_epi64(w, 48));
    o[3] = p;
}

// Four sums of 32-bit lanes: words 0 to 3 of each half hold that half's part
INLINE Y sums4(Y a, Y b, Y c, Y d) {
    return _mm256_hadd_epi32(_mm256_hadd_epi32(a, b), _mm256_hadd_epi32(c, d));
}
INLINE Y join(Y a, Y b) {
    return _mm256_add_epi32(_mm256_permute2x128_si256(a, b, 0x20), _mm256_permute2x128_si256(a, b, 0x31));
}

// One polynomial from its four sums, in lanes 0 to 3
INLINE Y one_poly(const Y d[4]) {
    Y t = sums4(d[0], d[2], d[1], d[3]);
    t = join(t, t);
    return y_reduce(t, _mm256_shuffle_epi32(t, 0xee));
}

// ---- Rounding and packing ------------------------------------------------------------------

INLINE Y canonical(Y x) {
    x = y_center(x);
    return y_add(x, _mm256_and_si256(_mm256_srai_epi16(x, 15), y_dup(Q)));
}

INLINE Y round10(Y x) {  // an estimate that is right or one too large, then a correction
    Y k = _mm256_mulhrs_epi16(_mm256_slli_epi16(x, 3), y_dup(1260));
    Y rest = y_sub(_mm256_slli_epi16(x, 10), _mm256_mullo_epi16(k, y_dup(Q)));
    k = y_add(k, _mm256_cmpgt_epi16(y_dup(-(Q / 2)), rest));
    return _mm256_and_si256(k, y_dup(1023));
}

INLINE Y round4(Y x, Y beta) {  // not yet reduced modulo 16
    Y t = y_add(y_add(_mm256_slli_epi16(x, 4), beta), y_dup(ROUND_OFFSET));
    return _mm256_srli_epi16(_mm256_mulhi_epu16(t, y_dup(20159)), 10);
}

// Four fields from each of four strings, "step" bytes apart
INLINE Y fields(const u8 *b, int step, Y spread, Y align, int bits) {
    u64 x[4];
    for (int m = 0; m < 4; m++) memcpy(x + m, b + m * step, 8);
    Y t = _mm256_shuffle_epi8(_mm256_setr_epi64x(x[0], x[1], x[2], x[3]), spread);
    return _mm256_srli_epi16(_mm256_mullo_epi16(t, align), 16 - bits);
}

static void unpack10(rows u, const u8 *ct) {
    for (int i = 0; i < 64; i++)
        u[i] = fields(ct + 5 * i, 320, PICK(0x0100, 0x0201, 0x0302, 0x0403), lanes4(64, 16, 4, 1), 10);
}

static void pack_rows(u8 *out, const rows x, int bits) {
    for (int i = 0; i < 64; i++)
        for (int m = 0; m < 4; m++) {
            const uint16_t *c = (const uint16_t *)&x[i] + 4 * m;
            u64 t = c[0] | (u64)c[1] << bits | (u64)c[2] << 2 * bits | (u64)c[3] << 3 * bits;
            memcpy(out + 32 * bits * m + bits * i / 2, &t, bits / 2);
        }
}

// The bits 4i to 4i+3 of the codeword, times 8, in lanes 0 to 3 and repeated
INLINE Y code_row(const u64 code[4], int i) {
    Y t = _mm256_mullo_epi16(y_dup(code[i / 16] >> i % 16 * 4), lanes4(8, 4, 2, 1));
    return _mm256_and_si256(t, y_dup(8));
}

// ---- Keys ------------------------------------------------------------------------------------

static void secret_rows(rows s, const u32 sd[8], u32 j, u32 part) {
    u8 b[512];
    key_stream(b, sd, j, part), noise_rows(s, b), y_ntt(s);
    for (int k = 0; k < 64; k++) s[k] = y_center(s[k]);
}

static void public_key(u8 ek[EK_BYTES], rows s, const u32 sd[8], u32 j) {
    rows e, t;
    secret_rows(s, sd, j, 0), secret_rows(e, sd, j, 1), apply(t, MAT_A, s);
    for (int k = 0; k < 64; k++) {
        Y x = y_mulc(y_add(t[k], e[k]), LAST[0][k], LAST[1][k]), y = _mm256_shuffle_epi32(x, 0xb1);
        t[k] = canonical(_mm256_blend_epi32(y_add(x, y), y_sub(y, x), 0xaa));
    }
    pack_rows(ek, t, 12);
}

API(wallet) *API(open)(const u8 dt[32], u32 g) {
    API(wallet) *w = malloc(sizeof *w);
    w->g = g, w->keys = aligned_alloc(64, g / KEYS * sizeof(group));
    w->order = aligned_alloc(64, 4 * g);
    memcpy(w->dt, dt, 32), kem_seed((u8 *)w->sd, dt);
    for (u32 j = 0; j < g; j++) {
        rows s;
        u8 ek[EK_BYTES];
        u32 h[8], lane = j % KEYS / 2, odd = j % 2, l = j % KEYS;
        group *G = w->keys + j / KEYS;
        public_key(ek, s, w->sd, j);
        keyed((u8 *)h, 32, P->k_ek, ek, EK_BYTES);
        for (int i = 0; i < 8; i++) ((u32 *)&G->h[odd][i])[lane] = h[i];
        for (int k = 0; k < 64; k++) {
            Y twice = y_center(y_add(s[k], s[k]));
            for (int p = 0; p < 8; p++) ((u32 *)&G->s[k][p][odd])[lane] = ((u32 *)&twice)[p];
        }
        // where the ranking leaves this key's score
        w->order[j - l + (l & 4 ? HALF : 0) + l / 8 * 4 + l % 4] = j;
    }
    return w;
}

void API(close)(API(wallet) *w) {
    explicit_bzero(w->keys, w->g / KEYS * sizeof(group));
    free(w->keys), free(w->order);
    explicit_bzero(w, sizeof *w), free(w);
}

void API(addr)(address *a, const API(wallet) *w, const u8 d[16]) {
    rows s;
    memcpy(a->d, d, 16), kem_tag(a->sg, (const u8 *)w->dt, d);
    public_key(a->ek, s, w->sd, kem_scope((const u8 *)w->sd, d, w->g));
}

// ---- Encryption ------------------------------------------------------------------------------

// From the coins: r and A^T r / 64 in the transform domain, and the rounded u
static void make_u(rows u, rows r, rows ar, const u8 coin[1024]) {
    rows e1;
    noise_rows(r, coin), noise_rows(e1, coin + 512), y_ntt(r);
    for (int k = 0; k < 64; k++) r[k] = y_center(r[k]);
    apply(ar, MAT_AT, r);
    memcpy(u, ar, sizeof(rows)), y_intt(u);
    for (int i = 0; i < 64; i++) u[i] = round10(canonical(y_add(y_add(u[i], e1[i]), ZU[i])));
}

// From t^T r in the transform domain: v before the pad, in lanes 0 to 3 and repeated
static void make_v(rows v, const u8 coin[COIN_BYTES], const u8 mu[32]) {
    u64 code[4];
    code_encode(code, mu), y_intt(v);
    for (int i = 0; i < 64; i++) {
        Y e2 = cbd(_mm256_srli_epi16(nibbles_high(coin + 1024, i), 12));
        Y beta = _mm256_srli_epi16(nibbles_high(coin + 1152, i), 12);
        Y x = canonical(y_add(y_add(_mm256_permute4x64_epi64(v[i], 0), e2), ZV[i]));
        v[i] = y_add(round4(x, beta), code_row(code, i));
    }
}

void API(enc)(u8 ct[CT_BYTES], const address *a, const u8 mu[32], const u8 ad[32]) {
    u8 h[32 + 32], in[144], coin[1536], pad[128], ek[EK_BYTES + 8] = {0};
    rows u, r, ar, v;
    keyed(h, 32, P->k_ek, a->ek, EK_BYTES), memcpy(ek, a->ek, EK_BYTES);
    coin_input(in, mu, ad, a->d, a->sg, h), coin_stream(coin, in);
    make_u(u, r, ar, coin), pack_rows(ct, u, 10);
    kem_nu(h + 32, P, ad, ct), keyed(pad, 128, P->k_pad, h, 64);
    for (int k = 0; k < 64; k++) {
        Y y = fields(ek + 6 * k, 384, PICK(0x0100, 0x0201, 0x0403, 0x0504), lanes4(16, 1, 16, 1), 12);
        Y z = _mm256_shuffle_epi32(y, 0xb1), e[4], d[4];
        Y t = y_mulc(_mm256_blend_epi32(y_add(y, z), y_sub(z, y), 0xaa), UNLAST[0][k], UNLAST[1][k]);
        expand(e, r[k], BY_R64, k);
        for (int c = 0; c < 4; c++) d[c] = _mm256_madd_epi16(t, e[c]);
        v[k] = one_poly(d);
    }
    make_v(v, coin, mu);
    for (int i = 0; i < 64; i++) {
        u32 two = 0;
        for (int c = 0; c < 4; c++) {
            u32 p = pad[32 * c + i / 2] >> i % 2 * 4;
            two |= ((((uint16_t *)&v[i])[c] + p) & 15) << 4 * c;
        }
        ct[U_BYTES + 2 * i] = two, ct[U_BYTES + 2 * i + 1] = two >> 8;
    }
    kem_mask(ct + U_BYTES + V_BYTES, P, mu, ad, a->d);
}

void API(fill)(u8 ct[CT_BYTES], const u8 seed[32]) {
    u8 coin[1536];
    u32 block[16] = {0}, key[8];
    rows u, r, ar;
    memcpy(block, seed, 32), memcpy(key, P->k_fill, 32);
    for (int i = 0; i < 3; i++) stream8(coin + 512 * i, key, block, 32, ONE_BLOCK, 8 * i);
    make_u(u, r, ar, coin), pack_rows(ct, u, 10);
    memcpy(ct + U_BYTES, coin + 1024, V_BYTES + X_BYTES);
}

// ---- Decryption ------------------------------------------------------------------------------

typedef struct {
    rows u;              // the ciphertext's rounded u
    Y e[64][4];          // its expanded transform
    u32 nu[8], v[64], z[64];  // v << 12 | 0xfff and twice the dither at every fourth place, doubled
    V score[MAX_KEYS / HALF];
} cell;

static void prepare(cell *c, const u8 *ct, const u8 ad[32]) {
    rows x;
    unpack10(c->u, ct), kem_nu((u8 *)c->nu, P, ad, ct);
    for (int i = 0; i < 64; i++) {
        x[i] = y_sub(_mm256_mulhrs_epi16(_mm256_slli_epi16(c->u[i], 5), y_dup(Q)), ZU[i]);
        c->v[i] = ((ct[U_BYTES + 2 * i] & 15) << 12 | 0xfff) * 0x10001u;
        c->z[i] = (uint16_t)centered(2 * P->zv[4 * i]) * 0x10001u;
    }
    y_ntt(x);
    for (int k = 0; k < 64; k++) expand(c->e[k], x[k], BY_R64, k);
}

// The scored distance at coefficient 4i, with the pad's nibble in the top bits of each lane
INLINE V distance(const cell *c, V twice_y, V pad, int i) {
    V k = S(and)(N(sub)(N(dup32)(c->v[i]), pad), N(dup)(0x7000));
    V w = I(mulhrs_epi16)(k, N(dup)(Q));
    return N(center)(N(sub)(N(add)(twice_y, N(dup32)(c->z[i])), w));
}

INLINE void score_group(cell *c, V y[64], const group *G, V out[2]) {
    V m[16], pad[2][8], low = N(dup)(0), high = low;
    u32 key[8];
    memcpy(key, P->k_pad, 32);
    for (int i = 0; i < 8; i++) m[8 + i] = N(dup32)(c->nu[i]);
    for (int odd = 0; odd < 2; odd++) {
        for (int i = 0; i < 8; i++) m[i] = G->h[odd][i];
        N(blake3)(pad[odd], 8, key, m, N(dup)(0), 64, ONE_BLOCK);
    }
    N(intt)(y);
    for (int w = 0; w < 8; w++) {
        V a = N(lows)(pad[0][w], pad[1][w]), b = N(highs)(pad[0][w], pad[1][w]);
#pragma GCC unroll 4
        for (int n = 0; n < 4; n++) {
            V d0 = distance(c, y[8 * w + n], I(slli_epi16)(a, 12 - 4 * n), 8 * w + n);
            V d1 = distance(c, y[8 * w + 4 + n], I(slli_epi16)(b, 12 - 4 * n), 8 * w + 4 + n);
            V lo = I(unpacklo_epi16)(d0, d1), hi = I(unpackhi_epi16)(d0, d1);
            low = MAC(low, lo, lo), high = MAC(high, hi, hi);
        }
    }
    out[0] = low, out[1] = high;
}

// The first ranking. The cells of a batch share each read of the table.
INLINE void rank(cell *c, const API(wallet) *w, const int n) {
    V y[BATCH][64];
    for (u32 g = 0; g < w->g / KEYS; g++) {
        const group *G = w->keys + g;
        for (int k = 0; k < 64; k++) {
            V even[BATCH], odd[BATCH];
#pragma GCC unroll 4
            for (int b = 0; b < n; b++) even[b] = odd[b] = N(dup)(0);
#pragma GCC unroll 8
            for (int p = 0; p < 8; p++)
#pragma GCC unroll 4
                for (int b = 0; b < n; b++) {
                    V pair = N(dup32)(((const u32 *)&c[b].e[k][0])[p]);
                    even[b] = MAC(even[b], G->s[k][p][0], pair);
                    odd[b] = MAC(odd[b], G->s[k][p][1], pair);
                }
#pragma GCC unroll 4
            for (int b = 0; b < n; b++) y[b][k] = N(reduce)(even[b], odd[b]);
        }
        for (int b = 0; b < n; b++) score_group(c + b, y[b], G, c[b].score + 2 * g);
    }
}
static void rank_one(cell *c, const API(wallet) *w) { rank(c, w, 1); }
static void rank_batch(cell *c, const API(wallet) *w) { rank(c, w, BATCH); }

static u32 below(u32 a, u32 b) { return -(u32)(((u64)a - b) >> 63); }
static u32 pick(u32 mask, u32 a, u32 b) { return b ^ (mask & (a ^ b)); }
static u32 least_lane(V x) {
    u32 t[HALF], m;
    memcpy(t, &x, sizeof t), m = t[0];
    for (int i = 1; i < HALF; i++) m = pick(below(t[i], m), t[i], m);
    return m;
}

// Takes out the key with the least score, the lowest index among equals, and reads its digest
static u32 take_least(cell *c, const API(wallet) *w, u32 *score, u32 h[8]) {
    const V *order = (const V *)w->order, top = N(dup32)(0x7fffffff);
    u32 n = w->g / HALF;
    V least = top, index = top, acc[8];
    for (u32 i = 0; i < n; i++) least = I(min_epi32)(least, c->score[i]);
    *score = least_lane(least), least = N(dup32)(*score);
    for (u32 i = 0; i < n; i++)
        index = I(min_epi32)(index, S(or)(order[i], S(andnot)(EQ32(c->score[i], least), top)));
    u32 j = least_lane(index);
    index = N(dup32)(j);
    for (u32 i = 0; i < n; i++)
        c->score[i] = S(or)(c->score[i], S(and)(EQ32(order[i], index), top));
    for (int i = 0; i < 8; i++) acc[i] = N(dup)(0);
    u32 first[HALF];
    for (int l = 0; l < HALF; l++) first[l] = 2 * l;
    V at;
    memcpy(&at, first, sizeof at);
    for (u32 g = 0; g < w->g / KEYS; g++, at = I(add_epi32)(at, N(dup32)(KEYS)))
        for (int odd = 0; odd < 2; odd++) {
            V hit = EQ32(I(add_epi32)(at, N(dup32)(odd)), index);
            for (int i = 0; i < 8; i++) acc[i] = S(or)(acc[i], S(and)(hit, w->keys[g].h[odd][i]));
        }
    for (int i = 0; i < 8; i++) {
        u32 t[HALF];
        memcpy(t, acc + i, sizeof t), h[i] = 0;
        for (int l = 0; l < HALF; l++) h[i] |= t[l];
    }
    return j;
}

// The second ranking, decoding and the re-encryption
static void finish(opened *o, trace *t, cell *c, const API(wallet) *w, const u8 *ct, const u8 ad[32]) {
    rows s[4], y, kv, e, u, r, ar, v;
    u32 h[4][8], key[8], sums[8], signs[64];
    Y m[16], pad[16], total = y_dup(0);
    for (int f = 0; f < 4; f++) {
        t->finalist[f] = take_least(c, w, t->score64 + f, h[f]);
        secret_rows(s[f], w->sd, t->finalist[f], 0);
    }
    for (int k = 0; k < 64; k++) {  // lane 4f+a: coefficient 4i+a under finalist f
        Y d[4][4];
        for (int f = 0; f < 4; f++)
            for (int a = 0; a < 4; a++) d[f][a] = _mm256_madd_epi16(s[f][k], c->e[k][a]);
        y[k] = y_reduce(join(sums4(d[0][0], d[0][2], d[1][0], d[1][2]), sums4(d[2][0], d[2][2], d[3][0], d[3][2])),
                        join(sums4(d[0][1], d[0][3], d[1][1], d[1][3]), sums4(d[2][1], d[2][3], d[3][1], d[3][3])));
    }
    y_intt(y);
    for (int i = 0; i < 8; i++) {
        m[i] = _mm256_setr_epi32(h[0][i], h[0][i], h[1][i], h[1][i], h[2][i], h[2][i], h[3][i], h[3][i]);
        m[8 + i] = y_dup32(c->nu[i]);
    }
    memcpy(key, P->k_pad, 32);
    y_blake3(pad, 16, key, m, _mm256_setr_epi32(0, 1, 0, 1, 0, 1, 0, 1), 64, ONE_BLOCK);
    for (int i = 0; i < 64; i++) {
        Y p = i & 4 ? y_highs(pad[i / 8], pad[i / 8 + 8]) : y_lows(pad[i / 8], pad[i / 8 + 8]);
        Y k = _mm256_or_si256(nibbles_high(ct + U_BYTES, i), y_dup(0xfff));
        k = y_sub(k, _mm256_mullo_epi16(p, y_dup(4096 >> i % 4 * 4)));
        kv[i] = _mm256_srli_epi16(k, 12);
        Y x = y_center(y_add(y[i], ZV[i]));
        Y w8 = _mm256_mulhrs_epi16(_mm256_and_si256(k, y_dup(0x7000)), y_dup(Q));
        Y w16 = _mm256_mulhrs_epi16(_mm256_slli_epi16(kv[i], 11), y_dup(Q));
        Y far = y_center(y_sub(y_add(x, x), w8)), off = y_center(y_sub(x, w16));
        total = _mm256_add_epi32(total, _mm256_madd_epi16(far, far));
        signs[i] = _mm256_movemask_epi8(_mm256_cmpgt_epi16(_mm256_abs_epi16(off), y_dup(BIT_THRESHOLD)));
    }
    memcpy(sums, &total, 32);
    u32 best = 0, least = ~0u, j = 0, chosen[4], hj[8] = {0};
    for (u32 f = 0; f < 4; f++) {
        t->score256[f] = sums[2 * f] + sums[2 * f + 1];
        u32 better = below(t->score256[f], least);
        best = pick(better, f, best), least = pick(better, t->score256[f], least);
    }
    for (u32 f = 0; f < 4; f++) {
        chosen[f] = below(f ^ best, 1), j |= chosen[f] & t->finalist[f];
        for (int i = 0; i < 8; i++) hj[i] |= chosen[f] & h[f][i];
    }
    t->best = best;

    u64 bits[4] = {0};
    for (int i = 0; i < 64; i++) {
        u32 x = 0;
        for (int f = 0; f < 4; f++) x |= chosen[f] & signs[i] >> 8 * f;
        x &= 0x55, x = (x | x >> 1) & 0x33, x = (x | x >> 2) & 15;
        bits[i / 16] |= (u64)x << i % 16 * 4;
    }
    u8 d[16], sg[32], in[144], coin[1536];
    code_decode(t->mu, bits), kem_mask(d, P, t->mu, ad, ct + U_BYTES + V_BYTES);
    kem_tag(sg, (const u8 *)w->dt, d), coin_input(in, t->mu, ad, d, sg, (const u8 *)hj);
    coin_stream(coin, in), make_u(u, r, ar, coin), secret_rows(e, w->sd, j, 1);

    // t^T r = s^T (A^T r) + e^T r, so the public key is not needed
    for (int k = 0; k < 64; k++) {
        Y sj = y_dup(0), a[4], b[4], sum[4];
        for (int f = 0; f < 4; f++) sj = _mm256_or_si256(sj, _mm256_and_si256(s[f][k], y_dup32(chosen[f])));
        expand(a, ar[k], BY_R, k), expand(b, r[k], BY_R64, k);
        for (int i = 0; i < 4; i++)
            sum[i] = _mm256_add_epi32(_mm256_madd_epi16(sj, a[i]), _mm256_madd_epi16(e[k], b[i]));
        v[k] = one_poly(sum);
    }
    make_v(v, coin, t->mu);
    Y du = y_dup(0), dv = du;
    for (int i = 0; i < 64; i++) {
        du = _mm256_or_si256(du, _mm256_xor_si256(u[i], c->u[i]));
        dv = _mm256_or_si256(dv, y_sub(v[i], kv[i]));
    }
    Y mine = _mm256_setr_epi32(chosen[0], chosen[0], chosen[1], chosen[1], chosen[2], chosen[2], chosen[3], chosen[3]);
    dv = _mm256_and_si256(_mm256_and_si256(dv, mine), y_dup(15));
    u32 same_u = _mm256_testz_si256(du, du), same_v = _mm256_testz_si256(dv, dv);
    u32 in_scope = below(kem_scope((const u8 *)w->sd, d, w->g) ^ j, 1);
    u32 ok = -(same_u & same_v) & in_scope;
    o->ok = ok & 1;
    for (int i = 0; i < 16; i++) o->d[i] = d[i] & ok;
    for (int i = 0; i < 32; i++) o->mu[i] = t->mu[i] & ok;
}

void API(dec)(opened *o, trace *t, const API(wallet) *w, const u8 *ct, const u8 *ad, size_t n) {
    static _Thread_local cell c[BATCH];
    trace own;
    for (size_t i = 0; i < n;) {
        int b = n - i >= BATCH ? BATCH : 1;
        for (int k = 0; k < b; k++) prepare(c + k, ct + (i + k) * CT_BYTES, ad + (i + k) * 32);
        b == 1 ? rank_one(c, w) : rank_batch(c, w);
        for (int k = 0; k < b; k++, i++)
            finish(o + i, t ? t + i : &own, c + k, w, ct + i * CT_BYTES, ad + i * 32);
    }
}

// For the tests: both roundings of one residue
void API(roundings)(int x, int beta, int *r10, int *r4) {
    *r10 = _mm256_extract_epi16(round10(y_dup(x)), 0);
    *r4 = _mm256_extract_epi16(round4(y_dup(x), y_dup(beta)), 0) & 15;
}
