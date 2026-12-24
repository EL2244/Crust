// The eight-sample set D87, as d87.txt defines it. d87_tables.h, made by d87.sh, holds the sampler tables and that text.
// A List has seven ring elements in lanes 0 to 6 of 256 vectors, so that one transform serves all of them.
// No branch, address or loop bound depends on a secret or decoded value, and there is no division.
#include "cshake.h"
#include "d87_tables.h"
#include <immintrin.h>
#define N 256
#define Q 8380417
#define QINV 58728449u // 1/q mod 2^32
#define BK 11
#define BU 10
#define BV 4
#define LEN (7 * N)
#define EK (LEN * BK / 8)
#define CU (LEN * BU / 8)
#define CT (CU + N * BV / 8 + 16)
#define NG (18 * LEN) // Gaussian values per address
typedef i32 V __attribute__((vector_size(32)));
typedef u32 UV __attribute__((vector_size(32)));
typedef i64 W __attribute__((vector_size(32)));
typedef V List[N];
typedef struct { u8 dt[32], sd[32]; List s, e0; } Key;  // s and e0 transformed, times 2^32, lane 7 zero
typedef struct { i32 v[844 * 17 + 8]; } Table;          // the digits of X: A by slot, then Tb
static struct { u8 id[32], tab[32]; Oracle S, X, E, G, H, M, Fkem, Fsg; i32 zeta[N]; List T; } P; // T has Tu in lanes 0 to 6 and Tv in lane 7

// ---- arithmetic modulo q
// the 64-bit products of the even lanes, signed and unsigned
#if defined __AVX2__
static inline W mul_even(V a, V b) { return (W)_mm256_mul_epi32((__m256i)a, (__m256i)b); }
static inline u64x4 umul(u64x4 a, u64x4 b) { return (u64x4)_mm256_mul_epu32((__m256i)a, (__m256i)b); }
#elif defined __SSE4_1__
typedef union { V v; W w; u64x4 u; __m128i h[2]; } Halves;
static inline W mul_even(V a, V b) { Halves x = {a}, y = {b}; for (int i = 0; i < 2; i++) x.h[i] = _mm_mul_epi32(x.h[i], y.h[i]); return x.w; }
static inline u64x4 umul(u64x4 a, u64x4 b) { Halves x = {.u = a}, y = {.u = b}; for (int i = 0; i < 2; i++) x.h[i] = _mm_mul_epu32(x.h[i], y.h[i]); return x.u; }
#else
static inline W mul_even(V a, V b) { W r; for (int i = 0; i < 4; i++) r[i] = (i64)a[2 * i] * b[2 * i]; return r; }
static inline u64x4 umul(u64x4 a, u64x4 b) { return (a & 0xffffffff) * (b & 0xffffffff); }
#endif
static inline V odd(V a) { return (V)((u64x4)a >> 32); }
static inline W mul_odd(V a, V b) { return mul_even(odd(a), odd(b)); }
static inline V all(i32 x) { return (V){0} + x; }
// Montgomery reduction (FIPS 204, Algorithm 49): the high half of each lane becomes t / 2^32 mod q, in (-q, q), for |t| < 2^31 q
static inline W redc(W t) { return t - mul_even((V)mul_even((V)t, all(QINV)), all(Q)); }
static inline V join(W even, W oddw) { return odd((V)redc(even)) | ((V)redc(oddw) & (V){0, -1, 0, -1, 0, -1, 0, -1}); }
static inline V mul(V a, V b) { return join(mul_even(a, b), mul_odd(a, b)); }
static inline V center(V x) { return x - ((x + (1 << 22)) >> 23) * Q; } // |result| < 0.76 q; Barrett reduction with factor 1, the formula of the CRYSTALS-Dilithium authors
static inline V canon(V x) { x = center(x); return x + (x >> 31 & Q); } // [0, q)
static inline V load(const i32 *p) { V x; memcpy(&x, p, 32); return x; }

static void ntt(V *a) { // FIPS 204, Algorithm 41. |input| < q, |output| < q; slot p is the value at 1753^(2 rev(p) + 1)
    for (int len = 128, k = 1; len; len >>= 1)
        for (int s = 0; s < N; s += 2 * len) {
            V z = all(P.zeta[k++]);
            for (int j = s; j < s + len; j++) { V t = mul(a[j + len], z); a[j + len] = a[j] - t; a[j] += t; }
        }
    for (int j = 0; j < N; j++) a[j] = center(a[j]);
}
static void intt(V *a) { // Algorithm 42. |input| < q, so that eight doublings stay below 2^31; |output| < q
    for (int len = 1, k = N - 1; len < N; len <<= 1)
        for (int s = 0; s < N; s += 2 * len) {
            V z = all(-P.zeta[k--]);
            for (int j = s; j < s + len; j++) { V t = a[j]; a[j] = t + a[j + len]; a[j + len] = mul(t - a[j + len], z); }
        }
    for (int j = 0; j < N; j++) a[j] = mul(a[j], all(1 << 24)); // 2^32 / 256
}
static void to_list(V *a, const i32 *v) { for (int p = 0; p < N; p++) a[p] = load(v + 7 * p); } // lane 7 is left over
static void from_list(i32 *v, const V *a) { for (int p = 0; p < N; p++) memcpy(v + 7 * p, a + p, 32); }

// floor((2^B y + j) / q) for y in [0, q), with B given by lane: the quotient by 2^23 is at most three short
static inline V cp(V B, V y, V j) {
    V u = y >> (23 - B), r = (V)(((UV)y << (UV)B) + (UV)j - (UV)u * Q); // the remainder, modulo 2^32
    return u - (r >= Q) - (r >= 2 * Q) - (r >= 3 * Q);
}
// floor((2u + 1) q / 2^(B+1)), from q = 2^23 - 8191
static inline V dp(V B, V u) { u = 2 * u + 1; return (u << (22 - B)) + (-8191 * u >> (B + 1)); }

// ---- bytes to values
static inline void unpack(i32 *a, const u8 *b, int B, int n) { // reads up to three bytes past the end
    for (int i = 0; i < n; i++) { u32 w; memcpy(&w, b + (i * B >> 3), 4); a[i] = w >> (i * B & 7) & ((1 << B) - 1); }
}
static inline void pack(u8 *b, const i32 *a, int B, int n) {
    for (int i = 0; i < n; i += 8, b += B) { unsigned __int128 w = 0; for (int j = 0; j < 8; j++) w |= (unsigned __int128)a[i + j] << j * B; memcpy(b, &w, B); }
}
// The m leading digits in base B of n blocks of 512 bits, read as fractions. Digit d of block b goes to o[n d + b].
static inline void digits(i32 *restrict o, const u32 *restrict w, int n, u32 B, int m) {
    for (int b = 0; b < n; b += 8) {
        int k = n - b < 8 ? n - b : 8; u64x4 lo[16], hi[16], base = (u64x4){0} + B;
        for (int l = 0; l < 16; l++) { u64x4 x = {0}; memcpy(&x, w + n * l + b, 4 * k); lo[l] = x; hi[l] = x >> 32; }
        for (int d = 0; d < m; d++) {
            u64x4 c0 = {0}, c1 = {0};
            for (int l = 0; l < 16; l++) { // the next product reads only the low halves of lo and hi
                lo[l] = c0 += umul(lo[l], base); hi[l] = c1 += umul(hi[l], base); c0 >>= 32; c1 >>= 32;
            }
            c0 |= c1 << 32; memcpy(o + n * d + b, &c0, 4 * k);
        }
    }
}
static void uniform5(i32 *o, const u32 *w, int n) { // 168 n values in [-2, 2], twelve at a time from digits in base 5^12
    i32 t[14 * 23]; digits(t, w, n, 244140625, 14);
    for (int d = 0; d < 14; d++) for (int i = 11; i >= 0; i--) for (int b = 0; b < n; b++) {
        u32 x = t[n * d + b], y = (u64)x * 0xcccccccd >> 34; o[n * (12 * d + i) + b] = x - 5 * y - 2; t[n * d + b] = y;
    }
}
static void sample(i32 *restrict e, const u32 *restrict x) { // Smp: NG values from NG + 96 words
    static _Thread_local u8 m[NG]; u64 y[48]; i64 f[16] = {0}; u8 count[32] = {0}, before = 0;
    memcpy(y, x + NG, sizeof y);
    for (int j = 0; j < N2; j++) for (int i = 0; i < JJ; i++) { // the pool: a chain of borrows gives -1 if Y < C2[j]
        i64 t = (i64)(y[32 + i] >> 1) - C2[j][2]; t = (i64)(y[16 + i] >> 1) - C2[j][1] + (t >> 63); t = (i64)(y[i] >> 1) - C2[j][0] + (t >> 63);
        f[i] += 1 + (t >> 63);
    }
    for (int b = 0; b < NG; b += 64) {
        i32 c[64], z[64];
        for (int i = 0; i < 64; i++) z[i] = x[b + i] >> 1, c[i] = N1;
        for (int j = 0; j < N1; j++) for (int i = 0; i < 64; i++) c[i] -= C1[j] > z[i];
        for (int i = 0; i < 64; i++) m[b + i] = c[i];
    }
    for (int b = 0; b < NG; b += 32) for (int i = 0; i < 32; i++) { u8 c = count[i] + (m[b + i] == N1); count[i] = c - (c > JJ); }
    for (int i = 0; i < 32; i++) { u8 c = count[i]; count[i] = before; i32 s = before + c - JJ; before = JJ + (s & s >> 31); }
    for (int b = 0; b < NG; b += 32) {
        u8 r[32], esc[32];
        for (int i = 0; i < 32; i++) r[i] = m[b + i], esc[i] = -(r[i] == N1);
        for (int j = 0; j < JJ; j++) { u8 d = f[j] ^ N1; for (int i = 0; i < 32; i++) r[i] ^= d & esc[i] & -(count[i] == j); }
        for (int i = 0; i < 32; i++) { u8 c = count[i] - esc[i]; count[i] = c - (c > JJ); i32 s = -(x[b + i] & 1); e[b + i] = (r[i] ^ s) - s; }
    }
}

// ---- the Reed-Muller code
static void encode(i32 *w, const u8 *mu) {
    for (int i = 0; i < 4; i++) w[i] = mu[0] & 1;
    for (int n = 4, p = 1; n < N; n *= 2) {
        i32 parity = 0;
        for (int i = 0; i < n - 1; i++, p++) parity ^= w[n + i] = mu[p >> 3] >> (p & 7) & 1;
        w[2 * n - 1] = parity;
        for (int i = 0; i < n; i++) w[i] ^= w[n + i];
    }
}
static void decode(u8 *mu, const i32 *in) { // |in| <= q; the level of length n is l[n .. 2n)
    i32 l[2 * N], w[N], bit[N + 1] = {0}; memcpy(l + N, in, 4 * N);
    for (int n = N / 2; n >= 4; n /= 2) for (int i = 0; i < n; i++) {
        i32 y = l[2 * n + i], z = l[3 * n + i], sy = y >> 31, sz = z >> 31, a = (y ^ sy) - sy, b = (z ^ sz) - sz, s = sy ^ sz;
        a = b + ((a - b) & (a - b) >> 31); l[n + i] = (a ^ s) - s;
    }
    w[0] = w[1] = w[2] = w[3] = bit[0] = -((l[4] + l[5] + l[6] + l[7]) >> 31);
    for (int n = 4, p = 1; n < N; p += n - 1, n *= 2) {
        i32 parity = 0, least = 0x7fffffff, *g = bit + p;
        for (int i = 0; i < n; i++) { // |y| <= 2q < 2^24, so |y| and i share a word
            i32 y = l[3 * n + i] + ((l[2 * n + i] ^ -w[i]) + w[i]), s = y >> 31, k = ((y ^ s) - s) << 7 | i;
            g[i] = -s; parity ^= s; least = k + ((least - k) & (least - k) >> 31);
        }
        for (int i = 0; i < n; i++) { g[i] ^= parity & (u32)((i ^ (least & 127)) - 1) >> 31; w[n + i] = g[i]; w[i] ^= g[i]; }
    }
    bit[247] = 0;
    for (int i = 0; i < 32; i++) { u8 t = 0; for (int j = 0; j < 8; j++) t |= bit[8 * i + j] << j; mu[i] = t; }
}

// ---- the KEM. A name is d (16 bytes) and then sg (32 bytes).
static void d87_init(void) {
    u8 b[1 + 32 + sizeof TEXT + sizeof C1 + sizeof C2]; Oracle o = oracle("pq shielded test/H/dk.tab", 0);
    memcpy(b, C1, sizeof C1); memcpy(b + sizeof C1, C2, sizeof C2); xof(&o, P.tab, 32, b, sizeof C1 + sizeof C2);
    b[0] = 0x37; memcpy(b + 1, P.tab, 32); memcpy(b + 33, TEXT, sizeof TEXT); o = oracle("pq shielded test/H/dk.id", 0); xof(&o, P.id, 32, b, 33 + sizeof TEXT);
#define K(tag) oracle("pq shielded test/K/" tag "/", P.id)
    P.S = K("S"); P.X = K("X"); P.E = K("E"); P.G = K("Gc"); P.H = K("Hb"); P.M = K("M"); o = K("T");
    P.Fkem = oracle("pq shielded test/F/kem", 0); P.Fsg = oracle("pq shielded test/F/sg", 0);
    i64 z = (1ll << 32) % Q;
    for (int i = 0; i < N; i++, z = z * 1753 % Q) { int r = 0; for (int j = 0; j < 8; j++) r |= (i >> j & 1) << (7 - j); P.zeta[r] = z; }
    u32 w[121 * 16]; i32 t[121 * 17]; xof(&o, w, sizeof w, "", 0); digits(t, w, 121, Q, 17);
    to_list(P.T, t); for (int p = 0; p < N; p++) P.T[p][7] = t[LEN + p];
}
static void d87_expand(Key *k) { // the lattice key from k->sd
    u32 w[22 * 16]; i32 v[22 * 168]; V scale = all(2365951) & (V){-1, -1, -1, -1, -1, -1, -1, 0}; // 2^64 mod q
    xof4_interleaved(&P.S, w, sizeof w, k->sd, 32); uniform5(v, w, 22);
    to_list(k->s, v); to_list(k->e0, v + LEN); ntt(k->s); ntt(k->e0);
    for (int p = 0; p < N; p++) k->s[p] = mul(k->s[p], scale), k->e0[p] = mul(k->e0[p], scale);
}
static void d87_key(Key *k, const u8 *dt) {
    u8 t[64]; memcpy(k->dt, dt, 32); memcpy(t, dt, 32); memcpy(t + 32, P.id, 32); xof(&P.Fkem, k->sd, 32, t, 64); d87_expand(k);
}
static void d87_tag(u8 *name, const Key *k) {
    u8 t[80]; memcpy(t, k->dt, 32); memcpy(t + 32, P.id, 32); memcpy(t + 64, name, 16); xof(&P.Fsg, name + 16, 32, t, 80);
}
static void d87_table(Table *x, const u8 *name) {
    static _Thread_local u32 w[844 * 16]; xof4_interleaved(&P.X, w, sizeof w, name, 48); digits(x->v, w, 844, Q, 17);
}
static inline W sum4(W a, W b, W c, W d) { // the sums of the lanes of a, b, c and d
    W s = __builtin_shuffle(a, b, (W){0, 4, 2, 6}) + __builtin_shuffle(a, b, (W){1, 5, 3, 7});
    W t = __builtin_shuffle(c, d, (W){0, 4, 2, 6}) + __builtin_shuffle(c, d, (W){1, 5, 3, 7});
    return __builtin_shuffle(s, t, (W){0, 1, 4, 5}) + __builtin_shuffle(s, t, (W){2, 3, 6, 7});
}
static void unrounded(V *y, i32 *jb, const Key *k, const Table *x, const u8 *name) { // y = As + f
    static _Thread_local u32 w[NG + 96 + EK / 4 + 1]; static _Thread_local i32 g[NG + 1]; static _Thread_local List L[14]; u8 t[80];
    memcpy(t, k->sd, 32); memcpy(t + 32, name, 48); xof4_interleaved(&P.E, w, sizeof w - 4, t, 80);
    sample(g, w); unpack(jb, (u8 *)(w + NG + 96), BK, LEN);
    for (int i = 0; i < 14; i++) to_list(L[i], g + i * LEN), ntt(L[i]);
    for (int p = 0; p < N; p++) {
        W r[8] = {0};
        for (int i = 0; i < 7; i++) {
            V a = load(x->v + 49 * p + 7 * i) - L[2 * i + 1][p], b = L[2 * i][p];
            r[i] = mul_even(a, k->s[p]) + mul_odd(a, k->s[p]) + mul_even(b, k->e0[p]) + mul_odd(b, k->e0[p]);
        }
        y[p] = join(sum4(r[0], r[2], r[4], r[6]), sum4(r[1], r[3], r[5], r[7]));
    }
    intt(y);
    for (int p = 0; p < N; p++) { const i32 *e = g + 14 * LEN + 7 * p; y[p] += load(e) + 6 * load(e + LEN) + 15 * load(e + 2 * LEN) + 90 * load(e + 3 * LEN); }
}
static void d87_addr(u8 *ek, const Key *k, const Table *x, const u8 *name) {
    List y; i32 j[LEN + 1]; j[LEN] = 0; unrounded(y, j, k, x, name);
    for (int p = 0; p < N; p++) y[p] = cp(all(BK), canon(y[p] + load(x->v + 49 * N + 7 * p)), load(j + 7 * p));
    from_list(j, y); pack(ek, j, BK, LEN);
}
static void mask(u8 *out, const u8 *in, const u8 *mu, const u8 *ad) {
    u8 t[64], m[16]; memcpy(t, mu, 32); memcpy(t + 32, ad, 32); xof(&P.M, m, 16, t, 64);
    for (int i = 0; i < 16; i++) out[i] = in[i] ^ m[i];
}
static void encrypt(u8 *c, const Table *x, const u8 *name, const u8 *ek, const u8 *mu, const u8 *ad) { // u and v
    u8 t[144], e[EK + 4] = {0}; u32 g[3840 / 4 + 1] = {0}; i32 v[23 * 168], j[LEN + N], w[N]; List r, b, y; V B = {BU, BU, BU, BU, BU, BU, BU, BV};
    memcpy(t, mu, 32); memcpy(t + 32, ad, 32); memcpy(t + 64, name, 48); xof(&P.H, t + 112, 32, ek, EK);
    xof4_interleaved(&P.G, g, 3840, t, 144); uniform5(v, g, 23);
    memcpy(e, ek, EK); unpack(j, e, BK, LEN);
    for (int p = 0; p < N; p++) b[p] = dp(all(BK), load(j + 7 * p) & ((1 << BK) - 1)) - load(x->v + 49 * N + 7 * p);
    to_list(r, v); ntt(r); ntt(b);
    for (int p = 0; p < N; p++) { // lane 7 of each row of A takes the lifted address, so that lane 7 of the result is v
        W even = {0}, oddw = {0}; V s = mul(r[p], all(2365951));
        for (int i = 0; i < 7; i++) { V a = load(x->v + 49 * p + 7 * i); a[7] = b[p][i]; even += mul_even(a, all(s[i])); oddw += mul_odd(a, all(s[i])); }
        y[p] = join(even, oddw);
    }
    intt(y);
    unpack(j, (u8 *)g + 23 * 64, BU, LEN); unpack(j + LEN, (u8 *)g + 23 * 64 + CU, BV, N); encode(w, mu);
    for (int p = 0; p < N; p++) {
        V e1 = load(v + LEN + 7 * p), jj = load(j + 7 * p); e1[7] = v[2 * LEN + p]; jj[7] = j[LEN + p];
        y[p] = cp(B, canon(y[p] + e1 + P.T[p]), jj); w[p] = y[p][7] ^ w[p] << (BV - 1);
    }
    from_list(j, y); pack(c, j, BU, LEN); pack(c + CU, w, BV, N);
}
static int d87_enc(u8 *c, const u8 *name, const u8 *ek, const u8 *mu, const u8 *ad) { // 0 if mu is refused
    static _Thread_local Table x; if (mu[30] >> 7 | mu[31]) return 0;
    d87_table(&x, name); encrypt(c, &x, name, ek, mu, ad); mask(c + CT - 16, name, mu, ad); return 1;
}
static void phase(i32 *z, const Key *k, const u8 *c) { // centered
    i32 j[LEN + N]; List u; unpack(j, c, BU, LEN); unpack(j + LEN, c + CU, BV, N);
    for (int p = 0; p < N; p++) u[p] = dp(all(BU), load(j + 7 * p)) - P.T[p];
    ntt(u); for (int p = 0; p < N; p++) u[p] = mul(u[p], k->s[p]);
    intt(u);
    for (int p = 0; p < N; p++) z[p] = u[p][0] + u[p][1] + u[p][2] + u[p][3] + u[p][4] + u[p][5] + u[p][6] + P.T[p][7];
    for (int p = 0; p < N; p += 8) { V y = canon(dp(all(BV), load(j + LEN + p)) - load(z + p)); y -= (Q / 2 - y) >> 31 & Q; memcpy(z + p, &y, 32); }
}
// Dec before its outputs are masked. With tag = 0 the caller's sg in name + 16 is used, as the test vectors do.
static int trial(u8 *name, u8 *mu, const Key *k, const u8 *c, const u8 *ad, int tag) {
    static _Thread_local Table x; i32 z[N]; u8 ek[EK], c2[CT], diff = 0;
    phase(z, k, c); for (int i = 0; i < N; i++) { i32 s = z[i] >> 31; z[i] = Q - 4 * ((z[i] ^ s) - s); }
    decode(mu, z); mask(name, c + CT - 16, mu, ad); if (tag) d87_tag(name, k);
    d87_table(&x, name); d87_addr(ek, k, &x, name); encrypt(c2, &x, name, ek, mu, ad);
    for (int i = 0; i < CT - 16; i++) diff |= c[i] ^ c2[i];
    return (u32)(diff - 1) >> 31;
}
static int d87_dec(u8 *d, u8 *mu, const Key *k, const u8 *c, const u8 *ad) {
    u8 name[48]; int ok = trial(name, mu, k, c, ad, 1); u8 m = -ok;
    __asm__("" : "+r"(m));
    for (int i = 0; i < 16; i++) d[i] = name[i] & m;
    for (int i = 0; i < 32; i++) mu[i] &= m;
    return ok;
}
