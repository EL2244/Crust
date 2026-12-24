// The instance rounds of one layer sumcheck (step 5) for AND gates, on random bits, over GF(2^128). Needs AVX-512, GFNI and VPCLMULQDQ.
// The sum is over instances e and gates x of eq(rho, e) w[x] a(e, x) b(e, x), with bits a and b.
// usage: layer_kernel [log2 of groups of 2,048 instances] [log2 of gates] [time]
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef __m512i V; typedef __m128i F;
#define X _mm512_xor_si512
#define X3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define CL _mm512_clmulepi64_epi128
#define GF(x, m) _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(m), 0)
static inline V red(V lo, V mid, V hi) {   // modulo x^128 + x^7 + x^2 + x + 1
    V p = _mm512_set1_epi64(0x87);
    mid = X3(mid, CL(hi, p, 0x01), _mm512_bsrli_epi128(lo, 8));        // weight 2^64
    hi = X(hi, _mm512_bsrli_epi128(mid, 8));                           // its low word has weight 2^128
    return X(_mm512_unpacklo_epi64(lo, mid), CL(hi, p, 0x00));
}
static inline V mul4(V a, V b) { return red(CL(a, b, 0x00), X(CL(a, b, 0x01), CL(a, b, 0x10)), CL(a, b, 0x11)); }
static F mul(F a, F b) { return _mm512_castsi512_si128(mul4(_mm512_zextsi128_si512(a), _mm512_zextsi128_si512(b))); }
static F add(F a, F b) { return _mm_xor_si128(a, b); }
static int same(F a, F b) { return !memcmp(&a, &b, 16); }
static F inv(F a) { F r = a; for (int i = 0; i < 126; i++) r = mul(mul(r, r), a); return mul(r, r); }
static uint64_t st = 1;
static uint64_t rnd(void) { st ^= st >> 12; st ^= st << 25; st ^= st >> 27; return st * 0x2545F4914F6CDD1DULL; }
static F rf(void) { uint64_t a = rnd(); return _mm_set_epi64x(a, rnd()); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static F one, zero;
static void eqtab(F *t, const F *r, int n) {   // r[0] goes with the top bit of the index
    t[0] = one;
    for (int i = 0; i < n; i++) for (int j = (1 << i) - 1; j >= 0; j--) { t[2 * j + 1] = mul(t[j], r[i]); t[2 * j] = add(t[j], t[2 * j + 1]); }
}
static void matrices(uint64_t *m, const F *w) {   // byte k of the sum of the w[j] that a byte selects is GF(byte, m[k])
    for (int k = 0; k < 16; k++) {
        uint64_t t = 0;
        for (int j = 0; j < 8; j++) t |= (uint64_t)((const uint8_t *)(w + j))[k] << 8 * (7 - j);
        m[k] = __builtin_bswap64(_mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x8040201008040201ULL), _mm_set1_epi64x(t), 0)));
    }
}
static F at(F p0, F p1, F p2, F r) { return add(add(p0, mul(r, add(p0, p1))), mul(p2, mul(r, add(r, one)))); }   // p2: leading coefficient

// A register holds 64 instances, one in each byte, and 8 gates, one in each bit. An instance is (low, high): low < 32 picks the register.
// Pass 1 takes the five low variables at 0, 1 and infinity, where the operands are still bits, and sums the weights of the products.
enum { O = 4 };
static void grid(int l, const V *a, const V *b, V *t, const uint64_t *m) {
    if (l == 0) {
        V p[O]; for (int o = 0; o < O; o++) p[o] = _mm512_and_si512(a[o], b[o]);
        for (int k = 0; k < 16; k++) t[k] = X3(X3(t[k], GF(p[0], m[k]), GF(p[1], m[16 + k])), GF(p[2], m[32 + k]), GF(p[3], m[48 + k]));
        return;
    }
    static const int p3[] = {16, 48, 144, 432, 1296};
    int h = O << (l - 1); V c[h], d[h];
    for (int i = 0; i < h; i++) c[i] = X(a[i], a[h + i]), d[i] = X(b[i], b[h + i]);
    grid(l - 1, a, b, t, m); grid(l - 1, a + h, b + h, t + p3[l - 1], m); grid(l - 1, c, d, t + 2 * p3[l - 1], m);
}
// Pass 2 binds the low variables: 8 gates of 2,048 instances become 8 rows of 64 elements. Element 4j+q of a row is byte 16q+j.
static void bind(const V *in, const uint64_t *m, F *out, size_t row) {
    V y[4][8];
    for (int q = 0; q < 4; q++) {
        V *x = y[q]; for (int i = 0; i < 8; i++) x[i] = in[(8 * q + i) * O];
        for (int s = 1; s < 8; s *= 2) for (int i = 0; i < 8; i++) if (!(i & s)) {
            V t = _mm512_ternarylogic_epi64(_mm512_srli_epi64(x[i], s), x[i + s], _mm512_set1_epi8(s == 1 ? 0x55 : s == 2 ? 0x33 : 0x0f), 0x28);
            x[i + s] = X(x[i + s], t); x[i] = X(x[i], _mm512_slli_epi64(t, s));
        }
    }
    for (int j = 0; j < 8; j++) {
        V p[16], t[16];
        for (int k = 0; k < 16; k++) p[k] = X(X3(GF(y[0][j], m[k]), GF(y[1][j], m[16 + k]), GF(y[2][j], m[32 + k])), GF(y[3][j], m[48 + k]));
        for (int r = 0; r < 2; r++) {
            for (int i = 0; i < 8; i++) t[2 * i] = _mm512_unpacklo_epi8(p[i], p[i + 8]), t[2 * i + 1] = _mm512_unpackhi_epi8(p[i], p[i + 8]);
            for (int i = 0; i < 8; i++) p[2 * i] = _mm512_unpacklo_epi8(t[i], t[i + 8]), p[2 * i + 1] = _mm512_unpackhi_epi8(t[i], t[i + 8]);
        }
        for (int k = 0; k < 16; k++) ((V *)(out + j * row))[k] = p[k];
    }
}
static inline void acc(V *s, V a, V b) { s[0] = X(s[0], CL(a, b, 0x00)); s[1] = X3(s[1], CL(a, b, 0x01), CL(a, b, 0x10)); s[2] = X(s[2], CL(a, b, 0x11)); }
static inline void pair(V *s, V a0, V a1, V u0, V u1) { acc(s, a1, u1); acc(s + 3, X(a0, a1), X(u0, u1)); }   // h(1) and the leading coefficient

int main(int argc, char **argv) {
    int lg = argc > 1 ? atoi(argv[1]) : 2, lm = argc > 2 ? atoi(argv[2]) : 8, nh = lg + 6;
    size_t G = 1 << lg, M = (size_t)1 << lm, H = 64 * G, B = M / (8 * O), nv = B * G * 32 * O;   // bits: [block of 32 gates][group][low][octet]
    one = _mm_set_epi64x(0, 1); zero = _mm_setzero_si128();
    V *a = aligned_alloc(64, nv * 64), *b = aligned_alloc(64, nv * 64), *T = aligned_alloc(64, 243 * 16 * 64), *S = aligned_alloc(64, H / 8 * 6 * 64);
    F *A = aligned_alloc(64, M * H * 16), *U = aligned_alloc(64, M * H * 16), *w = malloc(M * 16), *eh = malloc(H * 16), rho[32], r[32], el[32], Gd[243];
    uint64_t *mw = malloc(M * 16), me[64];
    for (size_t i = 0; i < nv * 8; i++) ((uint64_t *)a)[i] = rnd(), ((uint64_t *)b)[i] = rnd();
    for (size_t i = 0; i < M; i++) w[i] = rf();
    for (int i = 0; i < 5 + nh; i++) rho[i] = rf(), r[i] = rf();
    memset(A, 0, M * H * 16); memset(U, 0, M * H * 16);
    double t0 = now();
    for (size_t o = 0; o < M / 8; o++) matrices(mw + 16 * o, w + 8 * o);
    eqtab(eh, rho + 5, nh);
    for (int g = 0; g < 243; g++) Gd[g] = zero;
    for (size_t g = 0; g < G; g++) {
        memset(T, 0, 243 * 16 * 64);
        for (size_t k = 0; k < B; k++) grid(5, a + (k * G + g) * 32 * O, b + (k * G + g) * 32 * O, T, mw + 16 * O * k);
        for (int z = 0; z < 243; z++) for (int p = 0; p < 64; p++) {
            uint8_t e[16]; for (int k = 0; k < 16; k++) e[k] = ((uint8_t *)(T + 16 * z + k))[16 * (p & 3) + (p >> 2)];
            Gd[z] = add(Gd[z], mul(eh[64 * g + p], _mm_loadu_si128((F *)e)));
        }
    }
    int ok = 1; F v = zero, claim = zero;
    for (int t = 0, n = 81; t < 5; t++, n /= 3) {   // five rounds from the 243 sums
        F h[3], e[16]; eqtab(e, rho + t + 1, 4 - t);
        for (int x = 0; x < 3; x++) {
            h[x] = zero;
            for (int j = 0; j < 16 >> t; j++) { int z = 0; for (int i = 3 - t; i >= 0; i--) z = 3 * z + (j >> i & 1); h[x] = add(h[x], mul(e[j], Gd[x * n + z])); }
        }
        F s = add(h[0], mul(rho[t], add(h[0], h[1])));
        if (t) ok &= same(s, v); else claim = s;
        v = at(h[0], h[1], h[2], r[t]);
        for (int z = 0; z < n; z++) Gd[z] = at(Gd[z], Gd[n + z], Gd[2 * n + z], r[t]);
    }
    double t1 = now();
    eqtab(el, r, 5); for (int q = 0; q < 4; q++) matrices(me + 16 * q, el + 8 * q);
    memset(S, 0, H / 8 * 6 * 64);
    for (size_t o = 0; o < M / 8; o++) {
        for (size_t g = 0; g < G; g++) {
            size_t i = (o / O * G + g) * 32 * O + o % O;
            bind(a + i, me, A + 8 * o * H + 64 * g, H); bind(b + i, me, U + 8 * o * H + 64 * g, H);
        }
        for (size_t x = 8 * o; x < 8 * o + 8; x++) {
            V *p = (V *)(A + x * H), *u = (V *)(U + x * H), ww = _mm512_broadcast_i32x4(w[x]);
            for (size_t i = 0, h = H / 8; i < h; i++) { u[i] = mul4(u[i], ww); u[h + i] = mul4(u[h + i], ww); pair(S + 6 * i, p[i], p[h + i], u[i], u[h + i]); }
        }
    }
    double t2 = now();
    size_t n = H;   // elements left in a row; rows are packed as they shrink
    for (int t = 5; n >= 8; t++, n /= 2) {
        F h1 = zero, h2 = zero; eqtab(eh, rho + t + 1, 4 + nh - t);
        for (size_t i = 0; i < n / 8; i++) {
            V e = _mm512_loadu_si512(eh + 4 * i), y = mul4(e, red(S[6 * i], S[6 * i + 1], S[6 * i + 2])), z = mul4(e, red(S[6 * i + 3], S[6 * i + 4], S[6 * i + 5]));
            for (int q = 0; q < 4; q++) h1 = add(h1, ((F *)&y)[q]), h2 = add(h2, ((F *)&z)[q]);
        }
        v = at(mul(add(v, mul(rho[t], h1)), inv(add(one, rho[t]))), h1, h2, r[t]);
        V c = _mm512_broadcast_i32x4(r[t]); size_t h = n / 8, q = h / 2;
        memset(S, 0, h * 6 * 64);
        for (size_t x = 0; x < M; x++) {   // fold, and start the next round in the same pass
            V *p = (V *)(A + x * n), *u = (V *)(U + x * n), *po = (V *)(A + x * n / 2), *uo = (V *)(U + x * n / 2);
            if (!q) { po[0] = X(p[0], mul4(c, X(p[0], p[1]))); uo[0] = X(u[0], mul4(c, X(u[0], u[1]))); }
            for (size_t i = 0; i < q; i++) {
                V a0 = X(p[i], mul4(c, X(p[i], p[h + i]))), a1 = X(p[q + i], mul4(c, X(p[q + i], p[h + q + i])));
                V u0 = X(u[i], mul4(c, X(u[i], u[h + i]))), u1 = X(u[q + i], mul4(c, X(u[q + i], u[h + q + i])));
                po[i] = a0; po[q + i] = a1; uo[i] = u0; uo[q + i] = u1; pair(S + 6 * i, a0, a1, u0, u1);
            }
        }
    }
    double t3 = now();
    // Checks: the claim by direct summation, the value after the rounds, and some bound entries. Two variables are left.
#define BIT(s, x, low, hi) (((uint8_t *)(s + (((x) / (8 * O) * G + (hi) / 64) * 32 + (low)) * O + (x) / 8 % O))[16 * ((hi) & 3) + ((hi) % 64 >> 2)] >> (x) % 8 & 1)
    F e4[4], s = zero; eqtab(e4, rho + 3 + nh, 2);
    for (size_t x = 0; x < M; x++) for (int q = 0; q < 4; q++) s = add(s, mul(e4[q], mul(A[4 * x + q], U[4 * x + q])));
    ok &= same(s, v);
    eqtab(eh, r + 5, nh - 2);
    for (size_t x = 0; x < M; x += M / 16 + 1) for (int q = 0; q < 4; q++) {
        F y = zero, z = zero;
        for (size_t hi = q; hi < H; hi += 4) for (int l = 0; l < 32; l++) {
            F e = mul(el[l], eh[hi / 4]);
            if (BIT(a, x, l, hi)) y = add(y, e);
            if (BIT(b, x, l, hi)) z = add(z, e);
        }
        ok &= same(y, A[4 * x + q]) && same(mul(z, w[x]), U[4 * x + q]);
    }
    if (lg + lm <= 12) {
        eqtab(el, rho, 5); eqtab(eh, rho + 5, nh); s = zero;
        for (size_t hi = 0; hi < H; hi++) for (int l = 0; l < 32; l++) {
            F y = zero; for (size_t x = 0; x < M; x++) if (BIT(a, x, l, hi) & BIT(b, x, l, hi)) y = add(y, w[x]);
            s = add(s, mul(mul(el[l], eh[hi]), y));
        }
        ok &= same(s, claim);
    }
    printf("instances %zu gates %zu checks %s\n", 32 * H, M, ok ? "pass" : "FAIL");
    double E = 32e-9 * H * M;
    if (argc > 3) printf("ns per instance and gate: first five rounds %.3f, binding %.3f, later rounds %.3f, all %.3f\n", (t1 - t0) / E, (t2 - t1) / E, (t3 - t2) / E, (t3 - t0) / E);
    return !ok;
}
