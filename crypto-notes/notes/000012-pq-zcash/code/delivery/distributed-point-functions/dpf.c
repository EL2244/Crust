// The point function of Theorem 1 with the compressed keys of Proposition 4, over K = F_p[i], p = 2^61 - 1.
// usage: dpf PARTIES LOG2_OUTPUTS      (2 to 5 parties)
// The dealer writes the keys as bytes.  Each party reads its key and adds its share to a table.
// The program checks that the shares sum to the point function, and prints the bytes and the times.
// Test randomness; not constant-time.
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint8_t u8;
typedef uint64_t u64;
typedef unsigned __int128 u128;
#define P ((1ULL << 61) - 1)
#define MAXN 5
#define MAXL 120
typedef struct {
    u64 a, b;
} K; // a + b i, with i^2 = -1
typedef struct {
    u8 x[32];
} Seed; // a vector over F_256
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

// ---- fields
static inline u64 red(u128 x) {
    u128 y = (x & P) + (x >> 61);
    u64 z = (u64)(y & P) + (u64)(y >> 61);
    return z >= P ? z - P : z;
}
static u64 mul(u64 x, u64 y) { return red((u128)x * y); }
static u64 inv(u64 x) {
    u64 r = 1;
    for (u64 e = P - 2; e; e >>= 1, x = mul(x, x))
        if (e & 1) r = mul(r, x);
    return r;
}
static K add(K x, K y) { return (K){red((u128)x.a + y.a), red((u128)x.b + y.b)}; }
static K neg(K x) { return (K){x.a ? P - x.a : 0, x.b ? P - x.b : 0}; }
static K scale(u64 s, K x) { return (K){mul(s, x.a), mul(s, x.b)}; }
static u8 EXP[510], LOG[256];
static u8 gmul(u8 x, u8 y) { return x && y ? EXP[LOG[x] + LOG[y]] : 0; }
static u8 ginv(u8 x) { return EXP[255 - LOG[x]]; }
static void axpy(Seed *y, u8 a, const Seed *x) {
    for (int i = 0; i < 32; i++) y->x[i] ^= gmul(a, x->x[i]);
}

// ---- the generator: AES-256 in counter mode, one block for each element of K.
// A half whose low 61 bits are all ones is rejected and drawn again under another counter.
typedef struct {
    __m128i k[15];
} Aes;
static __m128i step(__m128i a, __m128i t) {
    a ^= _mm_slli_si128(a, 4);
    a ^= _mm_slli_si128(a, 8);
    return a ^ t;
}
static void schedule(Aes *s, const Seed *seed) {
    __m128i *k = s->k;
    k[0] = _mm_loadu_si128((void *)seed->x);
    k[1] = _mm_loadu_si128((void *)(seed->x + 16));
#define EX(i, rc)                                                                            \
    k[i] = step(k[i - 2], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(k[i - 1], rc), 0xff)); \
    if (i < 14) k[i + 1] = step(k[i - 1], _mm_shuffle_epi32(_mm_aeskeygenassist_si128(k[i], 0), 0xaa));
    EX(2, 1) EX(4, 2) EX(6, 4) EX(8, 8) EX(10, 16) EX(12, 32) EX(14, 64)
}
static void block(const Aes *s, u64 hi, u64 lo, u64 out[2]) {
    __m128i x = _mm_set_epi64x(hi, lo) ^ s->k[0];
    for (int r = 1; r < 14; r++) x = _mm_aesenc_si128(x, s->k[r]);
    _mm_storeu_si128((void *)out, _mm_aesenclast_si128(x, s->k[14]));
}
static K element(const Aes *s, u64 label, u64 t) {
    u64 o[2], v[2];
    block(s, label << 32, t, v);
    for (int h = 0; h < 2; h++)
        for (u64 retry = 1; (v[h] &= P) == P; retry++) block(s, label << 32 | retry, t, o), v[h] = o[h];
    return (K){v[0], v[1]};
}
#define CH 64
static void chunk(const Aes *s, u64 t, K *o) { // elements t .. t + CH - 1 under label 0
    __m512i x[CH / 4], p = _mm512_set1_epi64(P), k = _mm512_broadcast_i32x4(s->k[0]);
    __mmask8 bad = 0;
    for (int j = 0; j < CH / 4; j++)
        x[j] = _mm512_add_epi64(_mm512_set_epi64(0, 3, 0, 2, 0, 1, 0, 0), _mm512_maskz_set1_epi64(0x55, t + 4 * j)) ^ k;
    for (int r = 1; r < 14; r++) {
        k = _mm512_broadcast_i32x4(s->k[r]);
        for (int j = 0; j < CH / 4; j++) x[j] = _mm512_aesenc_epi128(x[j], k);
    }
    k = _mm512_broadcast_i32x4(s->k[14]);
    for (int j = 0; j < CH / 4; j++) {
        __m512i y = _mm512_aesenclast_epi128(x[j], k) & p;
        bad |= _mm512_cmpeq_epi64_mask(y, p);
        _mm512_storeu_si512(o + 4 * j, y);
    }
    if (bad)
        for (int j = 0; j < CH; j++) o[j] = element(s, 0, t + j);
}
// row += sum c_j G(s_j) + tau w.  A vector holds four elements (a, b), and c x = c.a (a, b) + (-c.b, c.b) (b, a).
// Cut x at bits 21 and 42 and c at bit 31: each partial product fits in 52 bits, so sums need no carries.
static inline __m512i fold(__m512i x, int k) { // x 2^k modulo p, below 2^62, for x < 2^61 and k < 61
    return _mm512_add_epi64(_mm512_slli_epi64(x, k) & _mm512_set1_epi64(P), _mm512_srli_epi64(x, 61 - k));
}
static void expand(K *row, long mu, int m, const Seed *s, const K *c, K tau, const K *w) {
    static Aes a[MAXL];
    static K g[MAXL + 1][CH];
    static __m512i y[MAXL + 1][4];
    __m512i p = _mm512_set1_epi64(P), m21 = _mm512_set1_epi64((1 << 21) - 1), m31 = _mm512_set1_epi64((1LL << 31) - 1);
    for (int j = 0; j < m + !!w; j++) {
        K z = j < m ? c[j] : tau;
        __m512i u = _mm512_set1_epi64(z.a), v = _mm512_mask_set1_epi64(_mm512_set1_epi64(z.b), 0x55, P - z.b);
        y[j][0] = u & m31, y[j][1] = _mm512_srli_epi64(u, 31), y[j][2] = v & m31, y[j][3] = _mm512_srli_epi64(v, 31);
        if (j < m) schedule(a + j, s + j);
    }
    for (long t = 0; t < mu; t += CH) {
        int n = mu - t < CH ? mu - t : CH;
        for (int j = 0; j < m; j++) chunk(a + j, t, g[j]);
        if (w) memcpy(g[m], w + t, 16 * n);
        for (int i = 0; i < n; i += 4) {
            __m512i A[6] = {0};
            __mmask8 live = n - i < 4 ? (1 << 2 * (n - i)) - 1 : 0xff;
            for (int j = 0; j < m + !!w; j++) {
                __m512i x = _mm512_loadu_si512(g[j] + i),
                        q[3] = {x & m21, _mm512_srli_epi64(x, 21) & m21, _mm512_srli_epi64(x, 42)};
                for (int k = 0; k < 3; k++) {
                    __m512i z = _mm512_shuffle_epi32(q[k], 0x4e);
                    for (int h = 0; h < 2; h++)
                        A[2 * k + h] =
                            _mm512_madd52lo_epu64(_mm512_madd52lo_epu64(A[2 * k + h], y[j][h], q[k]), y[j][2 + h], z);
                }
            }
            __m512i r =
                _mm512_maskz_loadu_epi64(live, row + t + i); // the shifts are 0, 31, 21, 52, 42 and 73 = 61 + 12
            r = _mm512_add_epi64(_mm512_add_epi64(r, A[0]), _mm512_add_epi64(fold(A[1], 31), fold(A[2], 21)));
            r = _mm512_add_epi64(r & p, _mm512_srli_epi64(r, 61));
            r = _mm512_add_epi64(_mm512_add_epi64(r, fold(A[3], 52)), _mm512_add_epi64(fold(A[4], 42), fold(A[5], 12)));
            r = _mm512_add_epi64(r & p, _mm512_srli_epi64(r, 61));
            _mm512_mask_storeu_epi64(row + t + i, live, _mm512_min_epu64(r, _mm512_sub_epi64(r, p)));
        }
    }
}

// ---- the design.  group[i]: -1 if party i holds nothing, 0 if its coordinate is free, else the name of its cycle
typedef struct {
    int group[MAXN];
} Slot;
static int n, L, ell, ks[MAXN], kc[MAXN];
static Slot D[2][MAXL];
static int free_seed(const Slot *s, int i) {
    for (int j = 0; j < i; j++)
        if (s->group[j] >= 0) return 0;
    return 1;
}
static int free_coef(const Slot *s, int i) {
    if (!s->group[i]) return 1;
    for (int j = i + 1; j < n; j++)
        if (s->group[j] == s->group[i]) return 1;
    return 0;
}
static void design(void) {
    int count[2] = {0}, total = 1, s[MAXN];
    for (int i = 0; i < n; i++) total *= n;
    for (int code = 0; code < total; code++) {
        int used = 0;
        for (int i = 0, c = code; i < n; i++, c /= n) s[i] = c % n, used |= 1 << s[i];
        if (used != (1 << n) - 1) continue;
        Slot x = {{0}};
        for (int i = 0; i < n; i++) {
            int m = i;
            for (int j = s[i]; j != i; j = s[j])
                if (j < m) m = j;
            x.group[i] = s[i] == i ? -1 : m + 1;
        }
        D[0][count[0]++] = x;
        for (int f = 0; f < n; f++)
            if (s[f] == f) D[1][count[1]] = x, D[1][count[1]++].group[f] = 0;
    }
    L = count[0];
    for (int i = 0; i < n; i++)
        for (int d = 0; d < 2; d++) {
            int l = 0, a = 0, b = 0;
            for (int j = 0; j < L; j++)
                if (D[d][j].group[i] >= 0) l++, a += free_seed(&D[d][j], i), b += free_coef(&D[d][j], i);
            if (i == n - 1) a = b = 0; // the last party derives nothing
            if (count[1] != L || (d && (l != ell || a != ks[i] || b != kc[i]))) puts("the lists differ"), exit(1);
            ell = l, ks[i] = a, kc[i] = b;
        }
}
// The MDS matrix with k rows is (A | I), where A is a Cauchy matrix.
static u8 hs(int k, int r, int j) { return j < ell - k ? ginv(r ^ (k + j)) : j - (ell - k) == r; }
static u64 INV[2 * MAXL];
static u64 hc(int k, int r, int j) { return j < ell - k ? INV[k + j - r] : j - (ell - k) == r; }
static Seed derived_seed(const Aes *a, u64 row, int r) {
    Seed s;
    for (int h = 0; h < 2; h++) block(a, 1ULL << 32 | (2 * r + h), row, (u64 *)s.x + 2 * h);
    return s;
}
static K derived_coef(const Aes *a, u64 row, int r) { return element(a, 2, row * 128 + r); } // r = 127 gives tau

// ---- the dealer
static Aes R;
static u64 ctr;
static u64 rnd(u64 m) {
    u64 o[2];
    do block(&R, 3ULL << 32, ctr++, o);
    while (o[0] >= -1ULL / m * m);
    return o[0] % m;
}
static void solve_seeds(int k, const int *at, Seed *y, Seed **x) { // H restricted to the columns at[] times x is y
    static u8 M[MAXL][MAXL];
    for (int r = 0; r < k; r++)
        for (int j = 0; j < k; j++) M[r][j] = hs(k, r, at[j]);
    for (int j = 0; j < k; j++) {
        int r = j;
        while (!M[r][j]) r++;
        for (int z = 0; z < k; z++) {
            u8 t = M[r][z];
            M[r][z] = M[j][z];
            M[j][z] = t;
        }
        Seed t = y[r];
        y[r] = y[j];
        y[j] = t;
        for (r = 0; r < k; r++)
            if (r != j && M[r][j]) {
                u8 f = gmul(M[r][j], ginv(M[j][j]));
                for (int z = 0; z < k; z++) M[r][z] ^= gmul(f, M[j][z]);
                axpy(y + r, f, y + j);
            }
    }
    for (int j = 0; j < k; j++) memset(x[j], 0, 32), axpy(x[j], ginv(M[j][j]), y + j);
}
static void solve_coefs(int k, const int *at, K *y, K **x) {
    static u64 M[MAXL][MAXL];
    for (int r = 0; r < k; r++)
        for (int j = 0; j < k; j++) M[r][j] = hc(k, r, at[j]);
    for (int j = 0; j < k; j++) {
        int r = j;
        while (!M[r][j]) r++;
        for (int z = 0; z < k; z++) {
            u64 t = M[r][z];
            M[r][z] = M[j][z];
            M[j][z] = t;
        }
        K t = y[r];
        y[r] = y[j];
        y[j] = t;
        u64 v = inv(M[j][j]);
        for (int z = 0; z < k; z++) M[j][z] = mul(M[j][z], v);
        y[j] = scale(v, y[j]);
        for (r = 0; r < k; r++)
            if (r != j && M[r][j]) {
                u64 f = P - M[r][j];
                for (int z = 0; z < k; z++) M[r][z] = red((u128)M[r][z] + mul(f, M[j][z]));
                y[r] = add(y[r], scale(f, y[j]));
            }
    }
    for (int j = 0; j < k; j++) *x[j] = y[j];
}
static void deal(long nu, long mu, long r0, long y0, K v, u8 **key, long *len, K *w) {
    Aes a[MAXN];
    for (int i = 0; i < n; i++) {
        len[i] = 0;
        if (i < n - 1) {
            Seed s = derived_seed(&R, ctr++, 0);
            memcpy(key[i], &s, 32);
            len[i] = 32;
            schedule(a + i, &s);
        }
    }
    for (long u = 0; u < nu; u++) {
        const Slot *S = D[u == r0];
        static Seed seed[MAXL], ys[MAXL], *xs[MAXL];
        static K c[MAXL][MAXN], yc[MAXL], *xc[MAXL];
        K tau = {u == r0, 0};
        for (int i = 0; i < n; i++) {
            int slot[MAXL], at[MAXL], l = 0, k = 0;
            for (int j = 0; j < L; j++)
                if (S[j].group[i] >= 0) {
                    int z = rnd(l + 1);
                    slot[l] = j;
                    slot[l++] = slot[z];
                    slot[z] = j;
                } // a random order
            for (int z = 0; z < ell; z++)
                if (!free_coef(S + slot[z], i)) { // the last of its cycle
                    K t = {0, 0};
                    for (int j = 0; j < i; j++)
                        if (S[slot[z]].group[j] == S[slot[z]].group[i]) t = add(t, c[slot[z]][j]);
                    c[slot[z]][i] = neg(t);
                }
            if (i == n - 1)
                for (int z = 0; z < ell; z++) {
                    if (free_seed(S + slot[z], i)) seed[slot[z]] = derived_seed(&R, ctr++, 0);
                    if (free_coef(S + slot[z], i)) c[slot[z]][i] = element(&R, 4, ctr++);
                }
            else {
                for (int r = 0; r < ks[i]; r++) ys[r] = derived_seed(a + i, u, r);
                for (int z = 0; z < ell; z++)
                    if (free_seed(S + slot[z], i))
                        at[k] = z, xs[k++] = seed + slot[z];
                    else
                        for (int r = 0; r < ks[i]; r++) axpy(ys + r, hs(ks[i], r, z), seed + slot[z]);
                solve_seeds(k, at, ys, xs);
                k = 0;
                for (int r = 0; r < kc[i]; r++) yc[r] = derived_coef(a + i, u, r);
                for (int z = 0; z < ell; z++)
                    if (free_coef(S + slot[z], i))
                        at[k] = z, xc[k++] = &c[slot[z]][i];
                    else
                        for (int r = 0; r < kc[i]; r++) yc[r] = add(yc[r], neg(scale(hc(kc[i], r, z), c[slot[z]][i])));
                solve_coefs(k, at, yc, xc);
                tau = add(tau, neg(derived_coef(a + i, u, 127)));
            }
            for (int z = 0; z < ell - ks[i]; z++) memcpy(key[i] + len[i], seed + slot[z], 32), len[i] += 32;
            for (int z = 0; z < ell - kc[i]; z++) memcpy(key[i] + len[i], &c[slot[z]][i], 16), len[i] += 16;
            if (i == n - 1) memcpy(key[i] + len[i], &tau, 16), len[i] += 16;
        }
        if (u == r0) { // the correction vector
            K sum[MAXL];
            int m = 0;
            for (int j = 0; j < L; j++) {
                K t = {0, 0};
                for (int i = 0; i < n; i++)
                    if (S[j].group[i] >= 0) t = add(t, c[j][i]);
                sum[m] = neg(t);
                ys[m++] = seed[j];
            }
            memset(w, 0, 16 * mu);
            w[y0] = v;
            expand(w, mu, m, ys, sum, tau, 0);
        }
    }
}
// ---- a party
static void party(int i, long nu, long mu, const u8 *key, const K *w, K *table) {
    Aes a;
    Seed s[MAXL];
    K c[MAXL], tau;
    int p = ell - ks[i], q = ell - kc[i];
    if (i < n - 1) schedule(&a, (const Seed *)key), key += 32;
    for (long u = 0; u < nu; u++) {
        memcpy(s, key, 32 * p), key += 32 * p;
        memcpy(c, key, 16 * q), key += 16 * q;
        if (i < n - 1)
            tau = derived_coef(&a, u, 127);
        else
            memcpy(&tau, key, 16), key += 16;
        for (int r = 0; r < ks[i]; r++) {
            s[p + r] = derived_seed(&a, u, r);
            for (int z = 0; z < p; z++) axpy(s + p + r, hs(ks[i], r, z), s + z);
        }
        for (int r = 0; r < kc[i]; r++) {
            c[q + r] = derived_coef(&a, u, r);
            for (int z = 0; z < q; z++) c[q + r] = add(c[q + r], neg(scale(hc(kc[i], r, z), c[z])));
        }
        expand(table + u * mu, mu, ell, s, c, tau, w);
    }
}

static void self_test(void) { // FIPS 197, Appendix C.3, and the wide path against the narrow one
    Seed s;
    for (int i = 0; i < 32; i++) s.x[i] = i;
    Aes a;
    schedule(&a, &s);
    u64 o[2];
    K g[CH];
    block(&a, 0xffeeddccbbaa9988, 0x7766554433221100, o);
    int ok = o[0] == 0xbf456751cab7a28e && o[1] == 0x8960494b9049fcea;
    chunk(&a, 1000, g);
    for (int j = 0; j < CH; j++) {
        K x = element(&a, 0, 1000 + j);
        ok &= x.a == g[j].a && x.b == g[j].b;
    }
    if (!ok) puts("self-test failed"), exit(1);
}
int main(int argc, char **argv) {
    n = atoi(argv[1]);
    long N = 1L << atoi(argv[2]);
    for (int i = 0, x = 1; i < 255; i++, x ^= x << 1, x ^= x & 256 ? 0x11b : 0) EXP[i] = EXP[i + 255] = x, LOG[x] = i;
    for (int i = 1; i < 2 * MAXL; i++) INV[i] = inv(i);
    self_test();
    design();
    Seed s = {{1}};
    schedule(&R, &s);
    long seeds = 0, coefs = 0;
    for (int i = 0; i < n; i++) seeds += ell - ks[i], coefs += ell - kc[i];
    long b = 32 * seeds + 16 * (coefs + 1), nu = lround(sqrt(8.0 * N / b)), mu = (N / 2 + nu - 1) / nu, len[MAXN],
         total = 16 * mu;
    u8 *key[MAXN];
    for (int i = 0; i < n; i++) key[i] = malloc(32 + nu * (48 * ell + 16));
    K *w = malloc(16 * mu), *table = malloc(16 * nu * mu), v = {123456789, 0};
    long r0 = rnd(nu), y0 = rnd(mu);
    memset(table, 0, 16 * nu * mu);
    double t = now();
    deal(nu, mu, r0, y0, v, key, len, w);
    t = now() - t;
    printf(
        "parties %d, outputs %ld: %d slots, %d held; %ld seeds and %ld coefficients sent a row; %ld rows of %ld outputs\n",
        n, N, L, ell, seeds, coefs, nu, 2 * mu);
    printf("  bytes: w %ld", total);
    for (int i = 0; i < n; i++) printf(", party %d %ld", i + 1, len[i]), total += len[i];
    printf("; total %ld\n  seconds: dealer %.3f", total, t);
    for (int i = 0; i < n; i++)
        t = now(), party(i, nu, mu, key[i], w, table), printf(", party %d %.3f", i + 1, now() - t);
    long wrong = 0;
    for (long j = 0; j < nu * mu; j++) wrong += table[j].a != (j == r0 * mu + y0 ? v.a : 0) || table[j].b;
    printf("\n  wrong outputs %ld\n", wrong);
    return wrong != 0;
}
