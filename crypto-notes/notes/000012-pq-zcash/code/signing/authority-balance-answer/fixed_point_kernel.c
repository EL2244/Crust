// A fixed-point LDL factorization and a Klein kernel with 256-bit integer weights, linked with integer_core.c of the
// balance argument. "Qn" means a fixed-point number with n fractional bits.
#include <stdint.h>
#include <string.h>

typedef int64_t i64;
typedef uint64_t u64;
typedef __int128 i128;
typedef unsigned __int128 u128;

void rnd(u64 *out, int n);

static u64 coarse[256], fine[256]; // 2^(31 - i/2^8) and 2^(31 - i/2^16), rounded

void tabs(u64 *a, u64 *b) {
    memcpy(coarse, a, sizeof coarse);
    memcpy(fine, b, sizeof fine);
}

// The Toeplitz matrix with first column g (Q40) as L D L^T, with L and D in Q40.
void ldl(i64 *L, i64 *D, const i64 *g, int d) {
    for (int j = 0; j < d; j++) {
        i64 w[256];
        i128 s = g[0];
        for (int k = 0; k < j; k++) {
            w[k] = ((i128)L[j * d + k] * D[k]) >> 40;
            s -= ((i128)w[k] * L[j * d + k]) >> 40;
        }
        D[j] = s;
        L[j * d + j] = 1LL << 40;
        for (int i = j + 1; i < d; i++) {
            i128 t = g[i - j];
            for (int k = 0; k < j; k++) t -= ((i128)w[k] * L[i * d + k]) >> 40;
            L[i * d + j] = (t * ((i128)1 << 40)) / D[j];
        }
    }
}

// About 2^223 exp(-D x^2 / 2), for D and x in Q40; 0 once the exponent reaches 185 bits.
static int weight(u64 *w, i64 D, i64 x) {
    u128 e = (u128)(((i128)x * x) >> 40) * (u128)D >> 40;
    e = (e * (u128)793129986396ULL) >> 64; // times log2(e) / 2, in Q16
    w[0] = w[1] = w[2] = w[3] = 0;
    if (e >= (185 << 16)) return 0;
    u64 m = (coarse[(e >> 8) & 255] * fine[e & 255]) >> 31;
    int s = 192 - (int)(e >> 16);
    u128 z = (u128)m << (s & 63);
    w[s >> 6] = z;
    if ((s >> 6) < 3) w[(s >> 6) + 1] = z >> 64;
    return 1;
}

static void add(u64 *a, const u64 *b) {
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
        c += (u128)a[i] + b[i];
        a[i] = c;
        c >>= 64;
    }
}

static int less(const u64 *a, const u64 *b) {
    for (int i = 3; i >= 0; i--)
        if (a[i] != b[i]) return a[i] < b[i];
    return 0;
}

// t holds inner products in Q40. If draw is set k is sampled, otherwise it is given.
// Writes the chosen weight and the total weight of each step.
void ker(i64 *k, u64 *chosen, u64 *total, const i64 *t, const i64 *L, const i64 *D, int d, int draw) {
    i64 x[256];
    for (int i = 0; i < d; i++) {
        i128 s = t[i];
        for (int j = 0; j < i; j++) s -= ((i128)L[i * d + j] * x[j]) >> 40;
        x[i] = s;
    }
    for (int i = 0; i < d; i++) x[i] = ((i128)x[i] * ((i128)1 << 40)) / D[i];
    for (int i = d - 1; i >= 0; i--) {
        i64 xc = x[i], c = -((xc + (1LL << 39)) >> 40);
        u64 w[129][4], *W = total + 4 * i;
        int lo = 64, hi = 64;
        W[0] = W[1] = W[2] = W[3] = 0;
        while (hi < 128 && weight(w[hi], D[i], xc + (c + hi - 64) * (1LL << 40))) add(W, w[hi++]);
        while (lo > 0 && weight(w[lo - 1], D[i], xc + (c + lo - 65) * (1LL << 40))) add(W, w[--lo]);
        if (draw) {
            u64 r[4], a[4] = {0, 0, 0, 0}, mask = ~0ULL >> __builtin_clzll(W[3]);
            do {
                rnd(r, 4);
                r[3] &= mask;
            } while (!less(r, W));
            int j = lo;
            for (add(a, w[j]); !less(r, a); add(a, w[j])) j++;
            k[i] = c + j - 64;
        }
        i64 j = k[i] - c + 64;
        if (j >= lo && j < hi)
            memcpy(chosen + 4 * i, w[j], 32);
        else
            memset(chosen + 4 * i, 0, 32);
        for (int l = 0; l < i; l++) x[l] += k[i] * L[i * d + l];
    }
}
