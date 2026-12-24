// gcc -O3 -march=native server.c -lm
// The server's test over a table streamed from memory, exact modulo q, for one wallet and for 32 wallets on one root.
// A row holds the last-level column (32 low bits and 2 high bits an entry, offset by half the range) and the digits of
// its forms. A further coefficient is computed only while all earlier ones are within the threshold. Checks go to
// stdout, times to stderr.
#include "sets.h"
#define KC 128
#define MB 48
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
static Set *s;
static int n, R, ext, wl;
static u64 beta, off;
static u32 *T;
static uint16_t *H;
static u64 *W, *Dm, *C0, *c, *K, *Dr, *rb, *acc;
static long tests, rej, where;
// Wallet w: W holds the reversed negacyclic extension of each ring element, then K by coefficient; Dm holds D plus the
// offset terms.
static inline V ent(size_t r, int j) {
    V v = _mm512_cvtepu32_epi64(_mm256_load_si256((void *)(T + r * n + j)));
    if (s->bits > 32 && j < NU)
        v = _mm512_ternarylogic_epi64(v,
                                      _mm512_sllv_epi64(_mm512_set1_epi64(H[r * (NU / 8) + j / 8]),
                                                        _mm512_set_epi64(18, 20, 22, 24, 26, 28, 30, 32)),
                                      _mm512_set1_epi64(3ULL << 32), 0xf8);
    return v;
}
static u64 *vec(int w, int t, int j) {
    u64 *p = W + (size_t)w * wl;
    return j < NU ? p + j / s->d * ext + s->k - 1 - t + j % s->d
                  : p + s->n * ext + (t + (j - NU) / (2 * s->C)) * 2 * s->C + (j - NU) % (2 * s->C);
}
static inline u64 fin(u64 lo, u64 hi, int w, size_t r, int t) {
    u64 x = Dm[w * s->k + t] + Q - red(((u128)hi << 52) + lo);
    return x >= Q ? x - Q : x;
}
static inline int near(u64 x) { return x <= beta || x >= Q - beta; }
static int at[30], step[30];
static u64 one(size_t r, int w, int t) {
    V a[8];
    for (int i = 0; i < 8; i++) a[i] = _mm512_setzero_si512();
    for (int j = 0; j < n; j += KC) {
        u64 *p = W + (size_t)w * wl + at[j / KC] + t * step[j / KC];
        for (int k = 0; k < KC; k += 32)
            for (int i = 0; i < 4; i++) {
                V v = ent(r, j + k + 8 * i), x = _mm512_loadu_si512(p + k + 8 * i);
                a[i] = LO(a[i], v, x);
                a[4 + i] = HI(a[4 + i], v, x);
            }
    }
    return fin(_mm512_reduce_add_epi64(a[0] + a[1] + a[2] + a[3]), _mm512_reduce_add_epi64(a[4] + a[5] + a[6] + a[7]),
               w, r, t);
}
static void rest(size_t r, int w) {
    for (int t = 1; t < s->k; t++) {
        tests++;
        if (!near(one(r, w, t))) return;
    }
    rej++;
    where = r * 32 + w;
}
static void single(void) {
    for (size_t r = 0; r < R; r++) {
        tests++;
        if (near(one(r, 0, 0))) rest(r, 0);
    }
}
static void batch(void) {
    for (size_t r0 = 0; r0 < R; r0 += MB) {
        int m = R - r0 < MB ? R - r0 : MB;
        memset(acc, 0, MB * 512);
        for (int k0 = 0; k0 < n; k0 += KC)
            for (int r = 0; r < m; r += 3) {
                for (int i = 0; i < 3; i++)
                    for (int k = 0; k < KC; k += 8) _mm512_store_si512(rb + i * KC + k, ent(r0 + r + i, k0 + k));
                V a[3][8];
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 8; j++) a[i][j] = _mm512_load_si512(acc + (r + i) * 64 + j * 8);
                for (int k = 0; k < KC; k++) {
                    V x[4];
                    for (int j = 0; j < 4; j++) x[j] = _mm512_load_si512(C0 + (k0 + k) * 32 + j * 8);
                    for (int i = 0; i < 3; i++) {
                        V v = _mm512_set1_epi64(rb[i * KC + k]);
                        for (int j = 0; j < 4; j++) {
                            a[i][j] = LO(a[i][j], v, x[j]);
                            a[i][4 + j] = HI(a[i][4 + j], v, x[j]);
                        }
                    }
                }
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 8; j++) _mm512_store_si512(acc + (r + i) * 64 + j * 8, a[i][j]);
            }
        tests += 32 * m;
        for (int w = 0; w < 32; w++)
            for (int r = 0; r < m; r++)
                if (near(fin(acc[r * 64 + w], acc[r * 64 + 32 + w], w, r0 + r, 0))) rest(r0 + r, w);
    }
}
static i64 val(size_t r, int j) {
    return j < NU ? (i64)(T[r * n + j] + (s->bits > 32 ? (u64)(H[r * (NU / 8) + j / 8] >> 2 * (j % 8) & 3) << 32 : 0) -
                          off)
                  : (i64)T[r * n + j] - (1 << 25);
}
// Schoolbook form of (cV)_t + sum_i sum_p W^i[p] K_{p,t+i}.
static u64 ref(size_t r, int w, int t) {
    __int128 e = 0;
    int d = s->d, C = 2 * s->C;
    for (int i = 0; i < s->n; i++)
        for (int j = 0; j < d; j++) {
            __int128 p = (__int128)val(r, i * d + j) * c[w * NU + i * d + ((t - j) & (d - 1))];
            e += j > t ? -p : p;
        }
    for (int i = 0; i < U; i++)
        for (int p = 0; p < C; p++) e += (__int128)val(r, NU + i * C + p) * K[((size_t)w * C + p) * s->kw + t + i];
    return lift(e);
}
int main() {
    T = al((size_t)131076 * 3840 * 4);
    H = al((size_t)131076 * NU / 4);
    W = al(32 << 17);
    Dm = al(32 * 16 * 36 * 8);
    Dr = al(32 * 16 * 36 * 8);
    C0 = al(3840 * 256);
    c = al(32 * NU * 8);
    K = al(32 * 256 * 16 * 8);
    rb = al(3 * KC * 8);
    acc = al(MB * 512);
    for (int z = 0; z < 4; z++) {
        s = sets + z;
        derive(s);
        int d = s->d, k = s->k, C = 2 * s->C;
        n = NU + U * C;
        R = s->L == 1 ? 2 * d : 131072;
        ext = d + k;
        wl = s->n * ext + s->kw * C;
        beta = s->beta;
        off = 1ULL << (s->bits - 1);
        u64 g = ceil(sqrt(Q)), h = s->sv * sqrt(3);
        for (int j = 0; j < n; j += KC) {
            at[j / KC] = vec(0, 0, j) - W;
            step[j / KC] = vec(0, 1, j) - vec(0, 0, j);
        }
        memset(H, 0, (size_t)R * NU / 4);
        for (size_t r = 0; r < R; r++) {
            for (int j = 0; j < NU; j++) {
                u64 a = rn(), b = rn(),
                    v = off - 2 * h +
                        (((a >> 32) * h >> 32) + ((u32)a * h >> 32) + ((b >> 32) * h >> 32) + ((u32)b * h >> 32));
                if (r == 7 && j < 64) v = j & 1 ? 2 * off - 1 : 0;
                T[r * n + j] = v;
                H[r * (NU / 8) + j / 8] |= v >> 32 << 2 * (j % 8);
            }
            for (int j = NU; j < n; j++) T[r * n + j] = (1 << 25) - g / 2 + rn() % g;
        }
        for (int w = 0; w < 32; w++) {
            u64 *p = W + (size_t)w * wl;
            for (int j = 0; j < NU; j++) c[w * NU + j] = (rn() % Q >> s->lc << s->lc | 1 << (s->lc - 1)) % Q;
            for (int j = 0; j < C * s->kw; j++)
                K[(size_t)w * C * s->kw + j] = (rn() % Q >> s->lk << s->lk | 1ULL << (s->lk - 1)) % Q;
            for (int i = 0; i < s->n; i++)
                for (int m = 0; m < d + k - 1; m++) {
                    int t = k - 1 - m;
                    p[i * ext + m] = t >= 0 ? c[w * NU + i * d + t] : Q - c[w * NU + i * d + t + d];
                }
            for (int t = 0; t < s->kw; t++)
                for (int j = 0; j < C; j++) p[s->n * ext + t * C + j] = K[((size_t)w * C + j) * s->kw + t];
            for (int j = 0; j < n; j++) C0[j * 32 + w] = *vec(w, 0, j);
            for (int t = 0; t < k; t++) {
                u128 o = 0;
                for (int j = 0; j < n; j++) o += (u128)*vec(w, t, j) * (j < NU ? off : 1 << 25);
                {
                    u64 x = rn() % Q;
                    if (w == 0) x = lift((__int128)ref(1000, 0, t) + (t & 1 ? beta : -(i64)beta));
                    Dr[w * k + t] = x;
                    Dm[w * k + t] = red(o + x);
                }
            }
        }
        int bad = 0;
        for (int i = 0; i < 200; i++) {
            size_t r = i < k ? 7 : rn() % R;
            int w = rn() % 32, t = i % k;
            bad += one(r, w, t) != lift((__int128)Dr[w * k + t] - ref(r, w, t));
        }
        printf("d %d L %d C %d k %d: s_f %.4g, 2 beta/q %.3f, %d products, %d rows, wrong residues %d of 200", d, s->L,
               s->C, k, s->sf, 2 * s->beta / Q, n, R, bad);
        for (int m = 0; m < 2; m++) {
            double b = 1e9;
            int nw = m ? 32 : 1;
            for (int i = 0; i < (R < 4096 ? 50 : 4); i++) {
                tests = rej = 0;
                where = -1;
                double t = now();
                if (m)
                    batch();
                else
                    single();
                t = now() - t;
                if (t < b) b = t;
            }
            printf("; %d wallets: %.3f coefficients a row, %ld rejected (row %ld, wallet %ld)", nw,
                   (double)tests / R / nw, rej, where / 32, where % 32);
            b *= 1e9 / R / nw;
            fprintf(stderr, "set %d, %d wallets: %.0f ns a row, %.2f ns a member, %.3f s a table\n", z + 1, nw, b,
                    b / s->load, b * pow(2 * d, s->L) * 1e-9);
        }
        size_t r0 = (R - 1) / MB * MB;
        bad = 0;
        for (int w = 0; w < 32; w++)
            for (size_t r = r0; r < r0 + 4; r++)
                bad += fin(acc[(r - r0) * 64 + w], acc[(r - r0) * 64 + 32 + w], w, r, 0) !=
                       lift((__int128)Dr[w * k] - ref(r, w, 0));
        printf("; wrong batch residues %d of 128\n", bad);
    }
}
