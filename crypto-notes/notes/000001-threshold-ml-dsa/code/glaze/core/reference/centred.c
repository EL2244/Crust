/* Centre, SteerC and Rate of specs/glaze-centred.md (sections 4 to 6), and two hashes of its sections 3 and 7.
 *
 *   centred FILE lines                 the lines of section 9 on Centre, SteerC and these hashes
 *   centred FILE rate ROW              the count of all 4,096 trials of Rate, and pd
 *   centred FILE first ROW             the verdicts of trials 0 to 15, trial r in bit r
 *   centred FILE pick ROW TRIAL        b, e, the choice and ctilde of the pick inside one trial
 *
 * FILE is the file reduced, and ROW stands for six numbers: format, bits, T', dev1, dev2 and dev0.
 * All values are public. The program takes a little-endian machine, 128-bit integers and right shifts that round down.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef int64_t i64;
typedef uint64_t u64;
typedef uint8_t u8;
typedef int32_t i32;
#define Q 8380417LL
#define GAMMA2 ((Q - 1) / 32)
#define FILE_BYTES 619072

/* ---- Keccak, SHAKE and the hash H_label of section G2 ---- */

/* Keccak-f[1600], FIPS 202 sections 3.2 to 3.4. Lane (x, y) is s[x + 5 y]. */
#define EACH(i) _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++)
static void keccak(u64 *s)
{
    static const unsigned char rho[5][5] = { /* [y][x] */
        {0, 1, 62, 28, 27}, {36, 44, 6, 55, 20}, {3, 10, 43, 25, 39}, {41, 45, 15, 21, 8}, {18, 2, 61, 56, 14}};
    static const u64 rc[24] = {
        0x0000000000000001u, 0x0000000000008082u, 0x800000000000808au, 0x8000000080008000u,
        0x000000000000808bu, 0x0000000080000001u, 0x8000000080008081u, 0x8000000000008009u,
        0x000000000000008au, 0x0000000000000088u, 0x0000000080008009u, 0x000000008000000au,
        0x000000008000808bu, 0x800000000000008bu, 0x8000000000008089u, 0x8000000000008003u,
        0x8000000000008002u, 0x8000000000000080u, 0x000000000000800au, 0x800000008000000au,
        0x8000000080008081u, 0x8000000000008080u, 0x0000000080000001u, 0x8000000080008008u,
    };
    for (int i = 0; i < 24; i++) {
        u64 b[25], c[5], d[5];
        EACH(x) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        EACH(x) d[x] = c[(x + 4) % 5] ^ (c[(x + 1) % 5] << 1 | c[(x + 1) % 5] >> 63);
        EACH(y) EACH(x) { /* theta, rho, pi */
            int u = (x + 3 * y) % 5, n = rho[x][u];
            u64 v = s[u + 5 * x] ^ d[u];
            b[x + 5 * y] = v << n | v >> (-n & 63);
        }
        EACH(y) EACH(x) s[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); /* chi */
        s[0] ^= rc[i]; /* iota */
    }
}
#undef EACH

typedef struct {
    u64 s[25];
    int pos, rate;
} Sponge;

static void sponge_start(Sponge *k, int rate)
{
    memset(k, 0, sizeof *k);
    k->rate = rate;
}

static void absorb(Sponge *k, const u8 *p, size_t n)
{
    u8 *s = (u8 *)k->s;
    for (size_t i = 0; i < n; i++) {
        s[k->pos++] ^= p[i];
        if (k->pos == k->rate) {
            keccak(k->s);
            k->pos = 0;
        }
    }
}

static void sponge_pad(Sponge *k, u8 d)
{
    u8 *s = (u8 *)k->s;
    s[k->pos] ^= d;
    s[k->rate - 1] ^= 0x80;
    keccak(k->s);
    k->pos = 0;
}

static void squeeze(Sponge *k, u8 *o, size_t n)
{
    u8 *s = (u8 *)k->s;
    for (size_t i = 0; i < n; i++) {
        if (k->pos == k->rate) {
            keccak(k->s);
            k->pos = 0;
        }
        o[i] = s[k->pos++];
    }
}

static int left_encode(u64 x, u8 *o)
{
    int n = 1;
    while (n < 8 && (x >> (8 * n))) n++;
    o[0] = n;
    for (int i = 0; i < n; i++) o[1 + i] = (x >> (8 * (n - 1 - i))) & 255;
    return n + 1;
}

static void encode_string(Sponge *k, const void *p, size_t n)
{
    u8 b[10];
    int l = left_encode((u64)n * 8, b);
    absorb(k, b, l);
    absorb(k, p, n);
}

static void hash_start(Sponge *k, const char *label)
{
    sponge_start(k, 136);
    u8 b[10];
    int l = left_encode(136, b);
    absorb(k, b, l);
    encode_string(k, "", 0);
    encode_string(k, label, strlen(label));
    if (k->pos) {
        u8 z = 0;
        while (k->pos) absorb(k, &z, 1);
    }
}

static void hash_end(Sponge *k) { sponge_pad(k, 0x04); }

static u64 draw_u64(Sponge *k)
{
    u8 b[8];
    squeeze(k, b, 8);
    u64 x = 0;
    for (int i = 7; i >= 0; i--) x = x << 8 | b[i];
    return x;
}

static u64 below(Sponge *k, u64 n)
{
    u64 rem = (u64)((((u128)1) << 64) % n);
    for (;;) {
        u64 x = draw_u64(k);
        if ((u128)x < (((u128)1) << 64) - rem) return x % n;
    }
}

static void hex(const u8 *p, int n)
{
    for (int i = 0; i < n; i++) printf("%02x", p[i]);
}

static void digest(const i64 *v, int n)
{
    Sponge k;
    hash_start(&k, "glaze/test-digest");
    u8 *b = malloc(4 * n);
    for (int i = 0; i < n; i++) {
        uint32_t x = (uint32_t)v[i];
        for (int j = 0; j < 4; j++) b[4 * i + j] = x >> (8 * j);
    }
    encode_string(&k, b, 4 * n);
    hash_end(&k);
    u8 o[16];
    squeeze(&k, o, 16);
    hex(o, 16);
    free(b);
}

/* ---- the ring and ExpandA, as in FIPS 204 ---- */

static inline i64 mod_q(i64 x)
{
    x %= Q;
    return x < 0 ? x + Q : x;
}

static i64 power(i64 a, i64 e)
{
    i64 r = 1;
    while (e) {
        if (e & 1) r = r * a % Q;
        a = a * a % Q;
        e >>= 1;
    }
    return r;
}

static i64 zetas[256];

static void zetas_start(void)
{
    for (int i = 0; i < 256; i++) {
        int b = 0;
        for (int j = 0; j < 8; j++)
            if (i >> j & 1) b |= 1 << (7 - j);
        zetas[i] = power(1753, b);
    }
}

static void intt(i64 *w)
{
    int m = 256;
    for (int len = 1; len < 256; len *= 2) {
        for (int st = 0; st < 256; st += 2 * len) {
            m--;
            i64 z = Q - zetas[m];
            for (int j = st; j < st + len; j++) {
                i64 t = w[j];
                w[j] = (t + w[j + len]) % Q;
                w[j + len] = mod_q(t - w[j + len]) * z % Q;
            }
        }
    }
    for (int j = 0; j < 256; j++) w[j] = w[j] * 8347681 % Q;
}

static void ntt(i64 *w)
{
    int m = 0;
    for (int len = 128; len >= 1; len /= 2) {
        for (int st = 0; st < 256; st += 2 * len) {
            m++;
            i64 z = zetas[m];
            for (int j = st; j < st + len; j++) {
                i64 t = z * w[j + len] % Q;
                w[j + len] = mod_q(w[j] - t);
                w[j] = (w[j] + t) % Q;
            }
        }
    }
}

/* The first two columns of A, on eight rows, in both domains. */
static i64 a_hat[8][2][256], a_plain[8][2][256];

static void expand_a(const u8 *rho)
{
    for (int r = 0; r < 8; r++)
        for (int s = 0; s < 2; s++) {
            Sponge k;
            sponge_start(&k, 168);
            absorb(&k, rho, 32);
            u8 b[2] = {s, r};
            absorb(&k, b, 2);
            sponge_pad(&k, 0x1f);
            int j = 0;
            while (j < 256) {
                u8 t[3];
                squeeze(&k, t, 3);
                i64 z = t[0] | (t[1] << 8) | ((t[2] & 127) << 16);
                if (z < Q) a_hat[r][s][j++] = z;
            }
            memcpy(a_plain[r][s], a_hat[r][s], sizeof a_hat[r][s]);
            intt(a_plain[r][s]);
        }
}

/* out[r] = A[r][col] y mod q */
static void column_times(int col, const i64 *y, int k, i64 out[][256])
{
    i64 h[256];
    for (int i = 0; i < 256; i++) h[i] = mod_q(y[i]);
    ntt(h);
    for (int r = 0; r < k; r++) {
        for (int i = 0; i < 256; i++) out[r][i] = a_hat[r][col][i] * h[i] % Q;
        intt(out[r]);
    }
}

/* ---- the file (section 4) and Centre (section 5) ---- */

static inline i64 phase(i64 v) { return (((v << 16) + Q / 2) / Q) & 65535; }

static inline i64 coarse(i64 v) { return ((v + 8) >> 4) & 255; }

static inline i64 sgn(i64 a, int n)
{
    u64 m = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    return (i64)(((u64)a + (1ULL << (n - 1))) & m) - (i64)(1ULL << (n - 1));
}

typedef struct {
    u8 *raw;
    u8 bd[64];
    u8 Dual[512][256];
    i32 Mu[192][512];
    i32 Y[512][256];
    i64 v0[256];
    i64 P[8][256];
} File;

static i64 s24(const u8 *p) { return sgn(p[0] | (p[1] << 8) | (p[2] << 16), 24); }

static void decode(File *f, const u8 *rho)
{
    const u8 *r = f->raw;
    for (int j = 0; j < 512; j++)
        for (int p = 0; p < 256; p++) f->Dual[j][p] = (r[128 * j + p / 2] >> (4 * (p & 1))) & 15;
    int o = 65536;
    memset(f->Mu, 0, sizeof f->Mu);
    for (int j = 0; j < 192; j++)
        for (int i = j + 1; i < 512; i++) {
            f->Mu[j][i] = (int16_t)(r[o] | (r[o + 1] << 8));
            o += 2;
        }
    if (o != 225088) exit(1);
    for (int j = 0; j < 512; j++)
        for (int p = 0; p < 256; p++) {
            f->Y[j][p] = s24(r + o);
            o += 3;
        }
    if (o != 618304) exit(1);
    for (int p = 0; p < 256; p++) {
        f->v0[p] = s24(r + o);
        o += 3;
    }
    Sponge k;
    hash_start(&k, "glaze/basis");
    encode_string(&k, rho, 32);
    encode_string(&k, r, FILE_BYTES);
    hash_end(&k);
    squeeze(&k, f->bd, 64);
    column_times(0, f->v0, 8, f->P);
}

/* Gives y, and where asked f, g after step 2 and g after step 3. */
static void centre(const File *f, const i64 *w, i64 *y, i64 *f_out, i64 *g_step2, i64 *g_out)
{
    i32 place[256];
    i64 g[512];
    for (int p = 0; p < 256; p++) place[p] = ((phase(w[p]) + 128) >> 8) & 15;
    if (f_out)
        for (int p = 0; p < 256; p++) f_out[p] = place[p];
    for (int j = 0; j < 512; j++) {
        i32 s = 0;
        for (int p = 0; p < 256; p++) s += f->Dual[j][p] * place[p];
        g[j] = ((s + 8) & 15) - 8;
    }
    if (g_step2) memcpy(g_step2, g, sizeof g);
    for (int j = 191; j >= 0; j--) {
        i64 s = 512 * g[j] + 4096;
        for (int i = j + 1; i < 512; i++) s += (i64)f->Mu[j][i] * g[i];
        i64 a = sgn(s, 32);
        g[j] = sgn(g[j] - 16 * (a >> 13), 16);
    }
    if (g_out) memcpy(g_out, g, sizeof g);
    i64 acc[256] = {0};
    for (int j = 0; j < 512; j++) {
        i64 gj = g[j];
        for (int p = 0; p < 256; p++) acc[p] += gj * f->Y[j][p];
    }
    for (int p = 0; p < 256; p++) y[p] = sgn(acc[p], 24) >> 4;
}

/* ---- SteerC (section 5) ---- */

typedef struct {
    int format, bits, T;
    i64 dev1, dev2, dev0;
    int k, tau, beta, omega, ctilde_bytes;
    i64 spread;
} Row;

static Row make_row(int format, int bits, int T, i64 dev1, i64 dev2, i64 dev0)
{
    Row r = {format, bits, T, dev1, dev2, dev0, 0, 0, 0, 0, 0, 0};
    if (format == 65) {
        r.k = 6;
        r.tau = 49;
        r.beta = 196;
        r.omega = 55;
        r.ctilde_bytes = 48;
        r.spread = 4476;
    } else {
        r.k = 8;
        r.tau = 60;
        r.beta = 120;
        r.omega = 75;
        r.ctilde_bytes = 64;
        r.spread = 5490;
    }
    return r;
}

static u128 isqrt(u128 n)
{
    if (n == 0) return 0;
    u128 x = 0, b = (u128)1 << 126;
    while (b > n) b >>= 2;
    while (b) {
        if (n >= x + b) {
            n -= x + b;
            x = (x >> 1) + b;
        } else
            x >>= 1;
        b >>= 2;
    }
    return x;
}

static void decompose(i64 r, i64 *hi, i64 *lo)
{
    i64 r0 = r % (2 * GAMMA2);
    if (r0 > GAMMA2) r0 -= 2 * GAMMA2;
    if (r - r0 == Q - 1) {
        *hi = 0;
        *lo = r0 - 1;
    } else {
        *hi = (r - r0) / (2 * GAMMA2);
        *lo = r0;
    }
}

static void sample_in_ball(const u8 *ct, int ctilde_bytes, int tau, int *c)
{
    Sponge k;
    sponge_start(&k, 136);
    absorb(&k, ct, ctilde_bytes);
    sponge_pad(&k, 0x1f);
    u8 s[8];
    squeeze(&k, s, 8);
    u64 h = 0;
    for (int i = 7; i >= 0; i--) h = h << 8 | s[i];
    memset(c, 0, 256 * sizeof(int));
    for (int i = 256 - tau; i < 256; i++) {
        u8 j;
        do squeeze(&k, &j, 1);
        while (j > i);
        c[i] = c[j];
        c[j] = (h & 1) ? -1 : 1;
        h >>= 1;
    }
}

/* o = c t in Z[X]/(X^256 + 1), for c with entries in {-1, 0, 1} */
static void times_challenge(const int *c, const i32 *t, i32 *o)
{
    memset(o, 0, 256 * 4);
    for (int i = 0; i < 256; i++)
        if (c[i]) {
            int s = c[i];
            for (int j = 0; j < 256 - i; j++) o[i + j] += s * t[j];
            for (int j = 256 - i; j < 256; j++) o[i + j - 256] -= s * t[j];
        }
}

typedef struct {
    int ok, b, e, choice, near[6];
    i64 score, U0[256], V[8][256];
    u8 w1[2048], ct[64];
    int c[256];
} Pick;

static void steer_c(const File *f, const Row *r, const u8 *mu, const i64 *x, const i32 *t0, Pick *o)
{
    int k = r->k;
    i64 cell = (Q - 1) >> r->bits;
    static i64 W[8][256], V[8][256], T1[8][256], ys[8][256];
    /* steps 1 and 2 */
    for (int i = 0; i < 256 * k; i++) W[i / 256][i % 256] = (cell * x[i] + (cell / 2) * r->T) % Q;
    i64 r0 = ((((i64)isqrt(r->dev2 * r->dev2 + ((i64)r->tau << 26) / 12) * 24 / 10) << 16) / Q) >> 4,
        r1 = r->dev2 * 24 / 10;
    /* step 3: c0 for the offset e at coefficient i is turned[row][512 - e + i], since s_e X^(e mod 256) is X^e */
    static u8 turned[8][1024];
    for (int q = 0; q < k; q++)
        for (int j = 0; j < 1024; j++) {
            int m = j & 511;
            i64 ph = phase(f->P[q][m & 255]);
            if (m >= 256) ph = (-ph) & 65535;
            turned[q][j] = coarse(ph);
        }
    i64 best = -1;
    int bb = 0, be = 0;
    for (int b = 0; b < 8; b++) {
        for (int q = 0; q < k; q++)
            for (int i = 0; i < 256; i++) {
                i64 a = i >= b ? a_plain[q][1][i - b] : Q - a_plain[q][1][i - b + 256];
                V[q][i] = (W[q][i] + a) % Q;
            }
        centre(f, V[0], ys[b], 0, 0, 0);
        column_times(0, ys[b], k, T1);
        static u8 c1[8][256];
        for (int q = 0; q < k; q++)
            for (int i = 0; i < 256; i++) {
                V[q][i] = (V[q][i] + T1[q][i]) % Q;
                c1[q][i] = coarse(phase(V[q][i]) + 2048);
            }
        for (int e = 0; e < 512; e++) {
            i32 sc = 0;
            for (int q = 0; q < k; q++) {
                const u8 *p = turned[q] + 512 - e;
                for (int i = 0; i < 256; i++) {
                    u8 u = c1[q][i] + p[i];
                    u8 n = -u;
                    u8 mn = u < n ? u : n;
                    if (u == 0) mn = 0;
                    int d = (int)r0 - mn;
                    d = d < 0 ? 0 : d;
                    sc += d * d;
                }
            }
            if (best < 0 || sc < best) {
                best = sc;
                bb = b;
                be = e;
            }
        }
    }
    /* step 4 */
    o->b = bb;
    o->e = be;
    o->score = best;
    for (int i = 0; i < 256; i++) {
        int m = (i - be + 512) & 511;
        i64 v = m < 256 ? f->v0[m] : -f->v0[m - 256];
        i64 u = mod_q(ys[bb][i] + v);
        if (u > (Q - 1) / 2) u -= Q;
        o->U0[i] = u;
    }
    column_times(0, o->U0, k, T1);
    static i64 hi[2048], lo[2048];
    for (int q = 0; q < k; q++)
        for (int i = 0; i < 256; i++) {
            i64 a = i >= bb ? a_plain[q][1][i - bb] : Q - a_plain[q][1][i - bb + 256];
            o->V[q][i] = (W[q][i] + a + T1[q][i]) % Q;
            decompose(o->V[q][i], &hi[256 * q + i], &lo[256 * q + i]);
        }
    /* step 5 */
    for (int n = 0; n < 6; n++) {
        int bi = -1;
        for (int i = 0; i < 256 * k; i++) {
            int used = 0;
            for (int m = 0; m < n; m++)
                if (o->near[m] == i) used = 1;
            if (used) continue;
            if (bi < 0 || llabs(lo[i]) > llabs(lo[bi])) bi = i;
        }
        o->near[n] = bi;
    }
    /* step 6 */
    o->ok = 0;
    i64 bs = 0;
    for (int ch = 0; ch < 64; ch++) {
        static u8 w1[2048];
        static int mv[2048];
        memset(mv, 0, sizeof mv);
        for (int i = 0; i < 256 * k; i++) w1[i] = hi[i];
        for (int n = 0; n < 6; n++)
            if (ch >> n & 1) {
                int at = o->near[n];
                mv[at] = lo[at] >= 0 ? 1 : -1;
                w1[at] = (w1[at] + 16 + mv[at]) & 15;
            }
        u8 enc[1024];
        for (int i = 0; i < 128 * k; i++) enc[i] = w1[2 * i] | (w1[2 * i + 1] << 4);
        Sponge h;
        sponge_start(&h, 136);
        absorb(&h, mu, 64);
        absorb(&h, enc, 128 * k);
        sponge_pad(&h, 0x1f);
        u8 ct[64];
        squeeze(&h, ct, r->ctilde_bytes);
        int c[256];
        sample_in_ball(ct, r->ctilde_bytes, r->tau, c);
        i32 cs[256], u[256];
        cs[0] = c[0];
        for (int i = 1; i < 256; i++) cs[i] = -c[256 - i];
        times_challenge(c, cs, u);
        i64 s2 = 0;
        for (int i = 0; i < 256; i++) s2 += (i64)u[i] * u[i];
        if (10000 * (s2 - (i64)r->tau * r->tau) > r->spread * r->spread) continue;
        i64 sc = 0;
        int first = (x[0] % 16 == 0);
        if (!first) {
            for (int q = 0; q < k; q++) {
                i32 ct0[256];
                times_challenge(c, t0 + 256 * q, ct0);
                for (int i = 0; i < 256; i++) {
                    int p = 256 * q + i;
                    i64 y = lo[p] - 2 * GAMMA2 * mv[p] + ct0[i];
                    i64 g = GAMMA2 - llabs(y);
                    i64 d = r1 - llabs(g);
                    if (d < 0) d = 0;
                    d *= d;
                    sc += g >= 0 ? d : 2 * r1 * r1 - d;
                }
            }
        }
        if (!o->ok || sc < bs) {
            o->ok = 1;
            bs = sc;
            o->choice = ch;
            memcpy(o->w1, w1, 256 * k);
            memcpy(o->ct, ct, r->ctilde_bytes);
            memcpy(o->c, c, sizeof c);
        }
        if (first) return;
    }
}

/* ---- pair of section G4, and Rate (section 6) ---- */

#define LN2 195103586505167LL
#define PI2 1768559438007110LL

static inline i128 m48(i128 a, i128 b) { return (a * b + ((i128)1 << 47)) >> 48; }

static i128 lnf(u128 x)
{
    int e = 0;
    while (x >> (e + 1)) e++;
    i128 m = (i128)((x << 48) >> e), o = (i128)1 << 48;
    i128 t = ((m - o) << 48) / (m + o), s = 0, u = t, tt = m48(t, t);
    for (int i = 0; i < 16; i++) {
        s += u / (2 * i + 1);
        u = m48(u, tt);
    }
    return 2 * s + (i128)(e - 64) * LN2;
}

static void cossin(u64 v, i128 *C, i128 *S)
{
    u64 o = v >> 45;
    i128 w = v - (o << 45);
    if (o & 1) w = ((i128)1 << 45) - w;
    i128 a = m48(w, PI2), c = (i128)1 << 48, s = a, tc = c, ts = a, aa = m48(a, a);
    for (int j = 1; j <= 8; j++) {
        tc = -m48(tc, aa) / ((2 * j - 1) * (2 * j));
        ts = -m48(ts, aa) / ((2 * j) * (2 * j + 1));
        c += tc;
        s += ts;
    }
    if (o & 1) {
        i128 t = c;
        c = s;
        s = t;
    }
    switch (o / 2) {
    case 0:
        *C = c;
        *S = s;
        break;
    case 1:
        *C = -s;
        *S = c;
        break;
    case 2:
        *C = -c;
        *S = -s;
        break;
    default:
        *C = s;
        *S = -c;
    }
}

static void pair(Sponge *D, i128 *a, i128 *b)
{
    u64 x, y;
    do {
        x = draw_u64(D);
        y = draw_u64(D);
    } while (x < (1ULL << 28));
    i128 l = lnf((u128)x + 1);
    if (l > 0) exit(2);
    i128 r = isqrt((u128)(-2 * l) << 48), c, s;
    cossin(y >> 16, &c, &s);
    *a = m48(r, c);
    *b = m48(r, s);
}

static void noise(Sponge *D, i64 dev, i64 *o)
{
    for (int i = 0; i < 128; i++) {
        i128 a, b;
        pair(D, &a, &b);
        o[2 * i] = m48(dev, a);
        o[2 * i + 1] = m48(dev, b);
    }
}

/* The picks of all trials, and the whole pick of the last one. */
static u8 picks[4096 * 64];
static Pick p;

static int trial(const File *f, const Row *r, int n)
{
    u8 name[16];
    name[0] = r->format;
    name[1] = r->bits;
    name[2] = r->T & 255;
    name[3] = r->T >> 8;
    i64 d[3] = {r->dev1, r->dev2, r->dev0};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 4; j++) name[4 + 4 * i + j] = d[i] >> (8 * j);
    Sponge D;
    hash_start(&D, "glaze/rate");
    encode_string(&D, f->bd, 64);
    encode_string(&D, name, 16);
    u8 rb[2] = {n & 255, n >> 8};
    encode_string(&D, rb, 2);
    hash_end(&D);
    int k = r->k;
    u8 mu[64];
    squeeze(&D, mu, 64);
    static i64 x[2048];
    static i32 t0[2048];
    for (int i = 0; i < 256 * k; i++) {
        u8 b[2];
        squeeze(&D, b, 2);
        x[i] = (b[0] | b[1] << 8) & ((1 << r->bits) - 1);
    }
    for (int i = 0; i < 256 * k; i++) {
        u8 b[2];
        squeeze(&D, b, 2);
        t0[i] = ((b[0] | b[1] << 8) & 8191) - 4095;
    }
    steer_c(f, r, mu, x, t0, &p);
    if (p.ok)
        memcpy(picks + r->ctilde_bytes * n, p.ct, r->ctilde_bytes);
    else
        memset(picks + r->ctilde_bytes * n, 0, r->ctilde_bytes);
    if (!p.ok) return 0;
    i64 y[256];
    noise(&D, r->dev1, y);
    for (int i = 0; i < 256; i++)
        if (llabs(y[i] + p.U0[i]) >= (1 << 19) - r->beta) return 0;
    int ones = 0, bad = 0;
    for (int q = 0; q < k; q++) {
        i64 e[256];
        noise(&D, q ? r->dev2 : r->dev0, e);
        i32 ct[256];
        times_challenge(p.c, t0 + 256 * q, ct);
        for (int i = 0; i < 256; i++) {
            i64 rr = mod_q(p.V[q][i] - e[i] + ct[i]), hi, lo;
            decompose(rr, &hi, &lo);
            if (hi != p.w1[256 * q + i]) {
                ones++;
                i64 u = lo > 0 ? (hi + 1) & 15 : (hi + 15) & 15;
                if (u != p.w1[256 * q + i]) bad = 1;
            }
        }
    }
    return !bad && ones <= r->omega;
}

/* ---- the inputs of section 9 ---- */

static u8 rho[32];
static const char *reduced_path;

static int refuse(const char *why)
{
    fprintf(stderr, "%s\nuse: centred FILE lines, or centred FILE rate|first|pick ROW [TRIAL]\n", why);
    return 2;
}

static File *make_file(const char *nm)
{
    File *f = malloc(sizeof(File));
    f->raw = calloc(FILE_BYTES, 1);
    u8 *r = f->raw;
    if (!strcmp(nm, "reduced")) {
        FILE *h = fopen(reduced_path, "rb");
        if (!h || fread(r, 1, FILE_BYTES, h) != FILE_BYTES) exit(refuse("FILE cannot be read, or is too short"));
        fclose(h);
    } else if (!strcmp(nm, "ones"))
        memset(r, 255, FILE_BYTES);
    else if (!strcmp(nm, "unit"))
        r[618304] = 1;
    else {
        Sponge k;
        hash_start(&k, "glaze/test-file");
        hash_end(&k);
        squeeze(&k, r, FILE_BYTES);
        int least = !strcmp(nm, "least"), most = !strcmp(nm, "most"), lm = !strcmp(nm, "leastM");
        if (least || most || lm)
            for (int o = 65536; o < 225088; o += 2) {
                r[o] = most ? 255 : 0;
                r[o + 1] = most ? 127 : 128;
            }
        if (least || most)
            for (int i = 0; i < 513 * 256; i++)
                if (i % 3 != 2) {
                    u8 *at = r + 225088 + 3 * i;
                    at[0] = at[1] = most ? 255 : 0;
                    at[2] = most ? 127 : 128;
                }
    }
    decode(f, rho);
    return f;
}

static void values(const i64 *v, int n)
{
    for (int i = 0; i < n; i++) printf(" %lld", (long long)v[i]);
}

static int first_trials(const File *f, const Row *r)
{
    int bits = 0;
    for (int n = 0; n < 16; n++) bits |= trial(f, r, n) << n;
    return bits;
}

static void centre_lines(File **files, const char **names)
{
    Sponge k;
    i64 w[256], drawn[256], y[256], f[256], g2[512], g[512];
    hash_start(&k, "glaze/test-w");
    hash_end(&k);
    for (int i = 0; i < 256; i++) w[i] = draw_u64(&k) % Q;
    centre(files[0], w, y, f, 0, 0);
    printf("stream begins ");
    hex(files[0]->raw, 8);
    printf("\nw");
    values(w, 4);
    values(f, 16);
    hash_start(&k, "glaze/test-noise");
    hash_end(&k);
    noise(&k, 50000, drawn);
    printf("\nnoise");
    values(drawn, 6);
    puts("");
    for (int a = 0; a < 7; a++) {
        centre(files[a], w, y, 0, g2, g);
        printf("centre %s ", names[a]);
        hex(files[a]->bd, 16);
        values(g2, 6);
        values(g, 4);
        values(y, 4);
        printf(" ");
        digest(g, 512);
        printf(" ");
        digest(y, 256);
        puts("");
    }
    /* On the file ones with every w_p = 491040: f, g and y at place 0, and whether all places are alike. */
    int alike = 1;
    for (int i = 0; i < 256; i++) w[i] = 491040;
    centre(files[1], w, y, f, 0, g);
    for (int i = 0; i < 512; i++) alike &= g[i] == g[0] && y[i / 2] == y[0];
    printf("equal 491040 %lld %lld %lld %s\n", (long long)f[0], (long long)g[0], (long long)y[0],
           alike ? "everywhere" : "unlike");
}

static void steer_lines(File **files, const char **names)
{
    const char *tags[3] = {"12", "26", "C"};
    Row rows[3] = {make_row(65, 11, 17, 135000, 29000, 60000), make_row(87, 11, 17, 110000, 24500, 45000),
                   make_row(65, 10, 8, 115000, 24000, 50000)};
    int order[5] = {0, 3, 2, 5, 6};
    for (int a = 0; a < 3; a++) {
        Row *r = &rows[a];
        static i32 t0[2048];
        static i64 x[2048];
        static Pick pick;
        Sponge k;
        hash_start(&k, "glaze/test-t");
        encode_string(&k, "1", 1);
        hash_end(&k);
        for (int i = 0; i < 256 * r->k; i++) {
            i64 lo = below(&k, Q) & 8191;
            t0[i] = lo > 4096 ? lo - 8192 : lo;
        }
        u8 format = r->format, mu[64];
        hash_start(&k, "glaze/test-x");
        encode_string(&k, &format, 1);
        hash_end(&k);
        squeeze(&k, mu, 64);
        for (int i = 0; i < 256 * r->k; i++) x[i] = draw_u64(&k) & ((1 << r->bits) - 1);
        for (int b = 0; b < 5; b++) {
            File *f = files[order[b]];
            steer_c(f, r, mu, x, t0, &pick);
            printf("steer %s %s %d %d %lld", tags[a], names[order[b]], pick.b, pick.e, (long long)pick.score);
            values(pick.U0, 3);
            printf(" ");
            digest(pick.U0, 256);
            for (int n = 0; n < 6; n++) printf(" %d", pick.near[n]);
            printf(" %d ", pick.choice);
            hex(pick.ct, 16);
            printf(" %04x\n", first_trials(f, r));
        }
        if (a == 0) {
            u8 other[64] = {322642 & 255, 322642 >> 8 & 255, 322642 >> 16};
            steer_c(files[6], r, other, x, t0, &pick);
            printf("other 12 322642 %s\n", pick.ok ? "picks" : "void");
        }
    }
}

static void hash_lines(void)
{
    Sponge k;
    u8 seed[32], out[32], content[64], ctilde[64];
    const u8 lists[2][6] = {{5, 12, 13, 16, 110, 111}, {4, 26, 27, 120, 121}};
    const u8 sets[2][12] = {{0, 0, 0, 0}, {2, 0, 0, 0, 255, 255, 1, 0, 255, 255, 255, 1}};
    memset(seed, 7, 32);
    for (int a = 0; a < 2; a++) {
        int list_bytes = 1 + lists[a][0], set_bytes = 4 + 4 * sets[a][0];
        hash_start(&k, "glaze/deal-list");
        encode_string(&k, seed, 32);
        encode_string(&k, lists[a], list_bytes);
        encode_string(&k, sets[a], set_bytes);
        hash_end(&k);
        squeeze(&k, out, 32);
        printf("list ");
        hex(lists[a], list_bytes);
        printf(" ");
        hex(sets[a], set_bytes);
        printf(" ");
        hex(out, 32);
        puts("");
    }
    memset(content, 4, 64);
    memset(ctilde, 5, 64);
    printf("view");
    for (int n = 48; n <= 64; n += 16) {
        hash_start(&k, "glaze/pick-view");
        encode_string(&k, content, 64);
        encode_string(&k, ctilde, n);
        hash_end(&k);
        squeeze(&k, out, 16);
        printf(" ");
        hex(out, 16);
    }
    puts("");
}

int main(int argc, char **argv)
{
    if (argc < 3) return refuse("wrong arguments");
    reduced_path = argv[1];
    zetas_start();
    memset(rho, 1, 32);
    expand_a(rho);
    if (argc == 3 && !strcmp(argv[2], "lines")) {
        const char *names[7] = {"stream", "ones", "least", "most", "leastM", "unit", "reduced"};
        File *files[7];
        for (int a = 0; a < 7; a++) files[a] = make_file(names[a]);
        centre_lines(files, names);
        steer_lines(files, names);
        hash_lines();
        return 0;
    }
    if (argc < 9) return refuse("wrong arguments");
    File *f = make_file("reduced");
    Row r = make_row(atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7]), atoi(argv[8]));
    if (argc == 9 && !strcmp(argv[2], "rate")) {
        Sponge k;
        u8 pd[64];
        int count = 0;
        for (int n = 0; n < 4096; n++) count += trial(f, &r, n);
        hash_start(&k, "glaze/rate-picks");
        encode_string(&k, picks, 4096 * r.ctilde_bytes);
        hash_end(&k);
        squeeze(&k, pd, 64);
        printf("%d ", count);
        hex(pd, 64);
    } else if (argc == 9 && !strcmp(argv[2], "first")) {
        printf("%04x", first_trials(f, &r));
    } else if (argc == 10 && !strcmp(argv[2], "pick") && atoi(argv[9]) >= 0 && atoi(argv[9]) < 4096) {
        trial(f, &r, atoi(argv[9]));
        printf("%d %d %d ", p.b, p.e, p.choice);
        hex(p.ct, 16);
    } else {
        return refuse("wrong arguments");
    }
    puts("");
    return 0;
}
