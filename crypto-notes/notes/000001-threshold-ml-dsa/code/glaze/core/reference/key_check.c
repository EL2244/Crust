/* KeyCheck of specs/glaze-centred.md (section 3) for the 50 rows of its Tables 1 and 2, in integers only.
 *
 *   key_check ROW D < FILE   for each rest: the verdict, G_0, room, the root of step 2, target and kappa_0..127
 *   key_check consts         number, m0, S, b, half_B2, om and inv for each row
 *
 * FILE holds rests of l + k polynomials, in signed integers of 4 bytes, little-endian. D is at most 2,520. The verdict
 * big stands for an entry of 2^21 or more in size, and a value that the check does not reach prints as - or not at all.
 * The program is for public test values, and does not run in constant time. It takes 128-bit integers and right shifts
 * that round down.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define Q 8380417
#define L2 12786308645202655660ULL
#define PI2 1768559438007110LL
#define ONE ((u128)1 << 64)

/* B is in ten-thousandths. On a plain row dev0 repeats dev2, so var0 is var2. */
static const struct row {
    int num, format, signers, bits;
    int64_t dev1, dev2, dev0, B;
} rows[] = {
    {1, 65, 5, 11, 112500, 24000, 45000, 798},
    {2, 65, 6, 11, 117500, 25000, 50000, 880},
    {3, 65, 7, 11, 115000, 25000, 50000, 969},
    {4, 65, 8, 11, 120000, 25500, 50000, 1045},
    {5, 65, 9, 11, 120000, 26000, 55000, 1106},
    {6, 65, 11, 11, 125000, 27000, 50000, 1197},
    {7, 65, 13, 11, 130000, 28000, 50000, 1327},
    {8, 65, 14, 11, 125000, 26500, 55000, 1084},
    {9, 65, 16, 11, 120000, 25500, 55000, 890},
    {10, 65, 19, 11, 117500, 25000, 45000, 758},
    {11, 65, 14, 11, 130000, 28000, 50000, 1384},
    {12, 65, 17, 11, 135000, 29000, 60000, 1533},
    {13, 65, 18, 11, 130000, 28000, 50000, 1250},
    {14, 65, 19, 11, 127500, 27500, 55000, 1107},
    {15, 65, 21, 11, 125000, 26500, 50000, 961},
    {16, 65, 25, 11, 122500, 26000, 50000, 810},
    {17, 65, 8, 11, 112500, 24000, 50000, 774},
    {18, 65, 12, 11, 117500, 25500, 50000, 905},
    {19, 65, 16, 11, 122500, 26500, 50000, 1012},
    {20, 65, 17, 11, 125000, 26500, 55000, 1032},
    {21, 65, 20, 11, 127500, 27500, 55000, 1094},
    {22, 87, 13, 11, 110000, 25000, 50000, 966},
    {23, 87, 17, 11, 110000, 26500, 50000, 1100},
    {24, 87, 17, 11, 105000, 24000, 45000, 748},
    {25, 87, 13, 11, 105000, 23000, 45000, 715},
    {26, 87, 17, 11, 110000, 24500, 45000, 806},
    {27, 87, 25, 11, 100000, 21500, 45000, 452},
    {28, 87, 17, 11, 105000, 22500, 40000, 550},
    {101, 65, 5, 10, 115000, 20250, 20250, 910},
    {102, 65, 6, 10, 117500, 20750, 20750, 1030},
    {103, 65, 7, 10, 120000, 21250, 21250, 1100},
    {104, 65, 8, 10, 122500, 22000, 22000, 1190},
    {105, 65, 9, 10, 125000, 22500, 22500, 1250},
    {106, 65, 11, 10, 127500, 23500, 23500, 1360},
    {107, 65, 13, 10, 132500, 24250, 24250, 1520},
    {108, 65, 19, 11, 120000, 21250, 21250, 858},
    {109, 65, 14, 10, 132500, 24750, 24750, 1570},
    {110, 65, 18, 11, 132500, 24000, 24000, 1399},
    {111, 65, 25, 11, 122500, 22000, 22000, 931},
    {112, 65, 8, 10, 115000, 20500, 20500, 890},
    {113, 65, 12, 10, 122500, 22000, 22000, 1040},
    {114, 65, 16, 10, 127500, 23250, 23250, 1160},
    {115, 65, 20, 10, 130000, 24500, 24500, 1260},
    {116, 87, 13, 11, 115000, 22750, 22750, 1115},
    {117, 87, 17, 11, 120000, 23750, 23750, 1287},
    {118, 87, 13, 11, 112500, 21250, 21250, 808},
    {119, 87, 19, 11, 105000, 19500, 19500, 466},
    {120, 87, 17, 11, 120000, 22750, 22750, 908},
    {121, 87, 25, 11, 107500, 20250, 20250, 496},
    {122, 87, 17, 11, 110000, 20750, 20750, 619},
};
#define NROWS ((int)(sizeof rows / sizeof rows[0]))

struct consts {
    int k, l, tau, spread;
    int64_t top1, den1, top0, den0, top2, den2, m0, b;
    u128 S, half_B2, om, inv;
};

/* ---- 256-bit steps, used only for the public constants of a row ---- */

typedef struct { u128 hi, lo; } u256;

static u256 mul_wide(u128 a, u128 b)
{
    u128 a0 = (uint64_t)a, a1 = a >> 64, b0 = (uint64_t)b, b1 = b >> 64;
    u128 p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    u256 r;
    r.lo = (mid << 64) | (uint64_t)p00;
    r.hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    return r;
}

/* floor(n / d) for d below 2^127 and a quotient below 2^128 */
static u128 div_wide(u256 n, u128 d)
{
    u128 rem = 0, quo = 0;
    for (int i = 255; i >= 0; i--) {
        u128 bit = i >= 128 ? (n.hi >> (i - 128)) & 1 : (n.lo >> i) & 1;
        rem = (rem << 1) | bit;
        quo <<= 1;
        if (rem >= d) { rem -= d; quo |= 1; }
    }
    return quo;
}

/* mul and div of fixed point, on magnitudes */
static u128 fx_mul_wide(u128 a, u128 b)
{
    u256 p = mul_wide(a, b);
    u128 lo = p.lo + ((u128)1 << 63);
    if (lo < p.lo) p.hi++;
    return (p.hi << 64) | (lo >> 64);
}

static u128 fx_div_wide(u128 a, u128 b) { return div_wide(mul_wide(a, ONE), b); }

static void row_consts(const struct row *r, struct consts *c)
{
    int64_t smooth, cell = (Q - 1) >> r->bits, T = r->signers;
    if (r->format == 65) { c->k = 6; c->l = 5; c->tau = 49; c->spread = 4476; smooth = 1183; }
    else                 { c->k = 8; c->l = 7; c->tau = 60; c->spread = 5490; smooth = 941; }
    c->den1 = T;
    c->den0 = c->den2 = 12 * T;
    c->top1 = r->dev1 * r->dev1 - 256 * c->den1;
    c->top0 = 12 * r->dev0 * r->dev0 - T * cell * cell - 256 * c->den0;
    c->top2 = 12 * r->dev2 * r->dev2 - T * cell * cell - 256 * c->den2;
    c->m0 = (702 * r->B + 99999) / 100000;
    c->S = fx_div_wide((u128)(531441 * 6) << 64, (u128)c->m0 * L2);
    c->b = (int64_t)(fx_mul_wide(c->S, ((u128)r->B << 64) / 10000) >> 64);
    u128 Bq = fx_div_wide((u128)c->b << 64, c->S);
    c->half_B2 = fx_mul_wide(Bq, Bq) / 2;
    u128 om2 = ((u128)(1200 * 1200 * c->den2) << 64) / (u128)c->top2;
    u128 om1 = ((u128)(32 * smooth * smooth * c->den1) << 64) / (u128)c->top1;
    c->om = om2 > om1 ? om2 : om1;
    c->inv = fx_div_wide(ONE, ONE - c->om);
}

/* ---- the table of cosines ---- */

static int64_t C[512];

static int64_t m48(int64_t a, int64_t b)
{
    return (int64_t)(((i128)a * b + ((i128)1 << 47)) >> 48);
}

static int64_t cos48(int64_t v)
{
    int o = (int)(v >> 45);
    int64_t w = v - ((int64_t)o << 45);
    if (o & 1) w = ((int64_t)1 << 45) - w;
    int64_t a = m48(w, PI2), aa = m48(a, a);
    int64_t c = (int64_t)1 << 48, s = a, tc = c, ts = a;
    for (int j = 1; j <= 8; j++) {
        tc = -m48(tc, aa) / ((2 * j - 1) * (2 * j));
        ts = -m48(ts, aa) / ((2 * j) * (2 * j + 1));
        c += tc;
        s += ts;
    }
    if (o & 1) { int64_t x = c; c = s; s = x; }
    switch (o >> 1) {
    case 0: return c;
    case 1: return -s;
    case 2: return -c;
    default: return s;
    }
}

/* ---- the check ---- */

static u128 isqrt(u128 n)
{
    u128 root = 0, bit = (u128)1 << 126;
    while (bit > n) bit >>= 2;
    for (; bit; bit >>= 2) {
        if (n >= root + bit) { n -= root + bit; root = (root >> 1) + bit; }
        else root >>= 1;
    }
    return root;
}

/* adds coefficients 0..127 of x x* to a */
static void add_auto(const int32_t *x, int64_t *a)
{
    for (int t = 0; t < 128; t++) {
        int64_t s = 0;
        for (int j = 0; j < 256 - t; j++) s += (int64_t)x[j + t] * x[j];
        for (int j = 256 - t; j < 256; j++) s -= (int64_t)x[j + t - 256] * x[j];
        a[t] += s;
    }
}

/* mul_div(a, 2^64 den, d), d = D^2 top */
static i128 scaled(int64_t a, int64_t den, u128 d)
{
    u128 mag = (u128)(a < 0 ? -a : a);
    u128 quo = ((mag * (u128)den) << 64) / d;
    return a < 0 ? -(i128)quo : (i128)quo;
}

static i128 at(const int64_t *p, int z)
{
    i128 s = 0;
    for (int t = 1; t < 128; t++) s += (i128)p[t] * C[(t * (2 * z + 1)) & 511];
    return (i128)p[0] * ((i128)1 << 48) + 2 * s;
}

enum verdict { PASS, BIG, K4, K1, K3 };
static const char *const names[] = { "pass", "big", "K4", "K1", "K3" };

struct result {
    int reached;            /* 0: nothing, 1: G0 and room, 2: root, 3: target and kappa */
    i128 G0, room, root;
    int64_t target[128], kappa[256];
};

static enum verdict key_check(const int32_t *x, uint64_t D, const struct consts *c, struct result *r)
{
    int n = c->l + c->k;
    r->reached = 0;
    for (int i = 0; i < 256 * n; i++)
        if (x[i] >= (1 << 21) || x[i] <= -(1 << 21)) return BIG;

    /* step 1 */
    int64_t a1[128] = {0}, a0[128] = {0}, a2[128] = {0};
    for (int j = 0; j < n; j++)
        add_auto(x + 256 * j, j < c->l ? a1 : j == c->l ? a0 : a2);
    u128 DD = (u128)D * D, d1 = DD * (u128)c->top1, d0 = DD * (u128)c->top0, d2 = DD * (u128)c->top2;
    r->G0 = scaled(a1[0], c->den1, d1) + scaled(a0[0], c->den0, d0) + scaled(a2[0], c->den2, d2);

    /* step 2: room is tested first, since the squares fit 128 bits only when |G_t| <= G_0 is small */
    r->room = 2 * (i128)c->half_B2 - ((i128)1 << 72) / 1000000 - 4096 - c->tau * r->G0;
    r->reached = 1;
    if (r->room < 0) return K4;
    int64_t G[128];
    u128 sq = 0;
    G[0] = (int64_t)r->G0;
    for (int t = 1; t < 128; t++) {
        G[t] = (int64_t)(scaled(a1[t], c->den1, d1) + scaled(a0[t], c->den0, d0) + scaled(a2[t], c->den2, d2));
        sq += (u128)((i128)G[t] * G[t]);
    }
    r->root = (i128)isqrt(2 * sq);
    r->reached = 2;
    if (c->spread * r->root > 100 * r->room) return K4;

    /* step 3 */
    for (int z = 0; z < 128; z++) {
        i128 g = at(G, z) >> 48;
        u128 v = (u128)1 << 44;
        if (g > 0) {            /* mul keeps the sign, so g <= 0 gives the floor 2^44 */
            u128 p = ((u128)g * c->inv + ((u128)1 << 63)) >> 64;
            if (p > v) v = p;
        }
        r->target[z] = (int64_t)(((c->S >> 20) * isqrt(v << 64)) >> 76);
    }

    /* step 4 */
    int64_t *kap = r->kappa;
    for (int t = 0; t < 128; t++) {
        i128 s = (i128)1 << 86;
        for (int z = 0; z < 128; z++) s += (i128)r->target[z] * C[(t * (2 * z + 1)) & 511];
        int64_t v = (int64_t)(s >> 87);
        if (t >= 1) v = v > 364 ? 364 : v < -364 ? -364 : v;
        kap[t] = v;
    }

    /* step 5 */
    i128 least = 0;
    for (int z = 0; z < 128; z++) {
        i128 gap = at(kap, z) - (i128)r->target[z] * 65536;
        if (z == 0 || gap < least) least = gap;
    }
    kap[0] += 1 - (int64_t)(least >> 48);
    kap[128] = 0;
    for (int t = 1; t < 128; t++) kap[256 - t] = -kap[t];
    r->reached = 3;

    /* step 6 */
    if (kap[0] > 29524 || kap[0] < -29524) return K1;
    int64_t M2 = 0;
    for (int t = 0; t < 256; t++) M2 += kap[t] * kap[t];
    int64_t R = c->b * c->b - c->tau * M2;
    if (R < 0) return K3;
    i128 V = -(i128)M2 * M2;
    for (int t = 0; t < 256; t++) {
        int64_t s = 0;
        for (int j = 0; j <= t; j++) s += kap[j] * kap[t - j];
        for (int j = t + 1; j < 256; j++) s -= kap[j] * kap[256 + t - j];
        V += (i128)s * s;
    }
    if ((i128)c->spread * c->spread * V > (i128)(100 * R) * (100 * R)) return K3;
    return PASS;
}

/* ---- input and output ---- */

static void put(i128 v)
{
    char buf[48], *p = buf + sizeof buf;
    u128 mag = v < 0 ? -(u128)v : (u128)v;
    *--p = 0;
    do { *--p = (char)('0' + (int)(mag % 10)); mag /= 10; } while (mag);
    if (v < 0) *--p = '-';
    putchar(' ');
    fputs(p, stdout);
}

static void put_if(int reached, i128 v)
{
    if (reached) put(v); else fputs(" -", stdout);
}

static int fail(const char *why)
{
    fprintf(stderr, "%s\nuse: key_check ROW D < FILE   or   key_check consts\n", why);
    return 2;
}

int main(int argc, char **argv)
{
    struct consts c;
    if (argc == 2 && !strcmp(argv[1], "consts")) {
        for (int i = 0; i < NROWS; i++) {
            row_consts(&rows[i], &c);
            printf("%d", rows[i].num);
            put(c.m0); put((i128)c.S); put(c.b); put((i128)c.half_B2); put((i128)c.om); put((i128)c.inv);
            putchar('\n');
        }
        return 0;
    }
    if (argc != 3) return fail("wrong arguments");
    char *end;
    long num = strtol(argv[1], &end, 10);
    int which = -1;
    for (int i = 0; i < NROWS; i++) if (!*end && rows[i].num == num) which = i;
    if (which < 0) return fail("no such row");
    long long D = strtoll(argv[2], &end, 10);
    if (*end || D < 1 || D > 2520) return fail("D must lie in [1, 2520]");
    row_consts(&rows[which], &c);
    for (int i = 0; i < 512; i++) C[i] = cos48((int64_t)i << 39);

    size_t words = 256 * (size_t)(c.l + c.k), bytes = 4 * words;
    unsigned char *raw = malloc(bytes);
    int32_t *x = malloc(bytes);
    static struct result r;
    size_t got = 0;
    if (!raw || !x) return fail("out of memory");
    while ((got = fread(raw, 1, bytes, stdin)) == bytes) {
        for (size_t i = 0; i < words; i++) {
            const unsigned char *p = raw + 4 * i;
            x[i] = (int32_t)((uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24);
        }
        enum verdict v = key_check(x, (uint64_t)D, &c, &r);
        fputs(names[v], stdout);
        put_if(r.reached >= 1, r.G0);
        put_if(r.reached >= 1, r.room);
        put_if(r.reached >= 2, r.root);
        if (r.reached >= 3) {
            for (int z = 0; z < 128; z++) put(r.target[z]);
            for (int t = 0; t < 128; t++) put(r.kappa[t]);
        }
        putchar('\n');
    }
    if (got) return fail("the input ends inside a rest");
    free(raw);
    free(x);
    return 0;
}
