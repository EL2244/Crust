// L34t, the set L34 with a check field, and the two-stage trial Dec* over a list of keys (Appendix K).
// The lattice code is the cell prototype's kem.c, under the cSHAKE256 oracles of L34's definition.
// check_field test VECTORS | time
#include "cshake.h"
#include "l34_text.h" // l34.txt, made by check_field.sh
static Oracle ORA[8], Fkem, Fsg, Gt, Test; static u8 ID[32];
static void xof_tag(int tag, void *o, int n, const void *in, int len) { if (tag == 5) xof(ORA + 5, o, n, in, len); else xof4_concatenated(ORA + tag, o, n & ~31, in, len); }
static void hb(u8 *o, const u8 *b, int n) { xof(ORA + 7, o, 32, b, n); }
static const u8 *DT; // the detection key under which kem.c derives tags
static void tag(u8 *a) { u8 t[80]; memcpy(t, DT, 32); memcpy(t + 32, ID, 32); memcpy(t + 64, a, 16); xof(&Fsg, a + 16, 32, t, 80); }
#define xof xof_tag
#define name(a, k) tag(a)
#define ORACLES
#define KS 3
#define KR 4
#define ETA 2
#define BK 11
#define BU 14
#define BV 4
#include "kem.c"
#undef xof
#define CT (LC + 24)
static const char EXTRA[] = "L34t. Enc appends tg = 24 B of O(\"Gt\"; mu || ad || d || sg) to c, and Dec recomputes it.\n";

static void init(int check_field) { // the id hashes the set's byte, the tables and the text
    static u8 b[12000]; Oracle o = oracle("pq shielded test/H/dk.tab", 0); int n = 33 + sizeof TEXT;
    memcpy(b, C1, sizeof C1); memcpy(b + sizeof C1, C2, sizeof C2); xof(&o, ID, 32, b, sizeof C1 + sizeof C2);
    b[0] = check_field ? 0x54 : 0x14; memcpy(b + 1, ID, 32); memcpy(b + 33, TEXT, sizeof TEXT);
    if (check_field) memcpy(b + n, EXTRA, strlen(EXTRA)), n += strlen(EXTRA);
    o = oracle("pq shielded test/H/dk.id", 0); xof(&o, ID, 32, b, n);
#define O(tag) oracle("pq shielded test/K/" tag "/", ID)
    ORA[1] = O("S"); ORA[2] = O("X"); ORA[4] = O("E"); ORA[5] = O("M"); ORA[6] = O("Gc"); ORA[7] = O("Hb"); Gt = O("Gt"); o = O("T");
    Fkem = oracle("pq shielded test/F/kem", 0); Fsg = oracle("pq shielded test/F/sg", 0); Test = oracle("pq shielded test/test", 0);
    i64 ps = pw(3, 128);
    for (int i = 0; i < N; i++) P[0][i] = ce(pw(ps, i)), P[1][i] = ce(pw(ps, 512 - i) * pw(256, Q - 2) % Q);
    for (int s = 0; s < 8; s++) for (int i = 0; i < 128; i++) { int e = 2 * (i >> s << s); W[0][s][i] = ce(pw(ps, e)); W[1][s][i] = ce(pw(ps, 512 - e)); }
    u32 *w = (u32 *)b; xof(&o, b, sizeof b, "", 0);
    for (int i = 0; i < 4 * N; w++) if ((*w & 131071) < Q) *(i < KS * N ? Tu + i : Tv + i - KS * N) = *w & 131071, i++;
}

typedef struct { u8 dt[32]; K k; } Wallet;
static void wallet(Wallet *w, const u8 *dt) { u8 t[64]; memcpy(w->dt, dt, 32); memcpy(t, dt, 32); memcpy(t + 32, ID, 32); xof(&Fkem, w->k.sd, 32, t, 64); kg(&w->k); }
static void field(u8 *tg, const u8 *a, const u8 *mu, const u8 *ad) { u8 t[112]; memcpy(t, mu, 32); memcpy(t + 32, ad, 32); memcpy(t + 64, a, 48); xof(&Gt, tg, 24, t, 112); }
static void address(u8 *b, const Wallet *w, u8 *a) { X x; DT = w->dt; tag(a); xp(&x, a); addr(b, &w->k, &x, a); }
static void enc_t(u8 *c, const u8 *a, const u8 *b, const u8 *mu, const u8 *ad) { X x; xp(&x, a); enc(c, &x, a, b, mu, ad); field(c + LC, a, mu, ad); }
static int dec_t(u8 *d, u8 *mu, const Wallet *w, const u8 *c, const u8 *ad) { // a whole trial under one key
    u8 a[48], tg[24], diff = 0; DT = w->dt; int ok = dec(a, mu, &w->k, c, ad); field(tg, a, mu, ad);
    for (int i = 0; i < 24; i++) diff |= tg[i] ^ c[LC + i];
    ok &= (u32)(diff - 1) >> 31; for (int i = 0; i < 16; i++) d[i] = a[i] & -ok; for (int i = 0; i < 32; i++) mu[i] &= -ok;
    return ok;
}

// ---- Dec*. Sixteen keys share a vector in the arithmetic, and eight in the hashes.
typedef i32 V __attribute__((vector_size(64)));
typedef u32 U __attribute__((vector_size(64)));
typedef struct { V s[KS * N]; u64x8 dt[2][4], sd[2][4], live[2]; } Group;
static inline V vred(V x) { return (x << 16 >> 16) - ((x + HQ) >> 16); }
static inline V vabs(V x) { V s = x >> 31; return (x ^ s) - s; }
static inline V vmin(V a, V b) { return b + ((a - b) & (a - b) >> 31); }
static inline u64 word(const u8 *p, int i) { u64 w; memcpy(&w, p + 8 * i, 8); return w; }

static Group *load_keys(const Wallet *w, int n) { // n is a multiple of 16. Of equal keys only the first is live, and the caller gives its answer to all.
    Group *g = aligned_alloc(64, n / 16 * sizeof *g); u64x8 *dt = aligned_alloc(64, n * 32);
    for (int i = 0; i < n; i++) {
        Group *h = g + i / 16; int l = i % 16;
        for (int j = 0; j < KS * N; j++) h->s[j][l] = w[i].k.s[j];
        for (int j = 0; j < 4; j++) dt[i / 8 * 4 + j][l % 8] = h->dt[l / 8][j][l % 8] = word(w[i].dt, j), h->sd[l / 8][j][l % 8] = word(w[i].k.sd, j);
    }
    for (int m = 0; m < n / 8; m++) { // compare eight keys with every earlier key, by masks
        u64x8 seen = {0}, at = (u64x8){0, 1, 2, 3, 4, 5, 6, 7} + 8 * m;
        for (int i = 0; i < 8 * m + 7; i++) {
            u64x8 diff = {0}; for (int j = 0; j < 4; j++) diff |= dt[4 * m + j] ^ dt[i / 8 * 4 + j][i % 8];
            seen |= (u64x8)(diff == 0) & (u64x8)(at > i);
        }
        g[m / 2].live[m % 2] = ~seen;
    }
    free(dt); return g;
}
static inline void layer(V *restrict x, const V *restrict y, const i32 *w) { for (int i = 0; i < 128; i++) { V t = vred(vred(y[2 * i + 1]) * w[i]); x[i] = y[2 * i] + t; x[i + 128] = y[2 * i] - t; } }
static void decode16(U *mu, const Group *g, const i32 *u, const i32 *v) { // u transformed and v lifted; the seeds in eight 32-bit words
    V l[2 * N], *y = l + N, t[N], w[N];
    for (int i = 0; i < N; i++) y[i] = vred(g->s[i] * u[i]) + vred(g->s[N + i] * u[N + i]) + vred(g->s[2 * N + i] * u[2 * N + i]);
    for (int s = 7; s > 0; s -= 2) layer(t, y, W[1][s]), layer(y, t, W[1][s - 1]);
    for (int i = 0; i < N; i++) { V z = vred(v[i] - vred(vred(y[i]) * P[1][i])); z += z >> 31 & Q; y[i] = Q - 4 * vmin(z, Q - z); }
    for (int n = N / 2; n >= 4; n /= 2) for (int i = 0; i < n; i++) { V a = l[2 * n + i], b = l[3 * n + i], s = (a ^ b) >> 31; l[n + i] = (vmin(vabs(a), vabs(b)) ^ s) - s; }
    w[0] = w[1] = w[2] = w[3] = (l[4] + l[5] + l[6] + l[7]) >> 31; // bits are masks
    for (int i = 0; i < 8; i++) mu[i] = (U){0};
    mu[0] = (U)w[0] & 1;
    for (int n = 4, p = 1; n < N; n *= 2) {
        V parity = {0}, least = (V){0} + (1 << 30);
        for (int i = 0; i < n; i++) { V z = l[3 * n + i] + ((l[2 * n + i] ^ w[i]) - w[i]); w[n + i] = z >> 31; parity ^= w[n + i]; least = vmin(least, vabs(z) << 8 | i); }
        for (int i = 0; i < n; i++) { w[n + i] ^= parity & ((least & 255) == i); w[i] ^= w[n + i]; }
        for (int i = 0; i < n - 1; i++, p++) mu[p >> 5] |= (U)w[n + i] & 1u << (p & 31);
    }
}
static inline void hash8(u64x8 *s, const Oracle *o, const u64x8 *in, int words) { // one block
    for (int i = 0; i < 25; i++) s[i] = (u64x8){0} + o->s[i];
    for (int i = 0; i < words; i++) s[i] ^= in[i];
    s[words] ^= 4; s[16] ^= 1ull << 63; keccak8(s);
}
static inline u64x8 up(u64x8 x, int k) { return __builtin_shuffle(x, (u64x8){0}, (u64x8){0, 1, 2, 3, 4, 5, 6, 7} - k & 15); } // lane i takes lane i - k, or zero
static int passes; // for the tests only
// accept[i / 8][i % 8] is all ones for the key that accepts. d and mu are that key's output, or zero.
static void dec_star(u64x8 *accept, u8 *d, u8 *mu, const Group *g, int n, const u8 *c, const u8 *ad, int stages) {
    i32 u[KS * N], v[N]; u64x8 pick[14] = {0}, found = {0}; // sd, mu, d, sg of the first key that passed
    unp(u, c, BU, KS * N); unp(v, c + LU, BV, N);
    for (int i = 0; i < KS * N; i++) u[i] = lf(BU, u[i], Tu[i]);
    for (int i = 0; i < KS; i++) ntt(u + i * N);
    for (int i = 0; i < N; i++) v[i] = lf(BV, v[i], Tv[i]);
    for (int j = 0; j < n / 16; j++) {
        U m[8]; decode16(m, g + j, u, v);
        for (int h = 0; h < 2; h++) {
            u64x8 t[14], f[10], s[25];
            for (int i = 0; i < 4; i++) {
                U ix = {0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23};
                t[i] = (u64x8)__builtin_shuffle(m[2 * i], m[2 * i + 1], ix + 8 * h); t[4 + i] = (u64x8){0} + word(ad, i);
                f[i] = g[j].dt[h][i]; f[4 + i] = (u64x8){0} + word(ID, i);
            }
            hash8(s, ORA + 5, t, 8); for (int i = 0; i < 2; i++) t[8 + i] = f[8 + i] = s[i] ^ word(c + LC - 16, i);
            hash8(s, &Fsg, f, 10); for (int i = 0; i < 4; i++) t[10 + i] = s[i];
            hash8(s, &Gt, t, 14);
            u64x8 pass = (u64x8)(((s[0] ^ word(c + LC, 0)) | (s[1] ^ word(c + LC, 1)) | (s[2] ^ word(c + LC, 2))) == 0) & g[j].live[h];
#ifdef COUNT
            for (int i = 0; i < 8; i++) passes += pass[i] & 1;
#endif
            u64x8 upto = pass | up(pass, 1); upto |= up(upto, 2); upto |= up(upto, 4);
            u64x8 first = pass & ~up(upto, 1) & ~found; found |= upto[7]; accept[2 * j + h] = first;
            for (int i = 0; i < 4; i++) pick[i] |= first & g[j].sd[h][i], pick[4 + i] |= first & t[i];
            for (int i = 0; i < 6; i++) pick[8 + i] |= first & t[8 + i];
        }
    }
    if (stages < 2) return;
    u64 p[14]; K k; X x; u8 b[LB + 16], c2[LC + 32], diff = 0; // with no pass, the all-zero strings serve as the dummy key
    for (int i = 0; i < 14; i++) { p[i] = 0; for (int l = 0; l < 8; l++) p[i] |= pick[i][l]; }
    u8 *seed = (u8 *)(p + 4), *a = (u8 *)(p + 8);
    memcpy(k.sd, p, 32); kg(&k); xp(&x, a); addr(b, &k, &x, a); enc(c2, &x, a, b, seed, ad);
    for (int i = 0; i < LC; i++) diff |= c[i] ^ c2[i];
    u64 ok = -(u64)((u32)(diff - 1) >> 31) & found[0];
    for (int i = 0; i < n / 8; i++) accept[i] &= ok;
    for (int i = 0; i < 16; i++) d[i] = a[i] & ok;
    for (int i = 0; i < 32; i++) mu[i] = seed[i] & ok;
}

// ---- tests and times
static u64 counter;
static void rnd(void *o, int n) { counter++; xof(&Test, o, n, &counter, 8); }
static Wallet *wallets(int n) { Wallet *w = malloc(n * sizeof *w); u8 dt[32]; for (int i = 0; i < n; i++) rnd(dt, 32), wallet(w + i, dt); return w; }
static u8 a[48], a2[48], b[LB + 16], b2[LB + 16], mu[32], ad[32], c[CT + 32], d1[16], d2[16], m1[32], m2[32];
static void payment(const Wallet *w) { rnd(a, 16); address(b, w, a); rnd(mu, 32); mu[30] &= 127; mu[31] = 0; rnd(ad, 32); enc_t(c, a, b, mu, ad); }
static void unhex(u8 *o, const char *s) { for (unsigned t; sscanf(s, "%2x", &t) == 1; s += 2) *o++ = t; }
static int known_answers(const char *path) { // without the field, this code must give L34's vectors
    init(0); FILE *f = fopen(path, "r"); static char line[8000]; static u8 x[4000]; int on = 0, good = 0, all = 0; K k; X t;
    if (!f) return perror(path), 1;
    while (fgets(line, sizeof line, f)) {
        if (*line == '#') { on = !strcmp(line, "# L34 KAT\n"); continue; }
        char *v = strchr(line, ' '); if (!on || !v) continue; *v++ = 0; unhex(x, v);
#define IS(s) !strcmp(line, s)
        if (IS("id")) all++, good += !memcmp(x, ID, 32);
        if (IS("sd")) memcpy(k.sd, x, 32), kg(&k); if (IS("d")) memcpy(a, x, 16); if (IS("sg")) memcpy(a + 16, x, 32); if (IS("mu")) memcpy(mu, x, 32); if (IS("ad")) memcpy(ad, x, 32);
        if (IS("ek")) xp(&t, a), addr(b, &k, &t, a), all++, good += !memcmp(x, b, LB);
        if (IS("c")) enc(c, &t, a, b, mu, ad), all++, good += !memcmp(x, c, LC);
    }
    printf("L34's id, addresses and ciphertexts reproduced: %d of %d\n", good, all);
    return !all || good != all;
}
static int test(void) { // 1 if an answer is wrong
    int bad = 0; enum { n = 64, rounds = 200, kinds = 8 }; Wallet *w = wallets(n); w[40] = w[3]; w[41] = w[3]; Group *g = load_keys(w, n); u64x8 acc[n / 8];
    const char *kind[kinds] = {"a payment", "filler", "one bit of v changed", "one bit of u changed", "the field changed", "another label",
        "mask and field made from a second address of the wallet", "u that lifts to nearly zero"};
    printf("ciphertext %d bytes; %d keys, three of them equal; %d ciphertexts of each kind\n", CT, n, rounds);
    for (int h = 0; h < kinds; h++) {
        int differ = 0, accepted = 0; passes = 0;
        for (int r = 0; r < rounds; r++) {
            Wallet *to = w + r % n; payment(to);
            if (h == 1) rnd(c, CT); if (h == 2) c[LU + r % 128] ^= 1; if (h == 3) c[r * 7 % (LU / 7) * 7] ^= 1; if (h == 4) c[LC + r % 24] ^= 4; if (h == 5) ad[r % 32] ^= 1;
            if (h == 6) { rnd(a2, 16); address(b2, to, a2); for (int i = 0; i < 16; i++) c[LC - 16 + i] ^= a[i] ^ a2[i]; field(c + LC, a2, mu, ad); }
            if (h == 7) { i32 z[KS * N]; u8 cw[N], x[56]; memcpy(x, c + LC - 16, 40); encode(cw, mu);
                for (int i = 0; i < KS * N; i++) z[i] = rd(BU, 0, 0, Tu[i]); pk(c, z, BU, KS * N);
                for (int i = 0; i < N; i++) z[i] = rd(BV, 0, 8, Tv[i]) ^ cw[i] << 3; pk(c + LU, z, BV, N); memcpy(c + LC - 16, x, 40); }
            dec_star(acc, d1, m1, g, n, c, ad, 2); int any = 0;
            for (int i = 0; i < n; i++) {
                int j = i == 40 || i == 41 ? 3 : i, ok = dec_t(d2, m2, w + i, c, ad), star = acc[j / 8][j % 8] & 1; any |= star;
                differ += ok != star || (ok && (memcmp(d1, d2, 16) || memcmp(m1, m2, 32)));
            }
            accepted += any; if (!any) for (int i = 0; i < 16; i++) differ += d1[i] | m1[i] | m1[16 + i];
        }
        printf("%s: keys that passed stage 1 %d, accepted %d, answers that differ from Dec %d\n", kind[h], passes, accepted, differ);
        bad |= differ || accepted != (h ? 0 : rounds);
    }
    return bad;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static int less(const void *x, const void *y) { return *(double *)x < *(double *)y ? -1 : 1; }
static void times(void) { // medians of 101 calls
    int most = 1 << 16; Wallet *w = wallets(most); Group *g = load_keys(w, most); u64x8 *acc = aligned_alloc(64, most * 8); double t[3][101]; payment(w + 5);
    for (int n = 16; n <= most; n *= 16) {
        for (int r = 0; r < 101; r++) for (int h = 0; h < 3; h++) { double s = now(); if (h < 2) dec_star(acc, d1, m1, g, n, c, ad, h + 1); else dec_t(d2, m2, w + r % n, c, ad); t[h][r] = now() - s; }
        for (int h = 0; h < 3; h++) qsort(t[h], 101, 8, less);
        printf("%d keys (%d kB): stage 1 %.2f us per key; both stages %.1f us, %.2f per key; one whole trial %.1f us\n", n, (int)(n / 16 * sizeof *g / 1000), t[0][50] / n, t[1][50], t[1][50] / n, t[2][50]);
    }
}
int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "test")) { int bad = known_answers(argv[2]); init(1); return test() | bad; }
    if (argc != 2 || strcmp(argv[1], "time")) return fputs("usage: check_field test VECTORS | time\n", stderr), 2;
    init(1); times();
}
