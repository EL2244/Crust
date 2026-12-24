// Tests of the three implementations. "test quick" runs fewer cases, "test vectors" prints vectors.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "kem.h"

void avx2_roundings(int, int, int *, int *), avx512_roundings(int, int, int *, int *);
static params P;
static int failures, wide;
static u32 draws;

static void draw(u8 *out, size_t n) {
    u32 c = draws++;
    keyed(out, n, (const u8 *)"many-key KEM test randomness....", (const u8 *)&c, 4);
}
static void report(const char *what, int bad, int cases) {
    printf("%-62s %6d cases, %d wrong\n", what, cases, bad);
    failures += bad;
}

typedef struct { u8 dt[32]; u32 g; ref_wallet *r; avx2_wallet *a; avx512_wallet *b; } wallet;
static wallet open_wallet(u32 g) {
    wallet w = {.g = g};
    draw(w.dt, 32);
    w.r = ref_open(w.dt, g), w.a = avx2_open(w.dt, g), w.b = wide ? avx512_open(w.dt, g) : 0;
    return w;
}
typedef struct { address a; u8 mu[32], ad[32], ct[CT_BYTES]; } payment;
static payment pay(const wallet *w) {
    payment p;
    u8 d[16];
    draw(d, 16), draw(p.mu, 32), draw(p.ad, 32), seed_canonical(p.mu);
    avx2_addr(&p.a, w->a, d), avx2_enc(p.ct, &p.a, p.mu, p.ad);
    return p;
}

// Runs the vector trials, and the reference if asked. Returns -1 if they differ in any value.
static int trial(opened *o, trace *t, const wallet *w, const u8 *ct, const u8 *ad, int with_ref) {
    opened o2;
    trace t2;
    memset(t, 0, sizeof *t), memset(&t2, 0, sizeof t2);
    avx2_dec(o, t, w->a, ct, ad, 1);
    if (wide) {
        avx512_dec(&o2, &t2, w->b, ct, ad, 1);
        if (memcmp(o, &o2, sizeof o2) || memcmp(t, &t2, sizeof t2)) return -1;
    }
    if (with_ref) {
        ref_dec(&o2, &t2, w->r, ct, ad, 1);
        if (memcmp(o, &o2, sizeof o2) || memcmp(t, &t2, sizeof t2)) return -1;
    }
    return o->ok;
}
static int rejected(const wallet *w, const u8 *ct, const u8 *ad, int with_ref) {
    static const opened zero;
    opened o;
    trace t;
    return trial(&o, &t, w, ct, ad, with_ref) == 0 && !memcmp(&o, &zero, sizeof o);
}

static void roundings(void) {
    int bad = 0, count[16] = {0};
    for (int x = 0; x < Q; x++)
        for (int b = 0; b < 16; b++) {
            int r10, r4, want10 = (2048 * x + Q) / (2 * Q) % 1024, want4 = (16 * x + b + ROUND_OFFSET) / Q % 16;
            avx2_roundings(x, b, &r10, &r4), bad += r10 != want10 || r4 != want4;
            count[r4]++;
            if (wide) avx512_roundings(x, b, &r10, &r4), bad += r10 != want10 || r4 != want4;
        }
    report("roundings equal their definitions, on all inputs", bad, 16 * Q);
    bad = 0;
    for (int k = 0; k < 16; k++) bad += count[k] != Q;
    report("the rounding of v is uniform on a uniform input", bad, 16);
}

static void code(int n) {
    int bad = 0;
    for (int i = 0; i < n; i++) {
        u8 mu[32], back[32];
        u64 c[4];
        draw(mu, 32), seed_canonical(mu), code_encode(c, mu);
        int x = 0, weight = 0;
        for (int b = 0; b < 256; b++) if (c[b / 64] >> b % 64 & 1) x ^= b, weight++;
        bad += x || weight % 2;
        for (int b = -1; b < 256; b++) {
            if (b >= 0) c[b / 64] ^= 1ull << b % 64;
            code_decode(back, c), bad += !!memcmp(back, mu, 32);
            if (b >= 0) c[b / 64] ^= 1ull << b % 64;
        }
    }
    report("the code corrects every single error", bad, 257 * n);
}

static void round_trip(const wallet *w, int n) {
    char name[80];
    int bad = 0;
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        address a;
        u8 ct[CT_BYTES];
        opened o;
        trace t;
        ref_addr(&a, w->r, p.a.d), bad += !!memcmp(&a, &p.a, sizeof a) || !ek_valid(a.ek);
        ref_enc(ct, &a, p.mu, p.ad), bad += !!memcmp(ct, p.ct, CT_BYTES);
        if (wide) {
            avx512_addr(&a, w->b, p.a.d), bad += !!memcmp(&a, &p.a, sizeof a);
            avx512_enc(ct, &a, p.mu, p.ad), bad += !!memcmp(ct, p.ct, CT_BYTES);
        }
        bad += trial(&o, &t, w, p.ct, p.ad, 1) != 1 || memcmp(o.d, a.d, 16) || memcmp(o.mu, p.mu, 32);
    }
    sprintf(name, "%u keys: payments open, and all values agree", w->g);
    report(name, bad, n);
}

static void strangers(const wallet *w, const wallet *other, int n) {
    int bad[5] = {0};
    for (int i = 0; i < n; i++) {
        payment p = pay(other), q = pay(w), r = pay(w);
        u8 seed[32], ct[CT_BYTES], ct2[CT_BYTES];
        bad[0] += !rejected(w, p.ct, p.ad, 1);
        bad[1] += !rejected(w, q.ct, p.ad, 1);
        draw(seed, 32), ref_fill(ct, seed), avx2_fill(ct2, seed);
        bad[2] += memcmp(ct, ct2, CT_BYTES) || !rejected(w, ct, p.ad, 1);
        if (wide) avx512_fill(ct2, seed), bad[2] += !!memcmp(ct, ct2, CT_BYTES);
        draw(ct, CT_BYTES);
        if (i < 2) memset(ct, -i, CT_BYTES);
        bad[3] += !rejected(w, ct, p.ad, 1);
        if (!memcmp(q.a.ek, r.a.ek, EK_BYTES)) continue;
        memcpy(q.a.ek, r.a.ek, EK_BYTES), avx2_enc(ct, &q.a, q.mu, q.ad);
        bad[4] += !rejected(w, ct, q.ad, 1);
    }
    report("a payment to another wallet is rejected", bad[0], n);
    report("a payment under another label is rejected", bad[1], n);
    report("fillers agree and are rejected", bad[2], n);
    report("random, all-zero and all-one strings are rejected", bad[3], n);
    report("one address's diversifier on another's key is rejected", bad[4], n);
}

static void unissued(const wallet *w, int n) {
    int bad = 0;
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        p.a.sg[i % 32] ^= 1, avx2_enc(p.ct, &p.a, p.mu, p.ad);
        bad += !rejected(w, p.ct, p.ad, 1);
    }
    report("a payment with a wrong tag is rejected", bad, n);
}

static void flips(const wallet *w, int step) {
    payment p = pay(w);
    int bad = 0, cases = 0;
    for (int b = 0; b < 8 * CT_BYTES; b += step, cases++) {
        p.ct[b / 8] ^= 1 << b % 8, bad += !rejected(w, p.ct, p.ad, cases % 16 == 0);
        p.ct[b / 8] ^= 1 << b % 8;
    }
    report("a ciphertext with one bit flipped is rejected", bad, cases);
    bad = 0;
    for (int c = 0; c < 256; c++) {
        opened o;
        trace t;
        p.ct[U_BYTES + c / 2] ^= 8 << c % 2 * 4;
        bad += trial(&o, &t, w, p.ct, p.ad, c % 16 == 0) != 0 || memcmp(t.mu, p.mu, 32);
        p.ct[U_BYTES + c / 2] ^= 8 << c % 2 * 4;
    }
    report("one message bit of v flipped: seed recovered, then rejected", bad, 256);
}

// A payer who changes u and recomputes the pad must be caught by the comparison of u alone.
static void moved_u(const wallet *w, int n) {
    int bad = 0;
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        u8 in[64], old[128], new[128];
        opened o;
        trace t;
        keyed(in, 32, P.k_ek, p.a.ek, EK_BYTES);
        kem_nu(in + 32, &P, p.ad, p.ct), keyed(old, 128, P.k_pad, in, 64);
        p.ct[5 * (i * 37 % 256)] ^= 1;
        kem_nu(in + 32, &P, p.ad, p.ct), keyed(new, 128, P.k_pad, in, 64);
        for (int c = 0; c < 256; c++) {
            int n = 64 * (c % 4) + c / 4, s = c % 2 * 4, sh = n % 2 * 4;
            u8 *b = p.ct + U_BYTES + c / 2;
            int v = (*b >> s) - (old[n / 2] >> sh) + (new[n / 2] >> sh);
            *b = (*b & ~(15 << s)) | (v & 15) << s;
        }
        bad += trial(&o, &t, w, p.ct, p.ad, 1) != 0 || memcmp(t.mu, p.mu, 32);
    }
    report("u moved by one step and repadded: seed recovered, rejected", bad, n);
}

static void batches(const wallet *w) {
    enum { n = 11 };
    static u8 ct[n][CT_BYTES], ad[n][32];
    static opened o[n], one;
    static trace t[n], t1;
    int bad = 0;
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        if (i % 3 == 1) avx2_fill(p.ct, p.mu);
        memcpy(ct[i], p.ct, CT_BYTES), memcpy(ad[i], p.ad, 32);
    }
    for (int impl = 0; impl <= wide; impl++) {
        impl ? avx512_dec(o, t, w->b, ct[0], ad[0], n) : avx2_dec(o, t, w->a, ct[0], ad[0], n);
        for (int i = 0; i < n; i++)
            bad += trial(&one, &t1, w, ct[i], ad[i], 0) != (i % 3 != 1) ||
                   memcmp(&one, o + i, sizeof one) || memcmp(&t1, t + i, sizeof t1);
    }
    report("batched trials equal single ones", bad, n);
}

static void margins(const wallet *w, int n) {
    double right = 0, wrong = 0;
    u32 worst = 0, nearest = ~0u;
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        opened o;
        trace t;
        avx2_dec(&o, &t, w->a, p.ct, p.ad, 1);
        right += t.score64[0], wrong += t.score64[1];
        if (t.score64[0] > worst) worst = t.score64[0];
        if (t.score64[1] < nearest) nearest = t.score64[1];
    }
    printf("first ranking at %u keys, %d payments, in millions: right key %.2f on average and %.2f at most;\n"
           "  best wrong key %.1f on average and %.1f at least\n",
           w->g, n, right / n / 1e6, worst / 1e6, wrong / n / 1e6, nearest / 1e6);
}

// Second encodings: a key with q added to a coefficient, and a seed with a check position set.
static void out_of_range(const wallet *w, int n) {
    int bad[2] = {0};
    for (int i = 0; i < n; i++) {
        payment p = pay(w);
        u8 ct[CT_BYTES], *b = p.a.ek;
        p.mu[0] ^= 1 << (i % 3), ref_enc(ct, &p.a, p.mu, p.ad), p.mu[0] ^= 1 << (i % 3);
        bad[1] += !rejected(w, ct, p.ad, 1);
        while ((b[0] | (b[1] & 15) << 8) >= 4096 - Q) b += 3;
        int x = (b[0] | (b[1] & 15) << 8) + Q;
        b[0] = x, b[1] = (b[1] & 0xf0) | x >> 8;
        ref_enc(ct, &p.a, p.mu, p.ad), bad[0] += ek_valid(p.a.ek) || !rejected(w, ct, p.ad, 1);
    }
    report("a key above q is invalid, and a payment to it is rejected", bad[0], n);
    report("a payment from a seed that is not canonical is rejected", bad[1], n);
}

static void hex(const char *name, const void *p, size_t n) {
    printf("%s ", name);
    for (size_t i = 0; i < n; i++) printf("%02x", ((const u8 *)p)[i]);
    puts("");
}

static void vectors(const u8 rho[32]) {
    hex("rho", rho, 32);
    for (int i = 0; i < 3; i++) {
        wallet w = open_wallet(32 << i);
        payment p = pay(&w);
        opened o;
        trace t;
        if (i == 2) avx2_fill(p.ct, p.mu);
        failures += trial(&o, &t, &w, p.ct, p.ad, 0) < 0;
        printf("g %u\nkind %s\n", w.g, i == 2 ? "filler" : "payment");
        hex("dt", w.dt, 32), hex("d", p.a.d, 16), hex("mu", p.mu, 32), hex("ad", p.ad, 32);
        hex("sg", p.a.sg, 32), hex("ek", p.a.ek, EK_BYTES), hex("ct", p.ct, CT_BYTES);
        printf("trace");
        for (int f = 0; f < 4; f++) printf(" %u %u %u", t.finalist[f], t.score64[f], t.score256[f]);
        printf(" %u %u\n", t.best, o.ok);
    }
}

int main(int argc, char **argv) {
    int quick = argc > 1 && !strcmp(argv[1], "quick");
    u8 rho[32];
    wide = __builtin_cpu_supports("avx512vnni") && __builtin_cpu_supports("avx512bw");
    draw(rho, 32), params_init(&P, rho);
    ref_setup(&P), avx2_setup(&P);
    if (wide) avx512_setup(&P);
    if (argc > 1 && !strcmp(argv[1], "vectors")) return vectors(rho), !!failures;
    printf("implementations: reference, AVX2%s\n", wide ? ", AVX-512" : "");
    wallet small = open_wallet(32), other = open_wallet(32), mid = open_wallet(quick ? 64 : 512);
    roundings(), code(quick ? 4 : 64);
    round_trip(&small, quick ? 30 : 2000), round_trip(&mid, quick ? 10 : 200);
    strangers(&small, &other, quick ? 20 : 500), unissued(&small, quick ? 8 : 200);
    flips(&small, quick ? 13 : 1), moved_u(&small, quick ? 8 : 256), batches(&mid);
    if (!quick) {
        wallet big = open_wallet(4096);
        round_trip(&big, 20), batches(&big), margins(&mid, 100000);
    }
    out_of_range(&small, quick ? 6 : 200);
    puts(failures ? "FAILED" : "passed");
    return !!failures;
}
