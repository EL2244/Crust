// The portable reference. It follows the text of B.5 and is not constant-time.
// It multiplies in the whole ring, so it also checks the subring shortcut of fast.c.
#include <stdlib.h>
#include <string.h>
#include "kem.h"

typedef i16 poly[256];
struct ref_wallet { u32 g; u8 dt[32], sd[32]; poly (*s)[4]; u8 (*ek)[EK_BYTES], (*h)[32]; };
static const params *P;

static int mod(int x) { return (x % Q + Q) % Q; }
static int centered(int x) { return mod(x + Q / 2) - Q / 2; }
static int nibble(const u8 *b, int n) { return b[n / 2] >> (n % 2 * 4) & 15; }
static int cbd(int n) { return (n & 1) + (n >> 1 & 1) - (n >> 2 & 1) - (n >> 3 & 1); }
static int decompress(int y, int b) { return (Q * y + (1 << (b - 1))) >> b; }
static int round10(int x) { return (2048 * x + Q) / (2 * Q) % 1024; }
static int round4(int x, int beta) { return (16 * x + beta + ROUND_OFFSET) / Q % 16; }
static int pad_of(const u8 pad[128], int c) { return nibble(pad, 64 * (c % 4) + c / 4); }

static void ntt(poly f) {
    for (int len = 128, k = 1; len >= 2; len /= 2)
        for (int s = 0; s < 256; s += 2 * len, k++)
            for (int j = s; j < s + len; j++) {
                int t = zetas[k] * f[j + len] % Q;
                f[j + len] = mod(f[j] - t), f[j] = mod(f[j] + t);
            }
}

static void intt(poly f) {
    for (int len = 2, k = 127; len <= 128; len *= 2)
        for (int s = 0; s < 256; s += 2 * len, k--)
            for (int j = s; j < s + len; j++) {
                int t = f[j];
                f[j] = mod(t + f[j + len]), f[j + len] = mod(zetas[k] * (f[j + len] - t));
            }
    for (int j = 0; j < 256; j++) f[j] = f[j] * 3303 % Q;
}

static void mul_add(poly o, const poly a, const poly b) {
    for (int i = 0; i < 256; i += 2) {
        int gamma = i % 4 ? Q - zetas[64 + i / 4] : zetas[64 + i / 4];
        o[i] = mod(o[i] + a[i] * b[i] + a[i + 1] * b[i + 1] % Q * gamma);
        o[i + 1] = mod(o[i + 1] + a[i] * b[i + 1] + a[i + 1] * b[i]);
    }
}

// Coefficient 4i+a of polynomial m comes from nibble 16i+4m+a.
static void noise_vector(poly v[4], const u8 b[512]) {
    for (int m = 0; m < 4; m++)
        for (int c = 0; c < 256; c++) v[m][c] = mod(cbd(nibble(b, c / 4 * 16 + 4 * m + c % 4)));
}

static void pack(u8 *o, const i16 *x, int n, int bits) {
    memset(o, 0, n * bits / 8);
    for (int i = 0; i < n * bits; i++) o[i / 8] |= (x[i / bits] >> i % bits & 1) << i % 8;
}

static void unpack(i16 *x, const u8 *in, int n, int bits) {
    memset(x, 0, n * sizeof *x);
    for (int i = 0; i < n * bits; i++) x[i / bits] |= (in[i / 8] >> i % 8 & 1) << i % bits;
}

void ref_setup(const params *p) { P = p; }

ref_wallet *ref_open(const u8 dt[32], u32 g) {
    ref_wallet *w = malloc(sizeof *w);
    w->g = g, w->s = malloc(g * sizeof *w->s);
    w->ek = malloc(g * EK_BYTES), w->h = malloc(g * 32);
    memcpy(w->dt, dt, 32), kem_seed(w->sd, dt);
    for (u32 j = 0; j < g; j++) {
        u8 b[1024];
        poly t[4];
        keyed(b, 1024, w->sd, (const u8[]){1, j & 255, j >> 8}, 3);
        noise_vector(w->s[j], b), noise_vector(t, b + 512);
        for (int m = 0; m < 4; m++) ntt(w->s[j][m]), ntt(t[m]);
        for (int l = 0; l < 4; l++)
            for (int m = 0; m < 4; m++) mul_add(t[l], P->A[l][m], w->s[j][m]);
        pack(w->ek[j], t[0], 1024, 12);
        keyed(w->h[j], 32, P->k_ek, w->ek[j], EK_BYTES);
    }
    return w;
}

void ref_close(ref_wallet *w) { free(w->s), free(w->ek), free(w->h), free(w); }

void ref_addr(address *a, const ref_wallet *w, const u8 d[16]) {
    memcpy(a->d, d, 16), kem_tag(a->sg, w->dt, d);
    memcpy(a->ek, w->ek[kem_scope(w->sd, d, w->g)], EK_BYTES);
}

static void make_u(u8 *out, poly r[4], const u8 coin[1024]) {
    poly e1[4], u[4] = {{0}};
    noise_vector(r, coin), noise_vector(e1, coin + 512);
    for (int m = 0; m < 4; m++) ntt(r[m]);
    for (int l = 0; l < 4; l++) {
        for (int m = 0; m < 4; m++) mul_add(u[l], P->A[m][l], r[m]);
        intt(u[l]);
        for (int c = 0; c < 256; c++) u[l][c] = round10(mod(u[l][c] + e1[l][c] + P->zu[l][c]));
    }
    pack(out, u[0], 1024, 10);
}

static void make_pad(u8 pad[128], const u8 h[32], const u8 nu[32]) {
    u8 in[64];
    memcpy(in, h, 32), memcpy(in + 32, nu, 32);
    keyed(pad, 128, P->k_pad, in, 64);
}

void ref_enc(u8 ct[CT_BYTES], const address *a, const u8 mu[32], const u8 ad[32]) {
    u8 h[32], in[144], coin[COIN_BYTES], nu[32], pad[128];
    poly r[4], t[4], v = {0};
    u64 code[4];
    keyed(h, 32, P->k_ek, a->ek, EK_BYTES);
    coin_input(in, mu, ad, a->d, a->sg, h);
    keyed(coin, COIN_BYTES, P->k_coin, in, 144);
    make_u(ct, r, coin);
    kem_nu(nu, P, ad, ct), make_pad(pad, h, nu), code_encode(code, mu);
    unpack(t[0], a->ek, 1024, 12);
    for (int m = 0; m < 4; m++) mul_add(v, t[m], r[m]);
    intt(v);
    for (int c = 0; c < 256; c++) {
        int x = mod(v[c] + cbd(nibble(coin + 1024, c)) + P->zv[c]);
        int bit = code[c / 64] >> c % 64 & 1;
        v[c] = (round4(x, nibble(coin + 1152, c)) + 8 * bit + pad_of(pad, c)) % 16;
    }
    pack(ct + U_BYTES, v, 256, 4);
    kem_mask(ct + U_BYTES + V_BYTES, P, mu, ad, a->d);
}

void ref_fill(u8 ct[CT_BYTES], const u8 seed[32]) {
    u8 coin[1024 + V_BYTES + X_BYTES];
    poly r[4];
    keyed(coin, sizeof coin, P->k_fill, seed, 32);
    make_u(ct, r, coin);
    memcpy(ct + U_BYTES, coin + 1024, V_BYTES + X_BYTES);
}

// The scores of key j on every fourth coefficient and on all, and its hard decisions.
static void score(u32 *s64, u32 *s256, u64 bits[4], const ref_wallet *w, u32 j, poly u[4],
                  const u8 *v, const u8 nu[32]) {
    poly y = {0};
    u8 pad[128];
    make_pad(pad, w->h[j], nu);
    for (int m = 0; m < 4; m++) mul_add(y, w->s[j][m], u[m]);
    intt(y);
    *s64 = *s256 = 0, memset(bits, 0, 32);
    for (int c = 0; c < 256; c++) {
        int yc = y[c] + P->zv[c], k = (nibble(v, c) - pad_of(pad, c)) & 15;
        int e = centered(2 * yc - decompress(k % 8, 3));
        *s256 += e * e, *s64 += c % 4 ? 0 : e * e;
        bits[c / 64] |= (u64)(abs(centered(yc - decompress(k, 4))) > BIT_THRESHOLD) << c % 64;
    }
}

static void dec_one(opened *o, trace *t, const ref_wallet *w, const u8 *ct, const u8 ad[32]) {
    static u32 s64[MAX_KEYS], s256[MAX_KEYS];
    static u64 bits[MAX_KEYS][4];
    u8 nu[32], again[CT_BYTES], taken[MAX_KEYS] = {0};
    poly u[4];
    address a;
    unpack(u[0], ct, 1024, 10);
    for (int m = 0; m < 4; m++) {
        for (int c = 0; c < 256; c++) u[m][c] = mod(decompress(u[m][c], 10) - P->zu[m][c]);
        ntt(u[m]);
    }
    kem_nu(nu, P, ad, ct);
    for (u32 j = 0; j < w->g; j++) score(s64 + j, s256 + j, bits[j], w, j, u, ct + U_BYTES, nu);
    for (int f = 0; f < 4; f++) {
        u32 least = w->g;
        for (u32 j = 0; j < w->g; j++)
            if (!taken[j] && (least == w->g || s64[j] < s64[least])) least = j;
        taken[least] = 1, t->finalist[f] = least;
        t->score64[f] = s64[least], t->score256[f] = s256[least];
    }
    t->best = 0;
    for (u32 f = 1; f < 4; f++)
        if (t->score256[f] < t->score256[t->best]) t->best = f;
    u32 j = t->finalist[t->best];
    code_decode(t->mu, bits[j]);
    kem_mask(a.d, P, t->mu, ad, ct + U_BYTES + V_BYTES);
    kem_tag(a.sg, w->dt, a.d), memcpy(a.ek, w->ek[j], EK_BYTES);
    ref_enc(again, &a, t->mu, ad);
    memset(o, 0, sizeof *o);
    if (!memcmp(again, ct, CT_BYTES) && kem_scope(w->sd, a.d, w->g) == j)
        o->ok = 1, memcpy(o->d, a.d, 16), memcpy(o->mu, t->mu, 32);
}

void ref_dec(opened *o, trace *t, const ref_wallet *w, const u8 *ct, const u8 *ad, size_t n) {
    trace own;
    for (size_t i = 0; i < n; i++)
        dec_one(o + i, t ? t + i : &own, w, ct + i * CT_BYTES, ad + i * 32);
}
