// Parameters, hashes and the binary code, shared by all implementations.
#include <string.h>
#include "../../../shared/keccakf.h"
#include "blake3.h"
#include "kem.h"

i16 zetas[128];

// SampleNTT of FIPS 203: 256 uniform residues from SHAKE128(rho, j, i).
static void sample_uniform(i16 out[256], const u8 rho[32], u8 j, u8 i) {
    u64 s[25] = {0};
    u8 *b = (u8 *)s;
    memcpy(b, rho, 32);
    b[32] = j, b[33] = i, b[34] = 0x1f, b[167] ^= 0x80;
    for (int n = 0; n < 256;) {
        keccak_f1600(s);
        for (int k = 0; k < 168 && n < 256; k += 3) {
            int d1 = b[k] | (b[k + 1] & 15) << 8, d2 = b[k + 1] >> 4 | b[k + 2] << 4;
            if (d1 < Q) out[n++] = d1;
            if (d2 < Q && n < 256) out[n++] = d2;
        }
    }
}

static void tag_key(u8 k[32], const char *context) {
    blake3_hasher h;
    blake3_hasher_init_derive_key(&h, context);
    blake3_hasher_finalize(&h, k, 32);
}

void params_init(params *p, const u8 rho[32]) {
    for (int i = 0; i < 128; i++) {
        int r = 0, z = 1;
        for (int b = 0; b < 7; b++) r |= (i >> b & 1) << (6 - b);
        while (r--) z = z * 17 % Q;
        zetas[i] = z;
    }
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) sample_uniform(p->A[i][j], rho, j, i);
        sample_uniform(p->zu[i], rho, i, 4);
    }
    sample_uniform(p->zv, rho, 4, 4);
    tag_key(p->k_ek, "many-key KEM ek"), tag_key(p->k_coin, "many-key KEM coin");
    tag_key(p->k_nu, "many-key KEM nu"), tag_key(p->k_pad, "many-key KEM pad");
    tag_key(p->k_mask, "many-key KEM mask"), tag_key(p->k_fill, "many-key KEM fill");
}

void keyed(u8 *out, size_t n, const u8 key[32], const u8 *in, size_t len) {
    blake3_hasher h;
    blake3_hasher_init_keyed(&h, key);
    blake3_hasher_update(&h, in, len);
    blake3_hasher_finalize(&h, out, n);
}

static void keyed_d(u8 *out, size_t n, const u8 key[32], u8 tag, const u8 d[16]) {
    u8 in[17] = {tag};
    memcpy(in + 1, d, 16);
    keyed(out, n, key, in, 17);
}

void kem_seed(u8 sd[32], const u8 dt[32]) { keyed(sd, 32, dt, (const u8[]){3}, 1); }

void kem_tag(u8 sg[32], const u8 dt[32], const u8 d[16]) { keyed_d(sg, 32, dt, 4, d); }

u32 kem_scope(const u8 sd[32], const u8 d[16], u32 g) {
    u8 o[2];
    keyed_d(o, 2, sd, 2, d);
    return (o[0] | o[1] << 8) & (g - 1);
}

void kem_nu(u8 nu[32], const params *p, const u8 ad[32], const u8 *u) {
    u8 in[32 + U_BYTES];
    memcpy(in, ad, 32), memcpy(in + 32, u, U_BYTES);
    keyed(nu, 32, p->k_nu, in, sizeof in);
}

void kem_mask(u8 out[16], const params *p, const u8 mu[32], const u8 ad[32], const u8 in[16]) {
    u8 x[64], m[16];
    memcpy(x, mu, 32), memcpy(x + 32, ad, 32);
    keyed(m, 16, p->k_mask, x, 64);
    for (int i = 0; i < 16; i++) out[i] = in[i] ^ m[i];
}

void coin_input(u8 in[144], const u8 mu[32], const u8 ad[32], const u8 d[16], const u8 sg[32],
                const u8 h[32]) {
    memcpy(in, mu, 32), memcpy(in + 32, ad, 32), memcpy(in + 64, d, 16);
    memcpy(in + 80, sg, 32), memcpy(in + 112, h, 32);
}

// The extended Hamming code [256,247,4]. Positions 0, 1, 2, 4, ..., 128 hold the checks.
static const u64 DATA[4] = {~0x100010117ull, ~1ull, ~1ull, ~0ull};

void seed_canonical(u8 mu[32]) {
    u64 w[4];
    memcpy(w, mu, 32);
    for (int i = 0; i < 4; i++) w[i] &= DATA[i];
    memcpy(mu, w, 32);
}

static u64 parity(u64 x) {
    for (int s = 32; s; s >>= 1) x ^= x >> s;
    return x & 1;
}

// The XOR of the positions of the set bits, with the parity of their number as bit 8.
static u32 syndrome(const u64 w[4]) {
    static const u64 M[6] = {0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
                             0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000};
    u64 all = w[0] ^ w[1] ^ w[2] ^ w[3];
    u32 s = parity(w[1] ^ w[3]) << 6 | parity(w[2] ^ w[3]) << 7 | parity(all) << 8;
    for (int b = 0; b < 6; b++) s |= parity(all & M[b]) << b;
    return s;
}

void code_encode(u64 c[4], const u8 mu[32]) {
    memcpy(c, mu, 32);
    u64 s = syndrome(c);
    for (int b = 0; b < 6; b++) c[0] |= (s >> b & 1) << (1 << b);
    c[1] |= s >> 6 & 1, c[2] |= s >> 7 & 1;
    c[0] |= parity(s);
}

void code_decode(u8 mu[32], const u64 bits[4]) {
    u64 w[4], s = syndrome(bits), flip = (s >> 8) << (s & 63);
    for (u64 i = 0; i < 4; i++) {
        u64 here = ((((s >> 6 & 3) ^ i) - 1) >> 63) * ~0ull;
        w[i] = (bits[i] ^ (flip & here)) & DATA[i];
    }
    memcpy(mu, w, 32);
}

int ek_valid(const u8 ek[EK_BYTES]) {
    int ok = 1;
    for (int k = 0; k < EK_BYTES; k += 3)
        ok &= ((ek[k] | (ek[k + 1] & 15) << 8) < Q) & ((ek[k + 1] >> 4 | ek[k + 2] << 4) < Q);
    return ok;
}
