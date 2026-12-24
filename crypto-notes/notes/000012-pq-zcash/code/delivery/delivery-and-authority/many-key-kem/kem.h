// The many-key KEM of Appendix B.5: sizes, shared parameters and the three implementations.
#pragma once
#include <stddef.h>
#include <stdint.h>

enum { Q = 3329, EK_BYTES = 1536, U_BYTES = 1280, V_BYTES = 128, X_BYTES = 16,
       CT_BYTES = U_BYTES + V_BYTES + X_BYTES, COIN_BYTES = 1280, MAX_KEYS = 4096,
       ROUND_OFFSET = 1657, BIT_THRESHOLD = 832, BATCH = 4 };

typedef uint8_t u8;
typedef int16_t i16;
typedef int32_t i32;
typedef uint32_t u32;
typedef uint64_t u64;

// What the network shares: the matrix in the NTT form of FIPS 203, the dithers, the hash keys.
typedef struct {
    i16 A[4][4][256], zu[4][256], zv[256];
    u8 k_ek[32], k_coin[32], k_nu[32], k_pad[32], k_mask[32], k_fill[32];
} params;

typedef struct { u8 d[16], sg[32], ek[EK_BYTES]; } address;

// The outcome of a trial. On rejection ok, d and mu are zero.
typedef struct { u32 ok; u8 d[16], mu[32]; } opened;

// Intermediate values of a trial, which the tests compare across implementations.
typedef struct { u32 finalist[4], score64[4], score256[4], best; u8 mu[32]; } trace;

extern i16 zetas[128];  // 17^bitrev(i), as in FIPS 203

void params_init(params *p, const u8 rho[32]);
void keyed(u8 *out, size_t n, const u8 key[32], const u8 *in, size_t len);
void kem_seed(u8 sd[32], const u8 dt[32]);
void kem_tag(u8 sg[32], const u8 dt[32], const u8 d[16]);
u32 kem_scope(const u8 sd[32], const u8 d[16], u32 g);
void kem_nu(u8 nu[32], const params *p, const u8 ad[32], const u8 *u);
void kem_mask(u8 out[16], const params *p, const u8 mu[32], const u8 ad[32], const u8 in[16]);
void coin_input(u8 in[144], const u8 mu[32], const u8 ad[32], const u8 d[16], const u8 sg[32],
                const u8 h[32]);
void seed_canonical(u8 mu[32]);
void code_encode(u64 c[4], const u8 mu[32]);
void code_decode(u8 mu[32], const u64 bits[4]);
int ek_valid(const u8 ek[EK_BYTES]);

#define KEM_API(n)                                                                             \
    typedef struct n##_wallet n##_wallet;                                                      \
    void n##_setup(const params *p);                                                           \
    n##_wallet *n##_open(const u8 dt[32], u32 g);                                              \
    void n##_close(n##_wallet *w);                                                             \
    void n##_addr(address *a, const n##_wallet *w, const u8 d[16]);                            \
    void n##_enc(u8 ct[CT_BYTES], const address *a, const u8 mu[32], const u8 ad[32]);         \
    void n##_fill(u8 ct[CT_BYTES], const u8 seed[32]);                                         \
    /* n trials; ct and ad are arrays of n entries, and t may be null */                       \
    void n##_dec(opened *o, trace *t, const n##_wallet *w, const u8 *ct, const u8 *ad, size_t n);

KEM_API(ref)
KEM_API(avx2)
KEM_API(avx512)
