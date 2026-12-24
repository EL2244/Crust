#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline __attribute__((always_inline)) int opaque(int n) {
  __asm__("" : "+r"(n));
  return n;
}
void fastpq_keccak_seed4_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_168_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_clear_portable(uint64_t *s, size_t mask); void fastpq_keccak_run1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run3_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run4_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run8_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_chain1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, size_t count); void fastpq_keccak_chain2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count); void fastpq_keccak_one_portable(uint64_t s[25]); void fastpq_keccak_one136_portable(uint64_t s[25], const uint8_t *in, size_t count); void fastpq_keccak_one168_portable(uint64_t s[25], const uint8_t *in, size_t count);
typedef struct { __attribute__((aligned(64))) int16_t c[288]; } kem_poly;
typedef struct { __attribute__((aligned(64))) int16_t c[512]; } kem_factor;
size_t fastpq_kem_sample_portable(kem_poly *a, const uint8_t *bytes, size_t blocks, size_t count); void fastpq_kem_prepare_portable(kem_factor *b, const kem_poly *a); void fastpq_kem_pack12_portable(uint8_t bytes[384], const kem_poly *a); size_t fastpq_kem_unpack12_portable(kem_poly *a, const uint8_t bytes[384]); void fastpq_kem_noise_ntt2_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare2_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_ntt3_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare3_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt10_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare10_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt11_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare11_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_key_row2_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select2_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt2_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row3_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select3_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt3_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row4_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select4_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt4_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp);
uint64_t fastpq_edge_enter_x86(void), fastpq_edge_enter_dit(void), fastpq_edge_enter_dit_sb(void);
int fastpq_edge_leave_avx2(uint64_t saved, int result), fastpq_edge_leave_avx512(uint64_t saved, int result);
int fastpq_edge_leave_sse2(uint64_t saved, int result);
int fastpq_edge_leave_dit(uint64_t saved, int result), fastpq_edge_leave_neon(uint64_t saved, int result);
void fastpq_edge_wipe_avx2(void *p, size_t bytes), fastpq_edge_wipe_avx512(void *p, size_t bytes);
void fastpq_edge_wipe_neon(void *p, size_t bytes), fastpq_edge_wipe_portable(void *p, size_t bytes);
void fastpq_edge_clear_portable(size_t kib);
void fastpq_edge_copy_avx2(void *to, const void *from, size_t bytes), fastpq_edge_copy_neon(void *to, const void *from, size_t bytes);
enum { FASTPQ_PORTABLE, FASTPQ_AVX2, FASTPQ_AVX512Y, FASTPQ_AVX512, FASTPQ_NEON, FASTPQ_SHA3, FASTPQ_APPLE, FASTPQ_ZEN, FASTPQ_V2, FASTPQ_DIT = 256, FASTPQ_SB = 512 };
unsigned fastpq_cpu(void);
typedef struct {
  __attribute__((aligned(64))) uint64_t state[25];
  unsigned cpu, rate, at, domain, squeezing;
} fastpq_sha3;
void fastpq_sha3_224_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_sha3_256_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_sha3_384_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_sha3_512_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_shake128_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_shake256_init(unsigned cpu, fastpq_sha3 *h);
void fastpq_sha3_absorb(fastpq_sha3 *h, const uint8_t *in, size_t length);
void fastpq_sha3_squeeze(fastpq_sha3 *h, uint8_t *out, size_t length);
enum { FASTPQ_MLKEM512_EK = 800, FASTPQ_MLKEM512_DK = 1632, FASTPQ_MLKEM512_CT = 768 }; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 2 * (2 + 1) + 64]; } fastpq_mlkem512_ek; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 2 * (2 + 1) + 1024 * 2 + 128]; } fastpq_mlkem512_dk; void fastpq_mlkem512_keygen(unsigned cpu, uint8_t ek[800], uint8_t dk[1632], const uint8_t seed[64]); int fastpq_mlkem512_encaps(unsigned cpu, uint8_t ct[768], uint8_t key[32], const uint8_t ek[800], const uint8_t m[32]); int fastpq_mlkem512_decaps(unsigned cpu, uint8_t key[32], const uint8_t ct[768], const uint8_t dk[1632]); int fastpq_mlkem512_prepare_ek(unsigned cpu, fastpq_mlkem512_ek *p, const uint8_t ek[800]); int fastpq_mlkem512_prepare_dk(unsigned cpu, fastpq_mlkem512_dk *p, const uint8_t dk[1632]); void fastpq_mlkem512_keygen_prepared(unsigned cpu, uint8_t ek[800], fastpq_mlkem512_dk *p, const uint8_t seed[64]); int fastpq_mlkem512_encaps_prepared(uint8_t ct[768], uint8_t key[32], const fastpq_mlkem512_ek *p, const uint8_t m[32]); int fastpq_mlkem512_decaps_prepared(uint8_t key[32], const uint8_t ct[768], const fastpq_mlkem512_dk *p);
enum { FASTPQ_MLKEM768_EK = 1184, FASTPQ_MLKEM768_DK = 2400, FASTPQ_MLKEM768_CT = 1088 }; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 3 * (3 + 1) + 64]; } fastpq_mlkem768_ek; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 3 * (3 + 1) + 1024 * 3 + 128]; } fastpq_mlkem768_dk; void fastpq_mlkem768_keygen(unsigned cpu, uint8_t ek[1184], uint8_t dk[2400], const uint8_t seed[64]); int fastpq_mlkem768_encaps(unsigned cpu, uint8_t ct[1088], uint8_t key[32], const uint8_t ek[1184], const uint8_t m[32]); int fastpq_mlkem768_decaps(unsigned cpu, uint8_t key[32], const uint8_t ct[1088], const uint8_t dk[2400]); int fastpq_mlkem768_prepare_ek(unsigned cpu, fastpq_mlkem768_ek *p, const uint8_t ek[1184]); int fastpq_mlkem768_prepare_dk(unsigned cpu, fastpq_mlkem768_dk *p, const uint8_t dk[2400]); void fastpq_mlkem768_keygen_prepared(unsigned cpu, uint8_t ek[1184], fastpq_mlkem768_dk *p, const uint8_t seed[64]); int fastpq_mlkem768_encaps_prepared(uint8_t ct[1088], uint8_t key[32], const fastpq_mlkem768_ek *p, const uint8_t m[32]); int fastpq_mlkem768_decaps_prepared(uint8_t key[32], const uint8_t ct[1088], const fastpq_mlkem768_dk *p);
enum { FASTPQ_MLKEM1024_EK = 1568, FASTPQ_MLKEM1024_DK = 3168, FASTPQ_MLKEM1024_CT = 1568 }; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 4 * (4 + 1) + 64]; } fastpq_mlkem1024_ek; typedef struct { __attribute__((aligned(64))) uint8_t bytes[576 * 4 * (4 + 1) + 1024 * 4 + 128]; } fastpq_mlkem1024_dk; void fastpq_mlkem1024_keygen(unsigned cpu, uint8_t ek[1568], uint8_t dk[3168], const uint8_t seed[64]); int fastpq_mlkem1024_encaps(unsigned cpu, uint8_t ct[1568], uint8_t key[32], const uint8_t ek[1568], const uint8_t m[32]); int fastpq_mlkem1024_decaps(unsigned cpu, uint8_t key[32], const uint8_t ct[1568], const uint8_t dk[3168]); int fastpq_mlkem1024_prepare_ek(unsigned cpu, fastpq_mlkem1024_ek *p, const uint8_t ek[1568]); int fastpq_mlkem1024_prepare_dk(unsigned cpu, fastpq_mlkem1024_dk *p, const uint8_t dk[3168]); void fastpq_mlkem1024_keygen_prepared(unsigned cpu, uint8_t ek[1568], fastpq_mlkem1024_dk *p, const uint8_t seed[64]); int fastpq_mlkem1024_encaps_prepared(uint8_t ct[1568], uint8_t key[32], const fastpq_mlkem1024_ek *p, const uint8_t m[32]); int fastpq_mlkem1024_decaps_prepared(uint8_t key[32], const uint8_t ct[1568], const fastpq_mlkem1024_dk *p);
int fastpq_mldsa_mu(unsigned cpu, uint8_t mu[64], const uint8_t tr[64], int domain, const uint8_t *context, size_t context_len,
                    const uint8_t *message, size_t len);
enum { FASTPQ_MLDSA44_PK = 1312, FASTPQ_MLDSA44_SK = 2560, FASTPQ_MLDSA44_SIG = 2420 }; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 4 * 4 + 832 * (4 + 4) + 1664 * 4]; } fastpq_mldsa44_signer; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 4 * 4 + 1664 * 4]; } fastpq_mldsa44_verifier; int fastpq_mldsa44_keygen(unsigned cpu, uint8_t pk[1312], uint8_t sk[2560], const uint8_t seed[32]); int fastpq_mldsa44_sign(unsigned cpu, uint8_t sig[2420], const uint8_t sk[2560], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa44_sign_mu(unsigned cpu, uint8_t sig[2420], const uint8_t sk[2560], const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa44_verify(unsigned cpu, const uint8_t pk[1312], const uint8_t sig[2420], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa44_verify_mu(unsigned cpu, const uint8_t pk[1312], const uint8_t sig[2420], const uint8_t mu[64]); int fastpq_mldsa44_prepare_sk(unsigned cpu, fastpq_mldsa44_signer *key, const uint8_t sk[2560]); int fastpq_mldsa44_keygen_prepared(unsigned cpu, uint8_t pk[1312], fastpq_mldsa44_signer *key, const uint8_t seed[32]); int fastpq_mldsa44_sign_prepared(uint8_t sig[2420], const fastpq_mldsa44_signer *key, const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa44_sign_prepared_mu(uint8_t sig[2420], const fastpq_mldsa44_signer *key, const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa44_prepare_pk(unsigned cpu, fastpq_mldsa44_verifier *key, const uint8_t pk[1312]); int fastpq_mldsa44_verify_prepared(const fastpq_mldsa44_verifier *key, const uint8_t sig[2420], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa44_verify_prepared_mu(const fastpq_mldsa44_verifier *key, const uint8_t sig[2420], const uint8_t mu[64]);
enum { FASTPQ_MLDSA65_PK = 1952, FASTPQ_MLDSA65_SK = 4032, FASTPQ_MLDSA65_SIG = 3309 }; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 6 * 5 + 832 * (6 + 5) + 1664 * 6]; } fastpq_mldsa65_signer; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 6 * 5 + 1664 * 6]; } fastpq_mldsa65_verifier; int fastpq_mldsa65_keygen(unsigned cpu, uint8_t pk[1952], uint8_t sk[4032], const uint8_t seed[32]); int fastpq_mldsa65_sign(unsigned cpu, uint8_t sig[3309], const uint8_t sk[4032], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa65_sign_mu(unsigned cpu, uint8_t sig[3309], const uint8_t sk[4032], const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa65_verify(unsigned cpu, const uint8_t pk[1952], const uint8_t sig[3309], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa65_verify_mu(unsigned cpu, const uint8_t pk[1952], const uint8_t sig[3309], const uint8_t mu[64]); int fastpq_mldsa65_prepare_sk(unsigned cpu, fastpq_mldsa65_signer *key, const uint8_t sk[4032]); int fastpq_mldsa65_keygen_prepared(unsigned cpu, uint8_t pk[1952], fastpq_mldsa65_signer *key, const uint8_t seed[32]); int fastpq_mldsa65_sign_prepared(uint8_t sig[3309], const fastpq_mldsa65_signer *key, const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa65_sign_prepared_mu(uint8_t sig[3309], const fastpq_mldsa65_signer *key, const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa65_prepare_pk(unsigned cpu, fastpq_mldsa65_verifier *key, const uint8_t pk[1952]); int fastpq_mldsa65_verify_prepared(const fastpq_mldsa65_verifier *key, const uint8_t sig[3309], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa65_verify_prepared_mu(const fastpq_mldsa65_verifier *key, const uint8_t sig[3309], const uint8_t mu[64]);
enum { FASTPQ_MLDSA87_PK = 2592, FASTPQ_MLDSA87_SK = 4896, FASTPQ_MLDSA87_SIG = 4627 }; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 8 * 7 + 832 * (8 + 7) + 1664 * 8]; } fastpq_mldsa87_signer; typedef struct { __attribute__((aligned(64))) uint8_t opaque[128 + 1024 * 8 * 7 + 1664 * 8]; } fastpq_mldsa87_verifier; int fastpq_mldsa87_keygen(unsigned cpu, uint8_t pk[2592], uint8_t sk[4896], const uint8_t seed[32]); int fastpq_mldsa87_sign(unsigned cpu, uint8_t sig[4627], const uint8_t sk[4896], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa87_sign_mu(unsigned cpu, uint8_t sig[4627], const uint8_t sk[4896], const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa87_verify(unsigned cpu, const uint8_t pk[2592], const uint8_t sig[4627], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa87_verify_mu(unsigned cpu, const uint8_t pk[2592], const uint8_t sig[4627], const uint8_t mu[64]); int fastpq_mldsa87_prepare_sk(unsigned cpu, fastpq_mldsa87_signer *key, const uint8_t sk[4896]); int fastpq_mldsa87_keygen_prepared(unsigned cpu, uint8_t pk[2592], fastpq_mldsa87_signer *key, const uint8_t seed[32]); int fastpq_mldsa87_sign_prepared(uint8_t sig[4627], const fastpq_mldsa87_signer *key, const uint8_t *message, size_t len, const uint8_t *context, size_t context_len, const uint8_t rnd[32]); int fastpq_mldsa87_sign_prepared_mu(uint8_t sig[4627], const fastpq_mldsa87_signer *key, const uint8_t mu[64], const uint8_t rnd[32]); int fastpq_mldsa87_prepare_pk(unsigned cpu, fastpq_mldsa87_verifier *key, const uint8_t pk[2592]); int fastpq_mldsa87_verify_prepared(const fastpq_mldsa87_verifier *key, const uint8_t sig[4627], const uint8_t *message, size_t len, const uint8_t *context, size_t context_len); int fastpq_mldsa87_verify_prepared_mu(const fastpq_mldsa87_verifier *key, const uint8_t sig[4627], const uint8_t mu[64]);

typedef uint8_t *out;
typedef const uint8_t *in;

void fastpq_keccak_seed4_72_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_136_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_168_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_72_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_136_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_clear_avx512y(uint64_t *s, size_t mask); void fastpq_keccak_run1_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run2_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run3_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run4_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run8_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_chain1_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, size_t count); void fastpq_keccak_chain2_avx512y(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count); void fastpq_keccak_one_avx512y(uint64_t s[25]); void fastpq_keccak_one136_avx512y(uint64_t s[25], const uint8_t *in, size_t count); void fastpq_keccak_one168_avx512y(uint64_t s[25], const uint8_t *in, size_t count);
void fastpq_keccak_seed4_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail);
void fastpq_keccak_seed8_avx512y(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail);
static const __attribute__((aligned(64))) uint64_t nothing[17];
static void keccak_one(uint64_t s[25]) { fastpq_keccak_one136_avx512y(s, (const uint8_t *)nothing, 1); }
size_t fastpq_kem_sample_avx512y(kem_poly *a, const uint8_t *bytes, size_t blocks, size_t count); void fastpq_kem_prepare_avx512y(kem_factor *b, const kem_poly *a); void fastpq_kem_pack12_avx512y(uint8_t bytes[384], const kem_poly *a); size_t fastpq_kem_unpack12_avx512y(kem_poly *a, const uint8_t bytes[384]); void fastpq_kem_noise_ntt2_avx512y(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare2_avx512y(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_ntt3_avx512y(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare3_avx512y(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt10_avx512y(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare10_avx512y(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt11_avx512y(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare11_avx512y(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_key_row2_avx512y(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select2_avx512y(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u2_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v2_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt2_avx512y(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row3_avx512y(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select3_avx512y(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u3_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v3_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt3_avx512y(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row4_avx512y(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select4_avx512y(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u4_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v4_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt4_avx512y(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp);
void fastpq_kem_key_row_avx512y(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const kem_poly *e, size_t k);
void fastpq_kem_select_avx512y(uint8_t *out, const uint8_t *key, const uint8_t *other, const uint8_t *c, const uint8_t *c2, size_t size);
static inline __attribute__((always_inline)) void key_row2(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const kem_poly *e) { fastpq_kem_key_row_avx512y(bytes, a, b, e, 2); } static inline __attribute__((always_inline)) void select2(uint8_t *out, const uint8_t *key, const uint8_t *other, const uint8_t *c, const uint8_t *c2) { fastpq_kem_select_avx512y(out, key, other, c, c2, 768); } static inline __attribute__((always_inline)) void key_row3(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const kem_poly *e) { fastpq_kem_key_row_avx512y(bytes, a, b, e, 3); } static inline __attribute__((always_inline)) void select3(uint8_t *out, const uint8_t *key, const uint8_t *other, const uint8_t *c, const uint8_t *c2) { fastpq_kem_select_avx512y(out, key, other, c, c2, 1088); } static inline __attribute__((always_inline)) void key_row4(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const kem_poly *e) { fastpq_kem_key_row_avx512y(bytes, a, b, e, 4); } static inline __attribute__((always_inline)) void select4(uint8_t *out, const uint8_t *key, const uint8_t *other, const uint8_t *c, const uint8_t *c2) { fastpq_kem_select_avx512y(out, key, other, c, c2, 1568); }
void fastpq_kem_bytes2_avx512y(kem_poly *out, const void *in); void fastpq_kem_bytes3_avx512y(kem_poly *out, const void *in); void fastpq_kem_bytes16_avx512y(kem_poly *out, const void *in); void fastpq_kem_widen2_avx512y(kem_poly *out, const void *in); void fastpq_kem_widen3_avx512y(kem_poly *out, const void *in); void fastpq_kem_unpack10_avx512y(kem_poly *out, const void *in); void fastpq_kem_unpack11_avx512y(kem_poly *out, const void *in);
void fastpq_kem_forward_avx512y(kem_poly *out, const void *in);
void fastpq_kem_row_inverse_avx512y(kem_poly *tmp, const kem_poly *a, const kem_factor *b, size_t k);
void fastpq_kem_compress10_avx512y(uint8_t *bytes, const kem_poly *tmp, const uint8_t *m); void fastpq_kem_compress11_avx512y(uint8_t *bytes, const kem_poly *tmp, const uint8_t *m); void fastpq_kem_compress4_avx512y(uint8_t *bytes, const kem_poly *tmp, const uint8_t *m); void fastpq_kem_compress5_avx512y(uint8_t *bytes, const kem_poly *tmp, const uint8_t *m);
void fastpq_kem_recover4_avx512y(uint8_t *m, const uint8_t *v, kem_poly *tmp), fastpq_kem_recover5_avx512y(uint8_t *m, const uint8_t *v, kem_poly *tmp);

void fastpq_sha3_absorb_avx512y (fastpq_sha3 *h, in m, size_t n); void fastpq_sha3_squeeze_avx512y (fastpq_sha3 *h, out m, size_t n); void fastpq_mlkem512_keygen_avx512y (out ek, out dk, in seed); int fastpq_mlkem512_encaps_avx512y (out ct, out key, in ek, in m); int fastpq_mlkem512_decaps_avx512y (out key, in ct, in dk); int fastpq_mlkem512_prepare_ek_avx512y (fastpq_mlkem512_ek *p, in ek); int fastpq_mlkem512_prepare_dk_avx512y (fastpq_mlkem512_dk *p, in dk); void fastpq_mlkem512_keygen_prepared_avx512y (out ek, fastpq_mlkem512_dk *p, in seed); void fastpq_mlkem512_encaps_prepared_avx512y (out ct, out key, const fastpq_mlkem512_ek *p, in m); void fastpq_mlkem512_decaps_prepared_avx512y (out key, in ct, const fastpq_mlkem512_dk *p); void fastpq_mlkem768_keygen_avx512y (out ek, out dk, in seed); int fastpq_mlkem768_encaps_avx512y (out ct, out key, in ek, in m); int fastpq_mlkem768_decaps_avx512y (out key, in ct, in dk); int fastpq_mlkem768_prepare_ek_avx512y (fastpq_mlkem768_ek *p, in ek); int fastpq_mlkem768_prepare_dk_avx512y (fastpq_mlkem768_dk *p, in dk); void fastpq_mlkem768_keygen_prepared_avx512y (out ek, fastpq_mlkem768_dk *p, in seed); void fastpq_mlkem768_encaps_prepared_avx512y (out ct, out key, const fastpq_mlkem768_ek *p, in m); void fastpq_mlkem768_decaps_prepared_avx512y (out key, in ct, const fastpq_mlkem768_dk *p); void fastpq_mlkem1024_keygen_avx512y (out ek, out dk, in seed); int fastpq_mlkem1024_encaps_avx512y (out ct, out key, in ek, in m); int fastpq_mlkem1024_decaps_avx512y (out key, in ct, in dk); int fastpq_mlkem1024_prepare_ek_avx512y (fastpq_mlkem1024_ek *p, in ek); int fastpq_mlkem1024_prepare_dk_avx512y (fastpq_mlkem1024_dk *p, in dk); void fastpq_mlkem1024_keygen_prepared_avx512y (out ek, fastpq_mlkem1024_dk *p, in seed); void fastpq_mlkem1024_encaps_prepared_avx512y (out ct, out key, const fastpq_mlkem1024_ek *p, in m); void fastpq_mlkem1024_decaps_prepared_avx512y (out key, in ct, const fastpq_mlkem1024_dk *p); int fastpq_mldsa_mu_avx512y (out mu, in tr, int domain, in c, size_t cn, in m, size_t n); int fastpq_mldsa44_keygen_avx512y (out pk, out sk, in seed); int fastpq_mldsa44_sign_avx512y (out sig, in sk, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa44_sign_mu_avx512y (out sig, in sk, in mu, in rnd); int fastpq_mldsa44_verify_avx512y (in pk, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa44_verify_mu_avx512y (in pk, in sig, in mu); int fastpq_mldsa44_prepare_sk_avx512y (fastpq_mldsa44_signer *p, in sk); int fastpq_mldsa44_keygen_prepared_avx512y (out pk, fastpq_mldsa44_signer *p, in seed); int fastpq_mldsa44_sign_prepared_avx512y (out sig, const fastpq_mldsa44_signer *p, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa44_sign_prepared_mu_avx512y (out sig, const fastpq_mldsa44_signer *p, in mu, in rnd); int fastpq_mldsa44_prepare_pk_avx512y (fastpq_mldsa44_verifier *p, in pk); int fastpq_mldsa44_verify_prepared_avx512y (const fastpq_mldsa44_verifier *p, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa44_verify_prepared_mu_avx512y (const fastpq_mldsa44_verifier *p, in sig, in mu); int fastpq_mldsa65_keygen_avx512y (out pk, out sk, in seed); int fastpq_mldsa65_sign_avx512y (out sig, in sk, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa65_sign_mu_avx512y (out sig, in sk, in mu, in rnd); int fastpq_mldsa65_verify_avx512y (in pk, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa65_verify_mu_avx512y (in pk, in sig, in mu); int fastpq_mldsa65_prepare_sk_avx512y (fastpq_mldsa65_signer *p, in sk); int fastpq_mldsa65_keygen_prepared_avx512y (out pk, fastpq_mldsa65_signer *p, in seed); int fastpq_mldsa65_sign_prepared_avx512y (out sig, const fastpq_mldsa65_signer *p, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa65_sign_prepared_mu_avx512y (out sig, const fastpq_mldsa65_signer *p, in mu, in rnd); int fastpq_mldsa65_prepare_pk_avx512y (fastpq_mldsa65_verifier *p, in pk); int fastpq_mldsa65_verify_prepared_avx512y (const fastpq_mldsa65_verifier *p, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa65_verify_prepared_mu_avx512y (const fastpq_mldsa65_verifier *p, in sig, in mu); int fastpq_mldsa87_keygen_avx512y (out pk, out sk, in seed); int fastpq_mldsa87_sign_avx512y (out sig, in sk, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa87_sign_mu_avx512y (out sig, in sk, in mu, in rnd); int fastpq_mldsa87_verify_avx512y (in pk, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa87_verify_mu_avx512y (in pk, in sig, in mu); int fastpq_mldsa87_prepare_sk_avx512y (fastpq_mldsa87_signer *p, in sk); int fastpq_mldsa87_keygen_prepared_avx512y (out pk, fastpq_mldsa87_signer *p, in seed); int fastpq_mldsa87_sign_prepared_avx512y (out sig, const fastpq_mldsa87_signer *p, in m, size_t n, in c, size_t cn, in rnd); int fastpq_mldsa87_sign_prepared_mu_avx512y (out sig, const fastpq_mldsa87_signer *p, in mu, in rnd); int fastpq_mldsa87_prepare_pk_avx512y (fastpq_mldsa87_verifier *p, in pk); int fastpq_mldsa87_verify_prepared_avx512y (const fastpq_mldsa87_verifier *p, in sig, in m, size_t n, in c, size_t cn); int fastpq_mldsa87_verify_prepared_mu_avx512y (const fastpq_mldsa87_verifier *p, in sig, in mu);


enum { LONE_AT = 0, SLOTS_AT = 0 };
typedef struct {
  __attribute__((aligned(64))) uint64_t words[SLOTS_AT + 32 * 4];
  uint8_t out[(4 + 1) * 896];
} pool;
static const __attribute__((aligned(64))) uint8_t zeros[5 * 136];
static inline __attribute__((always_inline)) uint64_t word_from(const uint8_t *p) {
  uint64_t w;
  memcpy(&w, p, 8);
  return w;
}
static inline __attribute__((always_inline)) void bytes_from(uint8_t *p, const uint64_t *s, int words) {
  fastpq_edge_copy_avx2(p, s, 8 * (size_t)words);
}
static __attribute__((noinline, unused)) void slot_out(uint64_t lone[25], const uint64_t *s, int j) {
  for (int i = 0; i < 25; i++)
    lone[i] = s[((i) * 4 + (j))];
}
static inline __attribute__((always_inline)) uint64_t seed_word(int i, const uint8_t *seed, uint64_t tail, int words, int rate) {
  return i < words ? word_from(seed + 8 * i) : (i == words ? tail : 0) | (uint64_t)(8 * i + 8 == rate) << 63;
}
static inline __attribute__((always_inline)) void seed_slots(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail, int words, int rate) {
  for (int j = 0; j < 4; j++)
    if (mask >> j & 1) {
      for (int i = 0; i < 25; i++)
        s[((i) * 4 + (j))] = seed_word(i, seed, tail ? tail[j] : 0, words, rate);
    }
}
static inline __attribute__((always_inline)) void seed_lone(uint64_t *s, const uint8_t *seed, uint64_t tail, int words, int rate) {
  for (int i = 0; i < 25; i++)
    s[i] = seed_word(i, seed, tail, words, rate);
}
static __attribute__((noinline, unused)) void seed4_72(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail) { seed_slots(s, mask, seed, tail, 4, 72); } static __attribute__((noinline, unused)) void lone_seed4_72(uint64_t *s, const uint8_t *seed, uint64_t tail) { seed_lone(s, seed, tail, 4, 72); } static __attribute__((noinline, unused)) void seed4_136(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail) { seed_slots(s, mask, seed, tail, 4, 136); } static __attribute__((noinline, unused)) void lone_seed4_136(uint64_t *s, const uint8_t *seed, uint64_t tail) { seed_lone(s, seed, tail, 4, 136); } static __attribute__((noinline, unused)) void seed4_168(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail) { seed_slots(s, mask, seed, tail, 4, 168); } static __attribute__((noinline, unused)) void lone_seed4_168(uint64_t *s, const uint8_t *seed, uint64_t tail) { seed_lone(s, seed, tail, 4, 168); } static __attribute__((noinline, unused)) void seed8_72(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail) { seed_slots(s, mask, seed, tail, 8, 72); } static __attribute__((noinline, unused)) void lone_seed8_72(uint64_t *s, const uint8_t *seed, uint64_t tail) { seed_lone(s, seed, tail, 8, 72); } static __attribute__((noinline, unused)) void seed8_136(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail) { seed_slots(s, mask, seed, tail, 8, 136); } static __attribute__((noinline, unused)) void lone_seed8_136(uint64_t *s, const uint8_t *seed, uint64_t tail) { seed_lone(s, seed, tail, 8, 136); }
static __attribute__((noinline, unused)) void clear_slots(uint64_t *s, size_t mask) { seed_slots(s, mask, 0, 0, 0, 0); }
static inline __attribute__((always_inline)) void pad(uint8_t block[136], const uint8_t *end, size_t length, uint8_t domain) {
  size_t left = length % 136;
  memcpy(block, end - left, left);
  memset(block + left, 0, 136 - left);
  block[left] = domain;
  block[135] |= 0x80;
}
static inline __attribute__((always_inline)) void add_bytes(uint64_t *s, size_t at, const uint8_t *in, size_t n) {
  for (; n > 0 && at % 8; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
  for (; n >= 8; n -= 8, at += 8, in += 8)
    s[at / 8] ^= word_from(in);
  for (; n > 0; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
}
static inline __attribute__((always_inline)) size_t absorb_at(uint64_t *s, size_t rate, size_t at, const uint8_t *in, size_t length) {
  while (length > 0) {
    size_t n = rate - at;
    if (at == 0 && length >= n && (n == 136 || n == 168)) {
      size_t count = length / n < 12 ? length / n : 12;
      (n == 136 ? fastpq_keccak_one136_avx512y : fastpq_keccak_one168_avx512y)(s, in, count);
      n *= count;
    } else {
      n = length < n ? length : n;
      add_bytes(s, at, in, n);
      at += n;
      if (at == rate)
        keccak_one(s), at = 0;
    }
    in += n, length -= n;
  }
  return at;
}
static inline __attribute__((always_inline)) size_t squeeze_at(uint64_t *s, size_t rate, size_t at, uint64_t domain, size_t begun, uint8_t *out, size_t length) {
  if (!begun) {
    s[at / 8] ^= domain << at % 8 * 8;
    s[rate / 8 - 1] ^= (uint64_t)1 << 63;
    at = rate;
  }
  while (length > 0) {
    if (at == rate)
      keccak_one(s), at = 0;
    size_t n = rate - at < length ? rate - at : length;
    memcpy(out, (const uint8_t *)s + at, n);
    at += n, out += n, length -= n;
  }
  return at;
}
void fastpq_sha3_absorb_avx512y(fastpq_sha3 *h, const uint8_t *in, size_t length) {
  size_t at = absorb_at(h->state, h->rate, h->at, in, length);
  h->at = (unsigned)at;
}
void fastpq_sha3_squeeze_avx512y(fastpq_sha3 *h, uint8_t *out, size_t length) {
  size_t at = squeeze_at(h->state, h->rate, h->at, h->domain, h->squeezing, out, length);
  h->at = (unsigned)at, h->squeezing = 1;
}
static __attribute__((noinline, unused)) void kem_more(kem_poly *a, size_t count, const pool *P, size_t slot) {
  __attribute__((aligned(64))) uint64_t lone[25];
  uint8_t bytes[168 + 64];
  slot_out(lone, (P->words + SLOTS_AT), slot);
  while (count < 256) {
    keccak_one(lone);
    bytes_from(bytes, lone, 21);
    count = fastpq_kem_sample_avx512y(a, bytes, 1, count);
  }
}
static inline __attribute__((always_inline)) void kem_entries(kem_poly *matrix, const pool *P, size_t at, uint64_t list) {
  for (int n = 0; n < 8; n++, list >>= 8)
    if (list) {
      size_t count = fastpq_kem_sample_avx512y(matrix + (list >> 4 & 15), (P->out + ((list & 15) - 1) * 896 + (at)), 3, 0);
      if (count < 256)
        kem_more(matrix + (list >> 4 & 15), count, P, (list & 15) - 1);
    }
}
typedef struct {
  uint8_t cpu[32], h[32];
  kem_poly a[2 * 2], t[2];
} public2;
typedef struct {
  public2 pub;
  __attribute__((aligned(64))) uint8_t z[32];
  kem_factor s[2];
} private2;


typedef struct {
  kem_factor y[2];
  kem_poly tmp[2];
  uint8_t mh[64], g[64];
  kem_poly e[2];
  uint8_t first[136], reject[56], c[((32 * (10 * 2 + 4)) + 63) / 64 * 64];
} work2;
static inline __attribute__((always_inline)) const uint8_t *noise2(uint8_t *at) {
  if (3 == 3)
    fastpq_edge_copy_avx2(at + 136, at + 168, 56);
  return at;
}
static inline __attribute__((always_inline)) void keep2(private2 * key, int i, const uint8_t *bytes, kem_poly *tmp) {
  fastpq_kem_unpack12_avx512y(tmp, bytes), fastpq_kem_prepare_avx512y(&key->s[i], tmp);
}
static inline __attribute__((always_inline)) void secret2(work2 * w, int i, const uint8_t *noise, uint8_t *dk, private2 * key) {
  (fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(w->tmp + 1, w->tmp));
  fastpq_kem_prepare_avx512y(&w->y[i], w->tmp + 1);
  fastpq_kem_pack12_avx512y(dk ? dk + 384 * i : (uint8_t *)w->tmp, w->tmp + 1);
  if (key)
    keep2(key, i, (uint8_t *)w->tmp, w->tmp + 1);
}
static void generate2(uint8_t *ek, uint8_t *dk, private2 * key, public2 * made, const uint8_t *seed) {
  pool P[1];
  work2 w[1];
  uint8_t last[136];
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x602}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, seed, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); ((void)0); memcpy(ek + 384 * 2, w->g, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02, 0x1f03}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); secret2(w, 0, noise2((P->out + (0) * 896 + (0))), dk, key); secret2(w, 1, noise2((P->out + (1) * 896 + (0))), dk, key); (fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (2) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); (fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (3) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0100, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x34132201); key_row2(ek + 384 * (0), &made->a[0], w->y, &w->e[0]); ((void)0); key_row2(ek + 384 * (1), &made->a[1], w->y, &w->e[1]); ((void)0); pad(last, ek + (384 * 2 + 32), (384 * 2 + 32), 0x06); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last), 5); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last), 1); memcpy(made->h, (P->out + (0) * 896 + (0)), 32); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 384);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)4480);
}
void fastpq_mlkem512_keygen_avx512y(uint8_t *ek, uint8_t *dk, const uint8_t *seed) {
  public2 made[1];
  generate2(ek, dk, 0, made, seed);
  memcpy(dk + 384 * 2, ek, (384 * 2 + 32));
  memcpy(dk + 384 * 2 + (384 * 2 + 32), made->h, 32);
  fastpq_edge_copy_avx2(dk + 384 * 2 + (384 * 2 + 32) + 32, seed + 32, 32);
}
static inline __attribute__((always_inline)) void decode2(kem_poly *a, const uint8_t *bytes) {
  for (int i = 0; i < 2; i++)
    fastpq_kem_unpack12_avx512y(&a[i], bytes + 384 * i);
}
static inline __attribute__((always_inline)) int unpack2(kem_poly *t, const uint8_t *bytes) {
  size_t above = 0;
  for (int i = 0; i < 2; i++)
    above |= fastpq_kem_unpack12_avx512y(&t[i], bytes + 384 * i);
  return !above;
}
void fastpq_mlkem512_keygen_prepared_avx512y(uint8_t *ek, fastpq_mlkem512_dk * p, const uint8_t *seed) {
  private2 *key = (private2 *)p;
  generate2(ek, 0, key, &key->pub, seed);
  decode2(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, seed + 32, 32);
}
static void prepare2(public2 * made, const uint8_t *ek) {
  pool P[1];
  uint8_t last[136];
  pad(last, ek + (384 * 2 + 32), (384 * 2 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0000}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x2) * 0x1000001u, (ek + 384 * 2), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x02); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0100, 0x1f0001, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 2), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (0) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0x342312);
}
int fastpq_mlkem512_prepare_ek_avx512y(fastpq_mlkem512_ek * p, const uint8_t *ek) {
  public2 *made = (public2 *)p;
  if (!unpack2(made->t, ek))
    return 0;
  prepare2(made, ek);
  return 1;
}
int fastpq_mlkem512_prepare_dk_avx512y(fastpq_mlkem512_dk * p, const uint8_t *dk) {
  private2 *key = (private2 *)p;
  const uint8_t *ek = dk + 384 * 2;
  prepare2(&key->pub, ek);
  if (memcmp(key->pub.h, ek + (384 * 2 + 32), 32))
    return 0;
  decode2(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, ek + (384 * 2 + 32) + 32, 32);
  kem_poly tmp[1];
  for (int i = 0; i < 2; i++)
    keep2(key, i, dk + 384 * i, tmp);
  fastpq_edge_wipe_avx2(tmp, sizeof tmp);
  return 1;
}
int fastpq_mlkem512_encaps_avx512y(uint8_t *c, uint8_t *key, const uint8_t *ek, const uint8_t *m) {
  pool P[1];
  work2 w[1];
  public2 made[1];
  uint8_t last[136];
  if (!unpack2(made->t, ek))
    return 0;
  fastpq_edge_copy_avx2(w->mh, m, 32);
  pad(last, ek + (384 * 2 + 32), (384 * 2 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0000, 0x1f0100, 0x1f0001}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 2), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x241302); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last), 2); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x8) * 0x1000001u, (ek + 384 * 2), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->mh + 32, (P->out + (0) * 896 + (0)), 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (168)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x34); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f03, 0x1f04}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (504)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (0) * 896 + (336)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (1) * 896 + (336)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (336))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (504))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (504))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 2), fastpq_kem_compress4_avx512y(c + 32 * 10 * 2, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 704); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 704); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 704); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 704);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)3328);
  return 1;
}
void fastpq_mlkem512_encaps_prepared_avx512y(uint8_t *c, uint8_t *key, const fastpq_mlkem512_ek * p, const uint8_t *m) {
  const public2 *made = (const public2 *)p;
  pool P[1];
  work2 w[1];
  fastpq_edge_copy_avx2(w->mh, m, 32);
  memcpy(w->mh + 32, made->h, 32);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f03, 0x1f04}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (0) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (1) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 2), fastpq_kem_compress4_avx512y(c + 32 * 10 * 2, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 384);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)3328);
}
static inline __attribute__((always_inline)) void begin2(work2 * w, const uint8_t *ct, const uint8_t *h, const uint8_t *z, uint8_t *last_j) {
  memcpy(w->mh + 32, h, 32);
  fastpq_edge_copy_avx2(w->first, z, 32);
  memcpy(w->first + 32, ct, 104);
  pad(last_j, ct + (32 * (10 * 2 + 4)), 32 + (32 * (10 * 2 + 4)), 0x1f);
}
int fastpq_mlkem512_decaps_avx512y(uint8_t *key, const uint8_t *ct, const uint8_t *dk) {
  pool P[1];
  work2 w[1];
  public2 made[1];
  const uint8_t *ek = dk + 384 * 2;
  const kem_poly *s = w->e;
  uint8_t last[136], last_j[136], *c = w->c;
  begin2(w, ct, ek + (384 * 2 + 32), ek + (384 * 2 + 32) + 32, last_j);
  pad(last, ek + (384 * 2 + 32), (384 * 2 + 32), 0x06);
  decode2(w->e, dk);
  decode2(made->t, ek);
  ((fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (0)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (1)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); (fastpq_kem_row_inverse_avx512y(w->tmp, s, w->y, 2), fastpq_kem_recover4_avx512y(w->mh, ct + 32 * 10 * 2, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0000, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 2), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 2, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, ((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last), (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(((0) < (384 * 2 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j), ((1) < (384 * 2 + 32) / 136 ? ek + 136 * (1) : last), (1) | (0 ? ((size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(((1) < (384 * 2 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(((1) < (384 * 2 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j), ((2) < (384 * 2 + 32) / 136 ? ek + 136 * (2) : last), (1) | (0 ? ((size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(((2) < (384 * 2 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(((2) < (384 * 2 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x1403); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0001, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 2), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j), ((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last), (2) | (0 ? ((size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(((3) < (384 * 2 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((4) == 0 ? w->first : (4) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (4) - 32) : last_j), ((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last), (1) | (0 ? ((size_t)(sizeof(((4) == 0 ? w->first : (4) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (4) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros)) << 8 : (size_t)(sizeof(((4) == 0 ? w->first : (4) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (4) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(((5) < (384 * 2 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (1) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0x3423); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->reject, (P->out + (0) * 896 + (0)), 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f03, 0, 0, 0x1f04}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x9) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (1) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (2) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 2), fastpq_kem_compress4_avx512y(c + 32 * 10 * 2, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 384);
  int whole = 0;
  if (!memcmp(made->h, ek + (384 * 2 + 32), 32)) {
    select2(key, w->g, w->reject, ct, c);
    whole = 1;
  }
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
  return whole;
}
void fastpq_mlkem512_decaps_prepared_avx512y(uint8_t *key, const uint8_t *ct, const fastpq_mlkem512_dk * p) {
  const private2 *kept = (const private2 *)p;
  const public2 *made = &kept->pub;
  pool P[1];
  work2 w[1];
  uint8_t last_j[136], *c = w->c;
  begin2(w, ct, made->h, kept->z, last_j);
  (fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (0)), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); (fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (1)), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); (fastpq_kem_row_inverse_avx512y(w->tmp, w->e, kept->s, 2), fastpq_kem_recover4_avx512y(w->mh, ct + 32 * 10 * 2, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x2) * 0x101u, w->mh, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (1) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f00, 0x1f01}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j), zeros, (2) | (0 ? ((size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (1) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes3_avx512y((w->tmp) + 1, noise2((P->out + (2) * 896 + (0)))), fastpq_kem_widen3_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) == 0 ? w->first : (3) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (3) - 32) : last_j), 2); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f02, 0x1f03, 0x1f04}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (10 * 2 + 4))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->reject, (P->out + (0) * 896 + (0)), 32); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 2], w->y, 2), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 2), fastpq_kem_compress4_avx512y(c + 32 * 10 * 2, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  select2(key, w->g, w->reject, ct, c);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
}
typedef struct {
  uint8_t cpu[32], h[32];
  kem_poly a[3 * 3], t[3];
} public3;
typedef struct {
  public3 pub;
  __attribute__((aligned(64))) uint8_t z[32];
  kem_factor s[3];
} private3;


typedef struct {
  kem_factor y[3];
  kem_poly tmp[2];
  uint8_t mh[64], g[64];
  kem_poly e[3];
  uint8_t first[136], reject[56], c[((32 * (10 * 3 + 4)) + 63) / 64 * 64];
} work3;
static inline __attribute__((always_inline)) const uint8_t *noise3(uint8_t *at) {
  if (2 == 3)
    fastpq_edge_copy_avx2(at + 136, at + 168, 56);
  return at;
}
static inline __attribute__((always_inline)) void keep3(private3 * key, int i, const uint8_t *bytes, kem_poly *tmp) {
  fastpq_kem_unpack12_avx512y(tmp, bytes), fastpq_kem_prepare_avx512y(&key->s[i], tmp);
}
static inline __attribute__((always_inline)) void secret3(work3 * w, int i, const uint8_t *noise, uint8_t *dk, private3 * key) {
  (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(w->tmp + 1, w->tmp));
  fastpq_kem_prepare_avx512y(&w->y[i], w->tmp + 1);
  fastpq_kem_pack12_avx512y(dk ? dk + 384 * i : (uint8_t *)w->tmp, w->tmp + 1);
  if (key)
    keep3(key, i, (uint8_t *)w->tmp, w->tmp + 1);
}
static void generate3(uint8_t *ek, uint8_t *dk, private3 * key, public3 * made, const uint8_t *seed) {
  pool P[1];
  work3 w[1];
  uint8_t last[136];
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x603}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, seed, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); ((void)0); memcpy(ek + 384 * 3, w->g, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02, 0x1f03}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); secret3(w, 0, noise3((P->out + (0) * 896 + (0))), dk, key); secret3(w, 1, noise3((P->out + (1) * 896 + (0))), dk, key); secret3(w, 2, noise3((P->out + (2) * 896 + (0))), dk, key); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x14633201); key_row3(ek + 384 * (0), &made->a[0], w->y, &w->e[0]); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f04, 0x1f05}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x3) * 0x10001u, (w->g + 32), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0101, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[2], w->tmp)); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x7443); key_row3(ek + 384 * (1), &made->a[1], w->y, &w->e[1]); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0200, 0x1f0201, 0x1f0202}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) < (384 * 3 + 32) / 136 ? ek + 136 * (2) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((2) < (384 * 3 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) < (384 * 3 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x845322); key_row3(ek + 384 * (2), &made->a[2], w->y, &w->e[2]); ((void)0); pad(last, ek + (384 * 3 + 32), (384 * 3 + 32), 0x06); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (384 * 3 + 32) / 136 ? ek + 136 * (5) : last), 3); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last), 1); memcpy(made->h, (P->out + (0) * 896 + (0)), 32); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)6080);
}
void fastpq_mlkem768_keygen_avx512y(uint8_t *ek, uint8_t *dk, const uint8_t *seed) {
  public3 made[1];
  generate3(ek, dk, 0, made, seed);
  memcpy(dk + 384 * 3, ek, (384 * 3 + 32));
  memcpy(dk + 384 * 3 + (384 * 3 + 32), made->h, 32);
  fastpq_edge_copy_avx2(dk + 384 * 3 + (384 * 3 + 32) + 32, seed + 32, 32);
}
static inline __attribute__((always_inline)) void decode3(kem_poly *a, const uint8_t *bytes) {
  for (int i = 0; i < 3; i++)
    fastpq_kem_unpack12_avx512y(&a[i], bytes + 384 * i);
}
static inline __attribute__((always_inline)) int unpack3(kem_poly *t, const uint8_t *bytes) {
  size_t above = 0;
  for (int i = 0; i < 3; i++)
    above |= fastpq_kem_unpack12_avx512y(&t[i], bytes + 384 * i);
  return !above;
}
void fastpq_mlkem768_keygen_prepared_avx512y(uint8_t *ek, fastpq_mlkem768_dk * p, const uint8_t *seed) {
  private3 *key = (private3 *)p;
  generate3(ek, 0, key, &key->pub, seed);
  decode3(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, seed + 32, 32);
}
static void prepare3(public3 * made, const uint8_t *ek) {
  pool P[1];
  uint8_t last[136];
  pad(last, ek + (384 * 3 + 32), (384 * 3 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0000, 0x1f0100, 0x1f0200}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x241302); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0001, 0x1f0101, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x544332); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0002, 0x1f0102, 0x1f0202}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (0) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0x847362);
}
int fastpq_mlkem768_prepare_ek_avx512y(fastpq_mlkem768_ek * p, const uint8_t *ek) {
  public3 *made = (public3 *)p;
  if (!unpack3(made->t, ek))
    return 0;
  prepare3(made, ek);
  return 1;
}
int fastpq_mlkem768_prepare_dk_avx512y(fastpq_mlkem768_dk * p, const uint8_t *dk) {
  private3 *key = (private3 *)p;
  const uint8_t *ek = dk + 384 * 3;
  prepare3(&key->pub, ek);
  if (memcmp(key->pub.h, ek + (384 * 3 + 32), 32))
    return 0;
  decode3(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, ek + (384 * 3 + 32) + 32, 32);
  kem_poly tmp[1];
  for (int i = 0; i < 3; i++)
    keep3(key, i, dk + 384 * i, tmp);
  fastpq_edge_wipe_avx2(tmp, sizeof tmp);
  return 1;
}
int fastpq_mlkem768_encaps_avx512y(uint8_t *c, uint8_t *key, const uint8_t *ek, const uint8_t *m) {
  pool P[1];
  work3 w[1];
  public3 made[1];
  uint8_t last[136];
  if (!unpack3(made->t, ek))
    return 0;
  fastpq_edge_copy_avx2(w->mh, m, 32);
  pad(last, ek + (384 * 3 + 32), (384 * 3 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0000, 0x1f0100, 0x1f0200}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x241302); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0001, 0x1f0101, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x544332); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0002, 0x1f0102, 0x1f0202}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->mh + 32, (P->out + (0) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0x847362); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f03, 0x1f04, 0x1f05, 0x1f06}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 3), fastpq_kem_compress4_avx512y(c + 32 * 10 * 3, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)4352);
  return 1;
}
void fastpq_mlkem768_encaps_prepared_avx512y(uint8_t *c, uint8_t *key, const fastpq_mlkem768_ek * p, const uint8_t *m) {
  const public3 *made = (const public3 *)p;
  pool P[1];
  work3 w[1];
  fastpq_edge_copy_avx2(w->mh, m, 32);
  memcpy(w->mh + 32, made->h, 32);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f03, 0x1f04, 0x1f05, 0x1f06}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 3), fastpq_kem_compress4_avx512y(c + 32 * 10 * 3, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)4352);
}
static inline __attribute__((always_inline)) void begin3(work3 * w, const uint8_t *ct, const uint8_t *h, const uint8_t *z, uint8_t *last_j) {
  memcpy(w->mh + 32, h, 32);
  fastpq_edge_copy_avx2(w->first, z, 32);
  memcpy(w->first + 32, ct, 104);
  pad(last_j, ct + (32 * (10 * 3 + 4)), 32 + (32 * (10 * 3 + 4)), 0x1f);
}
int fastpq_mlkem768_decaps_avx512y(uint8_t *key, const uint8_t *ct, const uint8_t *dk) {
  pool P[1];
  work3 w[1];
  public3 made[1];
  const uint8_t *ek = dk + 384 * 3;
  const kem_poly *s = w->e;
  uint8_t last[136], last_j[136], *c = w->c;
  begin3(w, ct, ek + (384 * 3 + 32), ek + (384 * 3 + 32) + 32, last_j);
  pad(last, ek + (384 * 3 + 32), (384 * 3 + 32), 0x06);
  decode3(w->e, dk);
  decode3(made->t, ek);
  ((fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (0)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (1)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (2)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); (fastpq_kem_row_inverse_avx512y(w->tmp, s, w->y, 3), fastpq_kem_recover4_avx512y(w->mh, ct + 32 * 10 * 3, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0000, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 3, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last), ((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 3 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((1) < (384 * 3 + 32) / 136 ? ek + 136 * (1) : last), ((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j), (2) | (0 ? ((size_t)(sizeof(((1) < (384 * 3 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) & (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) < (384 * 3 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x1403); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0200, 0x1f0001}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last), ((3) == 0 ? w->first : (3) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (3) - 32) : last_j), (3) | (0 ? ((size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(((3) == 0 ? w->first : (3) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (3) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 3 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((3) == 0 ? w->first : (3) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (3) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x3423); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x8) * 0x1000001u, (ek + 384 * 3), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x4) * 0x101u, w->mh, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last), ((6) == 0 ? w->first : (6) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (6) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(((6) == 0 ? w->first : (6) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (6) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (384 * 3 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((6) == 0 ? w->first : (6) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (6) - 32) : last_j)) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (2) * 896 + (0)), 64); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((7) < (384 * 3 + 32) / 136 ? ek + 136 * (7) : last), ((7) == 0 ? w->first : (7) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (7) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((7) < (384 * 3 + 32) / 136 ? ek + 136 * (7) : last)) == sizeof zeros) & (size_t)(sizeof(((7) == 0 ? w->first : (7) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (7) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((7) < (384 * 3 + 32) / 136 ? ek + 136 * (7) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((7) == 0 ? w->first : (7) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (7) - 32) : last_j)) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last), ((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) & (size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((8) < (384 * 3 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (0) * 896 + (336)), 32); fastpq_edge_copy_avx2(w->reject, (P->out + (1) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0x44); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f03, 0x1f04, 0x1f05, 0x1f06}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 3), fastpq_kem_compress4_avx512y(c + 32 * 10 * 3, w->tmp, w->mh)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0201, 0x1f0002, 0x1f0102, 0x1f0202}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, (ek + 384 * 3), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (192)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 192, 0x84736251); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (2), w->tmp, 0)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  int whole = 0;
  if (!memcmp(made->h, ek + (384 * 3 + 32), 32)) {
    select3(key, w->g, w->reject, ct, c);
    whole = 1;
  }
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
  return whole;
}
void fastpq_mlkem768_decaps_prepared_avx512y(uint8_t *key, const uint8_t *ct, const fastpq_mlkem768_dk * p) {
  const private3 *kept = (const private3 *)p;
  const public3 *made = &kept->pub;
  pool P[1];
  work3 w[1];
  uint8_t last_j[136], *c = w->c;
  begin3(w, ct, made->h, kept->z, last_j);
  (fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (0)), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); (fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (1)), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); (fastpq_kem_unpack10_avx512y(w->tmp, ct + 32 * 10 * (2)), fastpq_kem_forward_avx512y(&w->e[2], w->tmp)); (fastpq_kem_row_inverse_avx512y(w->tmp, w->e, kept->s, 3), fastpq_kem_recover4_avx512y(w->mh, ct + 32 * 10 * 3, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x2) * 0x101u, w->mh, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (1) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise3((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f03}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x2) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (0), w->tmp, 0)); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) == 0 ? w->first : (3) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (3) - 32) : last_j), 5); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f04, 0x1f05, 0x1f06}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (10 * 3 + 4))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->reject, (P->out + (0) * 896 + (0)), 32); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 3], w->y, 3), fastpq_kem_compress10_avx512y(c + 32 * 10 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 3), fastpq_kem_compress4_avx512y(c + 32 * 10 * 3, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  select3(key, w->g, w->reject, ct, c);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
}
typedef struct {
  uint8_t cpu[32], h[32];
  kem_poly a[4 * 4], t[4];
} public4;
typedef struct {
  public4 pub;
  __attribute__((aligned(64))) uint8_t z[32];
  kem_factor s[4];
} private4;


typedef struct {
  kem_factor y[4];
  kem_poly tmp[2];
  uint8_t mh[64], g[64];
  kem_poly e[4];
  uint8_t first[136], reject[56], c[((32 * (11 * 4 + 5)) + 63) / 64 * 64];
} work4;
static inline __attribute__((always_inline)) const uint8_t *noise4(uint8_t *at) {
  if (2 == 3)
    fastpq_edge_copy_avx2(at + 136, at + 168, 56);
  return at;
}
static inline __attribute__((always_inline)) void keep4(private4 * key, int i, const uint8_t *bytes, kem_poly *tmp) {
  fastpq_kem_unpack12_avx512y(tmp, bytes), fastpq_kem_prepare_avx512y(&key->s[i], tmp);
}
static inline __attribute__((always_inline)) void secret4(work4 * w, int i, const uint8_t *noise, uint8_t *dk, private4 * key) {
  (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(w->tmp + 1, w->tmp));
  fastpq_kem_prepare_avx512y(&w->y[i], w->tmp + 1);
  fastpq_kem_pack12_avx512y(dk ? dk + 384 * i : (uint8_t *)w->tmp, w->tmp + 1);
  if (key)
    keep4(key, i, (uint8_t *)w->tmp, w->tmp + 1);
}
static void generate4(uint8_t *ek, uint8_t *dk, private4 * key, public4 * made, const uint8_t *seed) {
  pool P[1];
  work4 w[1];
  uint8_t last[136];
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x604}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, seed, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); ((void)0); memcpy(ek + 384 * 4, w->g, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02, 0x1f03}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); secret4(w, 0, noise4((P->out + (0) * 896 + (0))), dk, key); secret4(w, 1, noise4((P->out + (1) * 896 + (0))), dk, key); secret4(w, 2, noise4((P->out + (2) * 896 + (0))), dk, key); secret4(w, 3, noise4((P->out + (3) * 896 + (0))), dk, key); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xc4834201); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0100, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xd4935211); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f04, 0x1f05}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x3) * 0x10001u, (w->g + 32), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); key_row4(ek + 384 * (0), &made->a[0], w->y, &w->e[0]); ((void)0); key_row4(ek + 384 * (1), &made->a[1], w->y, &w->e[1]); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f06}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x2) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (168)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[2], w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f07}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x2) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x6423); (fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (336)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y(&w->e[3], w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0202, 0x1f0203, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x34e3a2); key_row4(ek + 384 * (2), &made->a[2], w->y, &w->e[2]); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0301, 0x1f0302, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->g, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xf4b372); key_row4(ek + 384 * (3), &made->a[3], w->y, &w->e[3]); ((void)0); pad(last, ek + (384 * 4 + 32), (384 * 4 + 32), 0x06); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((8) < (384 * 4 + 32) / 136 ? ek + 136 * (8) : last), 3); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last), 1); memcpy(made->h, (P->out + (0) * 896 + (0)), 32); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)7680);
}
void fastpq_mlkem1024_keygen_avx512y(uint8_t *ek, uint8_t *dk, const uint8_t *seed) {
  public4 made[1];
  generate4(ek, dk, 0, made, seed);
  memcpy(dk + 384 * 4, ek, (384 * 4 + 32));
  memcpy(dk + 384 * 4 + (384 * 4 + 32), made->h, 32);
  fastpq_edge_copy_avx2(dk + 384 * 4 + (384 * 4 + 32) + 32, seed + 32, 32);
}
static inline __attribute__((always_inline)) void decode4(kem_poly *a, const uint8_t *bytes) {
  for (int i = 0; i < 4; i++)
    fastpq_kem_unpack12_avx512y(&a[i], bytes + 384 * i);
}
static inline __attribute__((always_inline)) int unpack4(kem_poly *t, const uint8_t *bytes) {
  size_t above = 0;
  for (int i = 0; i < 4; i++)
    above |= fastpq_kem_unpack12_avx512y(&t[i], bytes + 384 * i);
  return !above;
}
void fastpq_mlkem1024_keygen_prepared_avx512y(uint8_t *ek, fastpq_mlkem1024_dk * p, const uint8_t *seed) {
  private4 *key = (private4 *)p;
  generate4(ek, 0, key, &key->pub, seed);
  decode4(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, seed + 32, 32);
}
static void prepare4(public4 * made, const uint8_t *ek) {
  pool P[1];
  uint8_t last[136];
  pad(last, ek + (384 * 4 + 32), (384 * 4 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0100, 0x1f0200, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x34231201); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0001, 0x1f0101, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x645342); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0301, 0x1f0002, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x948372); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0202, 0x1f0302, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xc4b3a2); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0103, 0x1f0203, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (0) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0xf4e3d2);
}
int fastpq_mlkem1024_prepare_ek_avx512y(fastpq_mlkem1024_ek * p, const uint8_t *ek) {
  public4 *made = (public4 *)p;
  if (!unpack4(made->t, ek))
    return 0;
  prepare4(made, ek);
  return 1;
}
int fastpq_mlkem1024_prepare_dk_avx512y(fastpq_mlkem1024_dk * p, const uint8_t *dk) {
  private4 *key = (private4 *)p;
  const uint8_t *ek = dk + 384 * 4;
  prepare4(&key->pub, ek);
  if (memcmp(key->pub.h, ek + (384 * 4 + 32), 32))
    return 0;
  decode4(key->pub.t, ek);
  fastpq_edge_copy_avx2(key->z, ek + (384 * 4 + 32) + 32, 32);
  kem_poly tmp[1];
  for (int i = 0; i < 4; i++)
    keep4(key, i, dk + 384 * i, tmp);
  fastpq_edge_wipe_avx2(tmp, sizeof tmp);
  return 1;
}
int fastpq_mlkem1024_encaps_avx512y(uint8_t *c, uint8_t *key, const uint8_t *ek, const uint8_t *m) {
  pool P[1];
  work4 w[1];
  public4 made[1];
  uint8_t last[136];
  if (!unpack4(made->t, ek))
    return 0;
  fastpq_edge_copy_avx2(w->mh, m, 32);
  pad(last, ek + (384 * 4 + 32), (384 * 4 + 32), 0x06);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0000, 0x1f0100, 0x1f0200}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x241302); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0300, 0x1f0001, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((3) < (384 * 4 + 32) / 136 ? ek + 136 * (3) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x544332); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0201, 0x1f0301, 0x1f0002}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (384 * 4 + 32) / 136 ? ek + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x847362); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0102, 0x1f0202, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((9) < (384 * 4 + 32) / 136 ? ek + 136 * (9) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->mh + 32, (P->out + (0) * 896 + (336)), 32); kem_entries(made->a, P, 0, 0xb4a392); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f0003, 0x1f0103, 0x1f0203}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, (ek + 384 * 4), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xe4d3c2); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f02, 0x1f01, 0x1f00}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f03, 0x1f04, 0x1f05}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (168)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[3], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (168))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (1), w->tmp, 0)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f06, 0x1f07, 0x1f08}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xf1); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (336))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (336))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 4), fastpq_kem_compress5_avx512y(c + 32 * 11 * 4, w->tmp, w->mh)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (336))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(3) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (3), w->tmp, 0)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 512);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)5376);
  return 1;
}
void fastpq_mlkem1024_encaps_prepared_avx512y(uint8_t *c, uint8_t *key, const fastpq_mlkem1024_ek * p, const uint8_t *m) {
  const public4 *made = (const public4 *)p;
  pool P[1];
  work4 w[1];
  fastpq_edge_copy_avx2(w->mh, m, 32);
  memcpy(w->mh + 32, made->h, 32);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x1) * 0x101u, w->mh, tail); } fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, 1); fastpq_edge_copy_avx2(w->g, (P->out + (0) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f00, 0x1f01, 0x1f02, 0x1f03}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[3], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f04}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, 1, 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (0), w->tmp, 0)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f05, 0x1f06, 0x1f07, 0x1f08}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (1), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(3) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (3), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 4), fastpq_kem_compress5_avx512y(c + 32 * 11 * 4, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  fastpq_edge_copy_avx2(key, w->g, 32);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, (size_t)5376);
}
static inline __attribute__((always_inline)) void begin4(work4 * w, const uint8_t *ct, const uint8_t *h, const uint8_t *z, uint8_t *last_j) {
  memcpy(w->mh + 32, h, 32);
  fastpq_edge_copy_avx2(w->first, z, 32);
  memcpy(w->first + 32, ct, 104);
  pad(last_j, ct + (32 * (11 * 4 + 5)), 32 + (32 * (11 * 4 + 5)), 0x1f);
}
int fastpq_mlkem1024_decaps_avx512y(uint8_t *key, const uint8_t *ct, const uint8_t *dk) {
  pool P[1];
  work4 w[1];
  public4 made[1];
  const uint8_t *ek = dk + 384 * 4;
  const kem_poly *s = w->e;
  uint8_t last[136], last_j[136], *c = w->c;
  begin4(w, ct, ek + (384 * 4 + 32), ek + (384 * 4 + 32) + 32, last_j);
  pad(last, ek + (384 * 4 + 32), (384 * 4 + 32), 0x06);
  decode4(w->e, dk);
  decode4(made->t, ek);
  ((fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (0)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (1)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (2)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); ((fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (3)), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[3], (w->tmp) + 1)); (fastpq_kem_row_inverse_avx512y(w->tmp, s, w->y, 4), fastpq_kem_recover5_avx512y(w->mh, ct + 32 * 11 * 4, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0100, 0x1f0200, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x34231201); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0001, 0x1f0101}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 4), tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x2) * 0x101u, w->mh, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (1) * 896 + (0)), 64); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 3, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last), ((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (384 * 4 + 32) / 136 ? ek + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last), ((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) & (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) < (384 * 4 + 32) / 136 ? ek + 136 * (1) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x5443); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0201, 0x1f0301}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last), ((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j), (3) | (0 ? ((size_t)(sizeof(((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) & (size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) < (384 * 4 + 32) / 136 ? ek + 136 * (2) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x7463); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0002, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last), ((5) == 0 ? w->first : (5) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (5) - 32) : last_j), (3) | (0 ? ((size_t)(sizeof(((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (384 * 4 + 32) / 136 ? ek + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((5) == 0 ? w->first : (5) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (5) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0x9483); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f0202, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((8) < (384 * 4 + 32) / 136 ? ek + 136 * (8) : last), ((8) == 0 ? w->first : (8) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (8) - 32) : last_j), (3) | (0 ? ((size_t)(sizeof(((8) < (384 * 4 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) & (size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((8) < (384 * 4 + 32) / 136 ? ek + 136 * (8) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((8) == 0 ? w->first : (8) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (8) - 32) : last_j)) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 0, 0xb4a3); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0, 0x1f00, 0x1f01}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xc) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last), ((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j), (1) | (0 ? ((size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) & (size_t)(sizeof(((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j)) == sizeof zeros)) << 8 : (size_t)(sizeof(((11) < (384 * 4 + 32) / 136 ? ek + 136 * (11) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j)) == sizeof zeros) << 9), 168); memcpy(made->h, (P->out + (0) * 896 + (0)), 32); fastpq_edge_copy_avx2(w->reject, (P->out + (1) * 896 + (0)), 32); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f02, 0x1f03, 0x1f04, 0x1f05}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (0) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[3], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (1), w->tmp, 0)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f06, 0x1f07, 0x1f08}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (0) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 4), fastpq_kem_compress5_avx512y(c + 32 * 11 * 4, w->tmp, w->mh)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0003, 0x1f0103, 0x1f0203, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, (ek + 384 * 4), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (192)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); kem_entries(made->a, P, 192, 0xf4e3d2c1); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(3) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (3), w->tmp, 0)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 512); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  int whole = 0;
  if (!memcmp(made->h, ek + (384 * 4 + 32), 32)) {
    select4(key, w->g, w->reject, ct, c);
    whole = 1;
  }
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
  return whole;
}
void fastpq_mlkem1024_decaps_prepared_avx512y(uint8_t *key, const uint8_t *ct, const fastpq_mlkem1024_dk * p) {
  const private4 *kept = (const private4 *)p;
  const public4 *made = &kept->pub;
  pool P[1];
  work4 w[1];
  uint8_t last_j[136], *c = w->c;
  begin4(w, ct, made->h, kept->z, last_j);
  (fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (0)), fastpq_kem_forward_avx512y(&w->e[0], w->tmp)); (fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (1)), fastpq_kem_forward_avx512y(&w->e[1], w->tmp)); (fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (2)), fastpq_kem_forward_avx512y(&w->e[2], w->tmp)); (fastpq_kem_unpack11_avx512y(w->tmp, ct + 32 * 11 * (3)), fastpq_kem_forward_avx512y(&w->e[3], w->tmp)); (fastpq_kem_row_inverse_avx512y(w->tmp, w->e, kept->s, 4), fastpq_kem_recover5_avx512y(w->mh, ct + 32 * 11 * 4, w->tmp)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x6}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x2) * 0x101u, w->mh, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) == 0 ? w->first : (0) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (0) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->g, (P->out + (1) * 896 + (0)), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f00, 0x1f01, 0x1f02}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) == 0 ? w->first : (1) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (1) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[0], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (2) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[1], (w->tmp) + 1)); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (3) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[2], (w->tmp) + 1)); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f03, 0x1f04, 0x1f05}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) == 0 ? w->first : (2) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (2) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); ((fastpq_kem_bytes2_avx512y((w->tmp) + 1, noise4((P->out + (1) * 896 + (0)))), fastpq_kem_widen2_avx512y(w->tmp, (w->tmp) + 1), fastpq_kem_forward_avx512y((w->tmp) + 1, w->tmp)), fastpq_kem_prepare_avx512y(&w->y[3], (w->tmp) + 1)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(0) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (0), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(1) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (1), w->tmp, 0)); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((3) == 0 ? w->first : (3) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (3) - 32) : last_j), 8); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0, 0x1f06, 0x1f07, 0x1f08}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->g + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j), zeros, (1) | (0 ? ((size_t)(sizeof(((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((11) == 0 ? w->first : (11) < (32 + (32 * (11 * 4 + 5))) / 136 ? ct + (136 * (11) - 32) : last_j)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->reject, (P->out + (0) * 896 + (0)), 32); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (1) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(2) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (2), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (2) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, &made->a[(3) * 4], w->y, 4), fastpq_kem_compress11_avx512y(c + 32 * 11 * (3), w->tmp, 0)); (fastpq_kem_bytes16_avx512y((w->tmp) + 1, (P->out + (3) * 896 + (0))), fastpq_kem_row_inverse_avx512y(w->tmp, made->t, w->y, 4), fastpq_kem_compress5_avx512y(c + 32 * 11 * 4, w->tmp, w->mh)); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 192); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 192);
  select4(key, w->g, w->reject, ct, c);
  fastpq_edge_wipe_avx2(P->words, sizeof P->words); fastpq_edge_wipe_avx2(w, sizeof *w);
}


enum { DSA_Q = 8380417, DSA_SCRATCH = 4096 };
typedef struct { __attribute__((aligned(64))) int32_t c[256]; } dsa_poly, dsa_hat, dsa_low;
typedef struct { __attribute__((aligned(64))) uint8_t b[832]; } dsa_window;
typedef struct { __attribute__((aligned(64))) uint8_t b[1600]; } dsa_tail;
typedef struct { __attribute__((aligned(64))) const uint8_t *at[64]; } dsa_aimed;
typedef size_t dsa_sample_f(int32_t *a, const uint8_t *bytes, size_t blocks, size_t count);
typedef size_t dsa_eta_f(int8_t *s, const uint8_t *bytes, size_t count);
typedef size_t dsa_challenge_f(uint16_t *offsets, const uint8_t *bytes, size_t len, size_t tau);
typedef void dsa_pack_eta_f(uint8_t *out, const int8_t *s);
typedef void dsa_ntt_small_f(dsa_hat *out, const int8_t *s, void *scratch);
typedef void dsa_key_row_f(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, void *scratch);
typedef size_t dsa_windows_f(dsa_window *out, const uint8_t *packed, void *scratch);
typedef void dsa_mask_ntt_f(dsa_hat *out, const uint8_t *mask, void *scratch);
typedef void dsa_commit_row_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, void *scratch);
typedef void dsa_aim_f(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s);
typedef size_t dsa_r0_f(dsa_low *low, const dsa_aimed *c, size_t further, void *scratch);
typedef size_t dsa_z_f(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, void *scratch);
typedef void dsa_prepare_f(dsa_tail *out, const uint8_t *packed, void *scratch);
typedef void dsa_ready_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, void *scratch);
typedef size_t dsa_hint_f(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_tail *c, void *scratch);
typedef size_t dsa_z_ntt_f(dsa_hat *out, const uint8_t *packed, void *scratch);
typedef void dsa_verify_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, void *scratch, const int8_t *terms);
typedef void dsa_verify_row_f(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const dsa_tail *c, void *scratch);
typedef struct { uint64_t *s; const uint8_t *in; uint8_t *out; } dsa_job;
typedef void dsa_mask_ntt_with_f(dsa_hat *out, const uint8_t *mask, void *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
typedef void dsa_commit_row_with_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, void *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
dsa_sample_f fastpq_dsa_sample_portable; dsa_eta_f fastpq_dsa_eta2_portable, fastpq_dsa_eta4_portable; dsa_challenge_f fastpq_dsa_challenge_portable; dsa_pack_eta_f fastpq_dsa_pack_eta2_portable, fastpq_dsa_pack_eta4_portable; dsa_ntt_small_f fastpq_dsa_ntt_small_portable; dsa_windows_f fastpq_dsa_windows2_portable, fastpq_dsa_windows4_portable; dsa_mask_ntt_f fastpq_dsa_mask_ntt17_portable, fastpq_dsa_mask_ntt19_portable; dsa_mask_ntt_with_f fastpq_dsa_mask_ntt17_with_portable, fastpq_dsa_mask_ntt19_with_portable; dsa_commit_row_with_f fastpq_dsa_commit_row44_with_portable, fastpq_dsa_commit_row65_with_portable, fastpq_dsa_commit_row87_with_portable; dsa_prepare_f fastpq_dsa_prepare_t0_portable, fastpq_dsa_prepare_t1_portable; dsa_key_row_f fastpq_dsa_key_row44_portable, fastpq_dsa_key_row65_portable, fastpq_dsa_key_row87_portable; dsa_commit_row_f fastpq_dsa_commit_row44_portable, fastpq_dsa_commit_row65_portable, fastpq_dsa_commit_row87_portable; dsa_r0_f fastpq_dsa_r0_44_portable, fastpq_dsa_r0_65_portable, fastpq_dsa_r0_87_portable; dsa_aim_f fastpq_dsa_aim44_portable, fastpq_dsa_aim65_portable, fastpq_dsa_aim87_portable; dsa_z_f fastpq_dsa_z_44_portable, fastpq_dsa_z_65_portable, fastpq_dsa_z_87_portable; dsa_ready_c_f fastpq_dsa_hint_c44_portable, fastpq_dsa_hint_c65_portable, fastpq_dsa_hint_c87_portable; dsa_hint_f fastpq_dsa_hint44_portable, fastpq_dsa_hint65_portable, fastpq_dsa_hint87_portable; dsa_z_ntt_f fastpq_dsa_z_ntt44_portable, fastpq_dsa_z_ntt65_portable, fastpq_dsa_z_ntt87_portable; dsa_verify_c_f fastpq_dsa_verify_c44_portable, fastpq_dsa_verify_c65_portable, fastpq_dsa_verify_c87_portable; dsa_verify_row_f fastpq_dsa_verify_row44_portable, fastpq_dsa_verify_row65_portable, fastpq_dsa_verify_row87_portable;
dsa_sample_f fastpq_dsa_sample_avx512y; dsa_eta_f fastpq_dsa_eta2_avx512y, fastpq_dsa_eta4_avx512y; dsa_challenge_f fastpq_dsa_challenge_avx512y; dsa_pack_eta_f fastpq_dsa_pack_eta2_avx512y, fastpq_dsa_pack_eta4_avx512y; dsa_ntt_small_f fastpq_dsa_ntt_small_avx512y; dsa_windows_f fastpq_dsa_windows2_avx512y, fastpq_dsa_windows4_avx512y; dsa_mask_ntt_f fastpq_dsa_mask_ntt17_avx512y, fastpq_dsa_mask_ntt19_avx512y; dsa_mask_ntt_with_f fastpq_dsa_mask_ntt17_with_avx512y, fastpq_dsa_mask_ntt19_with_avx512y; dsa_commit_row_with_f fastpq_dsa_commit_row44_with_avx512y, fastpq_dsa_commit_row65_with_avx512y, fastpq_dsa_commit_row87_with_avx512y; dsa_prepare_f fastpq_dsa_prepare_t0_avx512y, fastpq_dsa_prepare_t1_avx512y; dsa_key_row_f fastpq_dsa_key_row44_avx512y, fastpq_dsa_key_row65_avx512y, fastpq_dsa_key_row87_avx512y; dsa_commit_row_f fastpq_dsa_commit_row44_avx512y, fastpq_dsa_commit_row65_avx512y, fastpq_dsa_commit_row87_avx512y; dsa_r0_f fastpq_dsa_r0_44_avx512y, fastpq_dsa_r0_65_avx512y, fastpq_dsa_r0_87_avx512y; dsa_aim_f fastpq_dsa_aim44_avx512y, fastpq_dsa_aim65_avx512y, fastpq_dsa_aim87_avx512y; dsa_z_f fastpq_dsa_z_44_avx512y, fastpq_dsa_z_65_avx512y, fastpq_dsa_z_87_avx512y; dsa_ready_c_f fastpq_dsa_hint_c44_avx512y, fastpq_dsa_hint_c65_avx512y, fastpq_dsa_hint_c87_avx512y; dsa_hint_f fastpq_dsa_hint44_avx512y, fastpq_dsa_hint65_avx512y, fastpq_dsa_hint87_avx512y; dsa_z_ntt_f fastpq_dsa_z_ntt44_avx512y, fastpq_dsa_z_ntt65_avx512y, fastpq_dsa_z_ntt87_avx512y; dsa_verify_c_f fastpq_dsa_verify_c44_avx512y, fastpq_dsa_verify_c65_avx512y, fastpq_dsa_verify_c87_avx512y; dsa_verify_row_f fastpq_dsa_verify_row44_avx512y, fastpq_dsa_verify_row65_avx512y, fastpq_dsa_verify_row87_avx512y; dsa_sample_f fastpq_dsa_sample_avx2; dsa_eta_f fastpq_dsa_eta2_avx2, fastpq_dsa_eta4_avx2; dsa_challenge_f fastpq_dsa_challenge_avx2; dsa_pack_eta_f fastpq_dsa_pack_eta2_avx2, fastpq_dsa_pack_eta4_avx2; dsa_ntt_small_f fastpq_dsa_ntt_small_avx2; dsa_windows_f fastpq_dsa_windows2_avx2, fastpq_dsa_windows4_avx2; dsa_mask_ntt_f fastpq_dsa_mask_ntt17_avx2, fastpq_dsa_mask_ntt19_avx2; dsa_mask_ntt_with_f fastpq_dsa_mask_ntt17_with_avx2, fastpq_dsa_mask_ntt19_with_avx2; dsa_commit_row_with_f fastpq_dsa_commit_row44_with_avx2, fastpq_dsa_commit_row65_with_avx2, fastpq_dsa_commit_row87_with_avx2; dsa_prepare_f fastpq_dsa_prepare_t0_avx2, fastpq_dsa_prepare_t1_avx2; dsa_key_row_f fastpq_dsa_key_row44_avx2, fastpq_dsa_key_row65_avx2, fastpq_dsa_key_row87_avx2; dsa_commit_row_f fastpq_dsa_commit_row44_avx2, fastpq_dsa_commit_row65_avx2, fastpq_dsa_commit_row87_avx2; dsa_r0_f fastpq_dsa_r0_44_avx2, fastpq_dsa_r0_65_avx2, fastpq_dsa_r0_87_avx2; dsa_aim_f fastpq_dsa_aim44_avx2, fastpq_dsa_aim65_avx2, fastpq_dsa_aim87_avx2; dsa_z_f fastpq_dsa_z_44_avx2, fastpq_dsa_z_65_avx2, fastpq_dsa_z_87_avx2; dsa_ready_c_f fastpq_dsa_hint_c44_avx2, fastpq_dsa_hint_c65_avx2, fastpq_dsa_hint_c87_avx2; dsa_hint_f fastpq_dsa_hint44_avx2, fastpq_dsa_hint65_avx2, fastpq_dsa_hint87_avx2; dsa_z_ntt_f fastpq_dsa_z_ntt44_avx2, fastpq_dsa_z_ntt65_avx2, fastpq_dsa_z_ntt87_avx2; dsa_verify_c_f fastpq_dsa_verify_c44_avx2, fastpq_dsa_verify_c65_avx2, fastpq_dsa_verify_c87_avx2; dsa_verify_row_f fastpq_dsa_verify_row44_avx2, fastpq_dsa_verify_row65_avx2, fastpq_dsa_verify_row87_avx2;
typedef struct {
  __attribute__((aligned(64))) uint64_t s[32];
  uint8_t bytes[256];
} further;
static const uint8_t *next_block(further *more) {
  keccak_one(more->s);
  bytes_from(more->bytes, more->s, 21);
  return more->bytes;
}
static inline __attribute__((always_inline)) int entry(int32_t *a, const pool *P, size_t slot, size_t at) {
  size_t count = fastpq_dsa_sample_avx512y(a, (P->out + (slot) * 896 + (168 * at)), 5 - at, 0);
  if (at)
    count = fastpq_dsa_sample_avx512y(a, (P->out + (slot) * 896 + (0)), at, count);
  if (count < 256) {
    further more;
    slot_out(more.s, (P->words + SLOTS_AT), (int)slot);
    count = fastpq_dsa_sample_avx512y(a, next_block(&more), 1, count);
  }
  return count == 256;
}
static int challenge(uint16_t *offsets, const uint8_t *bytes, const uint64_t *s, int slot, size_t tau) {
  if (fastpq_dsa_challenge_avx512y(offsets, bytes, 136, tau))
    return 1;
  further more;
  __attribute__((aligned(64))) uint8_t both[384];
  slot_out(more.s, s, slot);
  memcpy(both, bytes, 136);
  memcpy(both + 136, next_block(&more), 136);
  int found = (int)fastpq_dsa_challenge_avx512y(offsets, both, 272, tau);
  fastpq_edge_wipe_avx2(&more, sizeof more);
  fastpq_edge_wipe_avx2(both, sizeof both);
  return found;
}
static void spread(int8_t c[256], const uint16_t *offsets, size_t tau) {
  memset(c, 0, 256);
  for (size_t n = 0; n < tau; n++)
    c[-offsets[n] & 255] = offsets[n] > 256 ? -1 : 1;
}
static inline __attribute__((always_inline)) void join_blocks(uint8_t *out, const uint8_t *in, int at) {
  for (int b = 0; b < 5; b++)
    fastpq_edge_copy_avx2(out + 136 * b, in + 168 * ((at + b) % 5), 136);
}
static inline __attribute__((always_inline)) void end_at(uint8_t *bytes, size_t length) {
  size_t end = (length / 136 + 1) * 136;
  memset(bytes + length, 0, end - length);
  bytes[length] = 0x1f;
  bytes[end - 1] |= 0x80;
}
static void forget(uint8_t *p, size_t n) {
  memset(p, 0, n);
  __asm__ volatile("" : : "r"(p) : "memory");
}
static inline __attribute__((always_inline)) void keccak_seed_state(uint64_t *s, size_t mask, const uint64_t *state, const uint64_t *tail) {
  (void)tail;
  for (int i = 0; i < 25; i++)
    s[((i) * 4 + (__builtin_ctzll(mask)))] = state[i];
}
static inline __attribute__((always_inline)) void short_state(uint64_t state[25], const uint8_t *bytes, size_t length) {
  uint8_t block[136];
  pad(block, bytes + length, length, 0x1f);
  for (int i = 0; i < 25; i++)
    state[i] = i < 17 ? word_from(block + 8 * i) : 0;
}
static void absorb(uint64_t state[25], const uint8_t *in, size_t blocks) {
  for (size_t n; blocks; blocks -= n, in += 136 * n)
    fastpq_keccak_one136_avx512y(state, in, n = blocks < 12 ? blocks : 12);
}
static void message_state(uint64_t state[25], const uint8_t *tr, int domain, const uint8_t *context, size_t context_length,
                                     const uint8_t *text, size_t length) {
  uint8_t head[136 * 3];
  size_t n = 66 + context_length, part = 135 - (n + 135) % 136, left = length;
  if (!length)
    text = head;
  memcpy(head, tr, 64);
  head[64] = (uint8_t)domain, head[65] = (uint8_t)context_length;
  if (context_length)
    memcpy(head + 66, context, context_length);
  part = left < part ? left : part;
  if (part)
    memcpy(head + n, text, part);
  n += part, left -= part;
  if (n < 136) {
    short_state(state, head, n);
    return;
  }
  uint8_t last[136];
  memset(state, 0, 200);
  fastpq_keccak_one136_avx512y(state, head, n / 136);
  absorb(state, text + part, left / 136);
  if (n % 136)
    pad(last, head + n, n, 0x1f);
  else
    pad(last, text + length, left, 0x1f);
  add_bytes(state, 0, last, 136);
}
int fastpq_mldsa_mu_avx512y(uint8_t *mu, const uint8_t *tr, int domain, const uint8_t *context, size_t context_length, const uint8_t *text, size_t length) {
  __attribute__((aligned(64))) uint64_t state[25];
  if (context_length > 255 || (unsigned)domain > 1)
    return 0;
  message_state(state, tr, domain, context, context_length, text, length);
  keccak_one(state);
  bytes_from(mu, state, 8);
  return 1;
}
static void pack_hints(uint8_t *y, const uint8_t *bits, size_t k, size_t omega) {
  size_t n = 0;
  memset(y, 0, omega);
  for (size_t i = 0; i < k; i++) {
    for (size_t at = 0; at < 256; at += 64)
      for (uint64_t word = word_from(bits + 32 * i + at / 8); word; word &= word - 1)
        y[n++] = (uint8_t)(at + (size_t)__builtin_ctzll(word));
    y[omega + i] = (uint8_t)n;
  }
}
static int unpack_hints(uint8_t *bits, const uint8_t *y, size_t k, size_t omega) {
  size_t n = 0;
  memset(bits, 0, 32 * k);
  for (size_t i = 0; i < k; i++) {
    if (y[omega + i] < n || y[omega + i] > omega)
      return 0;
    for (size_t first = n; n < y[omega + i]; n++) {
      if (n > first && y[n - 1] >= y[n])
        return 0;
      bits[32 * i + y[n] / 8] |= (uint8_t)(1 << y[n] % 8);
    }
  }
  for (; n < omega; n++)
    if (y[n])
      return 0;
  return 1;
}
typedef struct {
  dsa_poly a[4];
  uint8_t spare[64];
} row44;
typedef struct {
  uint8_t cpu[32], key[32], tr[64];
  row44 a[4];
  dsa_window s[4 + 4];
  dsa_tail t0[4];
} signer44;
typedef struct {
  uint8_t cpu[64], tr[64];
  row44 a[4];
  dsa_tail t1[4];
} verifier44;

static __attribute__((noinline)) int entries44(row44 * rows, int kept, size_t n, size_t count, const pool *P, size_t slot, size_t at) {
  int whole = 1;
  for (size_t end = n + count; n < end; n++, slot++)
    whole &= entry(rows[kept ? (n / 4) : (n / 4) % 3].a[n % 4].c, P, slot, at);
  return whole;
}
typedef struct {
  dsa_hat s1[4];
  __attribute__((aligned(64))) int8_t s[4 + 1][320];
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], seeds[128];
} making44;
static int small44(making44 * w, uint8_t *sk, size_t n, const pool *P, int slot, const uint8_t *first, const uint8_t *second) {
  int8_t *s = w->s[n < 4 ? 4 : n - 4];
  size_t count = fastpq_dsa_eta2_avx2(s, first, 0);
  ((void)0);
  if (count < 256) {
    count = fastpq_dsa_eta2_avx2(s, second, count);
    ((void)0);
  }
  if (count < 256) {
    further more;
    slot_out(more.s, (P->words + SLOTS_AT), slot);
    for (int b = 2; b < 4 && count < 256; b++) {
      count = fastpq_dsa_eta2_avx2(s, next_block(&more), count);
      ((void)0);
    }
    fastpq_edge_wipe_avx2(&more, sizeof more);
  }
  fastpq_dsa_pack_eta2_avx2(sk + 128 + (2 == 2 ? 96 : 128) * n, s);
  if (n < 4)
    fastpq_dsa_ntt_small_avx512y(&w->s1[n], s, w->scratch);
  return count == 256;
}
static __attribute__((noinline)) int generate44(uint8_t *pk, uint8_t *sk, const uint8_t *seed, row44 * rows, int kept) {
  pool P[1];
  making44 w[1];
  uint8_t last[136], *tr = sk + 64;
  int whole = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x10001u, seed, tail); } fastpq_keccak_run1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, 1, 168); fastpq_edge_copy_avx2(w->seeds, (P->out + (0) * 896 + (168 * ((0) % 5))), 128), ((void)0); memcpy(pk, w->seeds, 32), memcpy(sk, w->seeds, 32), fastpq_edge_copy_avx2(sk + 32, w->seeds + 96, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0100, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f0200}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x8) * 0x1000001u, w->seeds, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small44(w, sk, 0, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small44(w, sk, 1, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small44(w, sk, 2, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0003, 0x1f0004, 0x1f0005}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x7) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small44(w, sk, 3, P, 0, (P->out + (0) * 896 + (168 * ((2) % 5))), (P->out + (0) * 896 + (168 * ((2 + 1) % 5)))); whole &= small44(w, sk, 4, P, 1, (P->out + (1) * 896 + (168 * ((2) % 5))), (P->out + (1) * 896 + (168 * ((2 + 1) % 5)))); whole &= small44(w, sk, 5, P, 2, (P->out + (2) * 896 + (168 * ((2) % 5))), (P->out + (2) * 896 + (168 * ((2 + 1) % 5)))); fastpq_dsa_key_row44_avx512y(pk + 32 + 320 * (0), sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * (0), rows[kept ? (0) : (0) % 3].a, w->s1, w->s[0], w->scratch); ((void)0); fastpq_dsa_key_row44_avx512y(pk + 32 + 320 * (1), sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * (1), rows[kept ? (1) : (1) % 3].a, w->s1, w->s[1], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0201, 0x1f0202, 0x1f0203}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 8, 1, P, 3, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x8) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (4) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 9, 3, P, 0, 4); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0006, 0x1f0007}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x6) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), ((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 12, 1, P, 3, 0); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((1) < (32 + 320 * 4) / 136 ? pk + 136 * (1) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((1) < (32 + 320 * 4) / 136 ? pk + 136 * (1) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((1) < (32 + 320 * 4) / 136 ? pk + 136 * (1) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small44(w, sk, 6, P, 1, (P->out + (1) * 896 + (168 * ((4) % 5))), (P->out + (1) * 896 + (168 * ((4 + 1) % 5)))); whole &= small44(w, sk, 7, P, 2, (P->out + (2) * 896 + (168 * ((4) % 5))), (P->out + (2) * 896 + (168 * ((4 + 1) % 5)))); fastpq_dsa_key_row44_avx512y(pk + 32 + 320 * (2), sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * (2), rows[kept ? (2) : (2) % 3].a, w->s1, w->s[2], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0301, 0x1f0302, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((2) < (32 + 320 * 4) / 136 ? pk + 136 * (2) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((2) < (32 + 320 * 4) / 136 ? pk + 136 * (2) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((2) < (32 + 320 * 4) / 136 ? pk + 136 * (2) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 13, 3, P, 1, 0); fastpq_dsa_key_row44_avx512y(pk + 32 + 320 * (3), sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * (3), rows[kept ? (3) : (3) % 3].a, w->s1, w->s[3], w->scratch); ((void)0); pad(last, pk + (32 + 320 * 4), (32 + 320 * 4), 0x1f); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((7) < (32 + 320 * 4) / 136 ? pk + 136 * (7) : last), 2); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((9) < (32 + 320 * 4) / 136 ? pk + 136 * (9) : last), 1); memcpy(tr, (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 704); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 896);
  fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  fastpq_edge_wipe_avx2(w, sizeof *w);
  if (!whole)
    forget(sk, (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * 4);
  return whole;
}
int fastpq_mldsa44_keygen_avx512y(uint8_t *pk, uint8_t *sk, const uint8_t *seed) {
  row44 rows[3];
  return generate44(pk, sk, seed, rows, 0);
}
static int open44(dsa_window *s, const uint8_t *sk, void *scratch) {
  size_t bad = 0;
  for (int n = 0; n < 4 + 4; n++) {
    size_t verdict = fastpq_dsa_windows2_avx512y(&s[n], sk + 128 + (2 == 2 ? 96 : 128) * n, scratch);
    ((void)0);
    bad |= verdict;
  }
  return !bad;
}
static int keep44(signer44 * key, const uint8_t *sk) {
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  int whole = open44(key->s, sk, scratch);
  for (int i = 0; i < 4; i++)
    fastpq_dsa_prepare_t0_avx512y(&key->t0[i], sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * i, scratch);
  fastpq_edge_copy_avx2(key->key, sk + 32, 32);
  memcpy(key->tr, sk + 64, 64);
  fastpq_edge_wipe_avx2(scratch, sizeof scratch);
  return whole;
}
int fastpq_mldsa44_keygen_prepared_avx512y(uint8_t *pk, fastpq_mldsa44_signer *p, const uint8_t *seed) {
  __attribute__((aligned(64))) uint8_t sk[((128 + (2 == 2 ? 96 : 128) * (4 + 4)) + 416 * 4 + 63) / 64 * 64];
  int whole = generate44(pk, sk, seed, ((signer44 *)p)->a, 1) && keep44((signer44 *)p, sk);
  fastpq_edge_wipe_avx2(sk, sizeof sk);
  return whole;
}
static __attribute__((noinline)) int expand44(row44 * rows, const uint8_t *rho) {
  pool P[1];
  int whole = 1, kept = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0100, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0200, 0x1f0201, 0x1f0202, 0x1f0203}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0300, 0x1f0301, 0x1f0302, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 12, 4, P, 0, 0);
  return whole;
}
int fastpq_mldsa44_prepare_sk_avx512y(fastpq_mldsa44_signer *p, const uint8_t *sk) {
  int whole = expand44(((signer44 *)p)->a, sk);
  return whole & keep44((signer44 *)p, sk);
}
typedef struct {
  __attribute__((aligned(64))) uint8_t ring[((4 - 1) ? ((4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 4 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 4 + 1)][(4 * 896)];
  __attribute__((aligned(64))) uint64_t s[32 * 4];
  dsa_hat y[4];
  dsa_low low[4];
  dsa_tail t0;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], z[4 * (32 * (17 + 1)) + 64], commitment[136 * ((64 + (44 == 44 ? 192 : 128) * 4) / 136 + 1) + 64], keyed[136], sigma[64], hints[4][32];
  dsa_tail c;
  dsa_aimed aimed;
  uint8_t ball[136];
  uint16_t offsets[64];
  const uint8_t *mask[(4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 4 + 4 - 1) + 4];
  size_t kappa, begun, made;
  size_t ones;
  size_t blocks;
  size_t area, used;
  uint8_t *out;
} signing44;
static inline __attribute__((always_inline)) void place44(signing44 * w, size_t first, size_t width) {
  size_t areas = (width + 4 - 1) / 4;
  if (w->area + areas > ((4 - 1) ? ((4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 4 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 4 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 4 + 1))
    w->area = 1;
  w->out = (uint8_t *)w->ring + w->area * sizeof w->ring[0];
  w->area += areas;
  w->used = w->area > w->used ? w->area : w->used;
  for (size_t j = first; j < width; j++, w->begun++)
    w->mask[w->begun] = w->out + j * 896;
}
static inline __attribute__((always_inline)) void begin44(signing44 * w, size_t first, size_t width) {
  __attribute__((aligned(64))) uint64_t tail[4];
  for (size_t j = 0; j < 4; j++)
    tail[j] = ((w->kappa + w->begun + j - first) & 0xffff) | 0x1f << 16;
  fastpq_keccak_seed8_avx512y(w->s, (((size_t)1 << width) - ((size_t)1 << first)) * 0x10001u, w->sigma, tail);
  place44(w, first, width);
}
static void fill44(signing44 * w, size_t wanted) {
  if (w->made < wanted && w->blocks < 5) {
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, zeros, zeros, (5 - w->blocks) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    w->made = w->begun, w->blocks = 5;
  }
  for (; w->made < wanted; w->made = w->begun)
    if (wanted - w->made > 4) {
      begin44(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    } else {
      begin44(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    }
}
static const uint8_t *ride44(signing44 * w, const uint8_t *in, size_t count, size_t wanted) {
  for (;;) {
    if (w->blocks == 5) {
      if (!(4 - 1) || w->begun >= wanted) {
        if (count == 1)
          fastpq_keccak_run1_avx512y(w->s, w->ring[0], in, zeros, 1, 136);
        else
          fastpq_keccak_chain1_avx512y(w->s, w->ring[0], in, count);
        return w->ring[0];
      }
      begin44(w, 1, 4);
      w->blocks = 0;
    }
    size_t n = count < 5 - w->blocks ? count : 5 - w->blocks;
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, in, zeros, (n) | (0 ? ((size_t)(sizeof(in) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(in) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    in += 136 * n, count -= n, w->blocks += n;
    if (w->blocks == 5)
      w->made = w->begun;
    if (count == 0)
      return w->out + 136 * (w->blocks - 1);
  }
}
static inline __attribute__((always_inline)) const uint8_t *commit44(signing44 * w, const row44 * a) {
  fill44(w, 4);
  for (size_t j = 0; j < 4; j++)
    fastpq_dsa_mask_ntt17_avx512y(&w->y[j], w->mask[j], w->scratch);
  for (size_t i = 0; i < 4; i++)
    fastpq_dsa_commit_row44_avx512y(w->commitment + 64 + (44 == 44 ? 192 : 128) * i, &w->low[i], a[i].a, w->y, w->scratch);
  end_at(w->commitment, 64 + (44 == 44 ? 192 : 128) * 4);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_edge_copy_avx2(w->ball, ride44(w, w->commitment, ((64 + (44 == 44 ? 192 : 128) * 4) / 136 + 1), 2 * 4 + (4 > 2 ? 4 - 2 : 0)), 32);
  ((void)0);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  return ride44(w, w->ball, 1, 2 * 4 + (4 > 2 ? 4 - 2 : 0));
}
static int attempt44(signing44 * w, const row44 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  size_t verdict;
  const uint8_t *bytes = commit44(w, a);
  ((void)0);
  if (!challenge(w->offsets, bytes, w->s, 0, 39))
    return -1;
  fastpq_dsa_aim44_avx512y(&w->aimed, w->offsets, s);
  for (size_t j = 0; j < 4; j++) {
    verdict = fastpq_dsa_z_44_avx512y(w->z + (32 * (17 + 1)) * j, w->mask[j], &w->aimed, j * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  for (size_t i = 0; i < 4; i++) {
    verdict = fastpq_dsa_r0_44_avx512y(&w->low[i], &w->aimed, (4 + i) * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  fastpq_dsa_hint_c44_avx512y(&w->c, w->offsets, t0, w->scratch);
  w->ones = 0;
  for (size_t i = 0; i < 4; i++) {
    if (packed)
      fastpq_dsa_prepare_t0_avx512y(&w->t0, packed + 416 * i, w->scratch);
    verdict = fastpq_dsa_hint44_avx512y(w->hints[i], &w->low[i], w->commitment + 64 + (44 == 44 ? 192 : 128) * i, packed ? 0 : i * sizeof *t0, &w->c, w->scratch);
    ((void)0);
    w->ones += verdict;
  }
  if (80 < w->ones)
    return 0;
  return 1;
}
static inline __attribute__((always_inline)) void start44(signing44 * w, const uint8_t *key, const uint8_t *rnd) {
  w->kappa = 0, w->begun = 0, w->made = 0, w->blocks = 5, w->area = 1, w->used = 1;
  fastpq_edge_copy_avx2(w->keyed, key, 32);
  fastpq_edge_copy_avx2(w->keyed + 32, rnd, 32);
  end_at(w->keyed, 128);
  end_at(w->ball, 32);
}
static int finish44(uint8_t *sig, signing44 * w, int whole, const row44 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  int accepted = 0;
  if (whole)
    for (size_t n = 0; n < 1024; n++) {
      accepted = attempt44(w, a, s, t0, packed);
      if (accepted)
        break;
      w->kappa += 4, w->begun -= 4, w->made -= 4;
      for (size_t i = 0; i < w->begun; i++)
        w->mask[i] = w->mask[i + 4];
    }
  if (accepted == 1) {
    ((void)0);
    ((void)0);
    memcpy(sig, w->ball, 32);
    memcpy(sig + 32, w->z, 4 * (32 * (17 + 1)));
    pack_hints(sig + (32 + (32 * (17 + 1)) * 4), (const uint8_t *)w->hints, 4, 80);
  }
  fastpq_edge_wipe_avx2(w->ring, w->used * sizeof w->ring[0]);
  fastpq_edge_wipe_avx2(w->s, sizeof *w - (size_t)21504);
  return accepted == 1;
}
static __attribute__((noinline)) int sign44(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu, const uint8_t *rnd) {
  dsa_window s[4 + 4];
  row44 rows[4];
  signing44 w[1];
  int kept = 1, whole = open44(s, sk, w->scratch);
  start44(w, sk + 32, rnd);
  {
    pool P[1];
    uint64_t state[25];
    const uint8_t *rho = sk, *tr = sk + 64;
    { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0100, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0200, 0x1f0201, 0x1f0202, 0x1f0203}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0300, 0x1f0301, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x1000001u, rho, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x8, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->keyed + 64, mu ? mu : (P->out + (3) * 896 + (168 * ((0) % 5))), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x8) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (4) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 12, 3, P, 0, 0); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), w->keyed, zeros, (1) | (0 ? ((size_t)(sizeof(w->keyed) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(w->keyed) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 15, 1, P, 3, 1); fastpq_edge_copy_avx2(w->sigma, (P->out + (0) * 896 + (168 * ((0) % 5))), 64), place44(w, 0, 4), w->made = 4; { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, w->sigma, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); join_blocks(w->out + (0) * 896, (P->out + (0) * 896 + (0)), 0); join_blocks(w->out + (1) * 896, (P->out + (1) * 896 + (0)), 0); join_blocks(w->out + (2) * 896, (P->out + (2) * 896 + (0)), 0); join_blocks(w->out + (3) * 896, (P->out + (3) * 896 + (0)), 0); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 896);
    fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  }
  memcpy(w->commitment, w->keyed + 64, 64);
  whole = finish44(sig, w, whole, rows, s, &w->t0, sk + (128 + (2 == 2 ? 96 : 128) * (4 + 4)));
  fastpq_edge_wipe_avx2(s, sizeof s);
  return whole;
}
int fastpq_mldsa44_sign_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length, const uint8_t *rnd) {
  return context_length < 256 && sign44(sig, sk, text, length, context, context_length, 0, rnd);
}
int fastpq_mldsa44_sign_mu_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *mu, const uint8_t *rnd) { return sign44(sig, sk, 0, 0, 0, 0, mu, rnd); }
int fastpq_mldsa44_sign_prepared_mu_avx512y(uint8_t *sig, const fastpq_mldsa44_signer *p, const uint8_t *mu, const uint8_t *rnd) {
  const signer44 *key = (const signer44 *)p;
  signing44 w[1];
  start44(w, key->key, rnd);
  memcpy(w->keyed + 64, mu, 64);
  memcpy(w->commitment, mu, 64);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_keccak_chain1_avx512y(w->s, w->ring[0], w->keyed, 1);
  fastpq_edge_copy_avx2(w->sigma, w->ring[0], 64);
  return finish44(sig, w, 1, key->a, key->s, key->t0, 0);
}
int fastpq_mldsa44_sign_prepared_avx512y(uint8_t *sig, const fastpq_mldsa44_signer *p, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length,
                     const uint8_t *rnd) {
  uint8_t mu[64];
  return fastpq_mldsa_mu_avx512y(mu, ((const signer44 *)p)->tr, 0, context, context_length, text, length) && fastpq_mldsa44_sign_prepared_mu_avx512y(sig, p, mu, rnd);
}
typedef struct {
  dsa_hat z[4];
  dsa_tail c, t1;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], commitment[136 * ((64 + (44 == 44 ? 192 : 128) * 4) / 136 + 1) + 64], hints[4][32];
  __attribute__((aligned(64))) int8_t terms[256];
  uint64_t ball[25];
  uint16_t offsets[64];
} verifying44;
static int read44(verifying44 * w, const uint8_t *sig) {
  size_t large = 0;
  if (!unpack_hints((uint8_t *)w->hints, sig + (32 + (32 * (17 + 1)) * 4), 4, 80))
    return 0;
  for (int j = 0; j < 4; j++)
    large |= fastpq_dsa_z_ntt44_avx512y(&w->z[j], sig + 32 + (32 * (17 + 1)) * j, w->scratch);
  short_state(w->ball, sig, 32);
  return !large;
}
static __attribute__((noinline)) void row_of_w144(verifying44 * w, size_t i, const dsa_poly *a, const uint8_t *t1) {
  uint8_t *w1 = w->commitment + 64 + (44 == 44 ? 192 : 128) * i;
  if (t1)
    fastpq_dsa_prepare_t1_avx512y(&w->t1, t1 + 320 * i, w->scratch);
  memcpy(w1, w->hints[i], 32);
  fastpq_dsa_verify_row44_avx512y(w1, a, w->z, t1 ? 0 : i * sizeof w->t1, &w->c, w->scratch);
  if (i == 4 - 1)
    end_at(w->commitment, 64 + (44 == 44 ? 192 : 128) * 4);
}
static __attribute__((noinline)) int verify44(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying44 w[1];
  row44 rows[3];
  const dsa_tail *t1 = &w->t1;
  const uint8_t *packed = pk + 32;
  uint64_t state[25];
  uint8_t last[136], tr[64];
  int whole = 1, kept = 0;
  if (!read44(w, sig))
    return 0;
  pad(last, pk + (32 + 320 * 4), (32 + 320 * 4), 0x1f);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0100, 0x1f0101, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 4) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 4, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0103, 0x1f0200}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x1000001u, pk, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x8, w->ball, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (32 + 320 * 4) / 136 ? pk + 136 * (5) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((5) < (32 + 320 * 4) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (32 + 320 * 4) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 3, 39)) return 0; spread(w->terms, w->offsets, 39); fastpq_dsa_verify_c44_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); row_of_w144(w, 0, rows[kept ? (0) : (0) % 3].a, packed); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((6) < (32 + 320 * 4) / 136 ? pk + 136 * (6) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((6) < (32 + 320 * 4) / 136 ? pk + 136 * (6) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((6) < (32 + 320 * 4) / 136 ? pk + 136 * (6) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), ((9) < (32 + 320 * 4) / 136 ? pk + 136 * (9) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((9) < (32 + 320 * 4) / 136 ? pk + 136 * (9) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((9) < (32 + 320 * 4) / 136 ? pk + 136 * (9) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 7, 2, P, 1, 0); memcpy(tr, (P->out + (0) * 896 + (168 * ((4) % 5))), 64); row_of_w144(w, 1, rows[kept ? (1) : (1) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0201, 0x1f0202, 0x1f0203, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 9, 4, P, 0, 0); row_of_w144(w, 2, rows[kept ? (2) : (2) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0301, 0x1f0302, 0x1f0303}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->commitment, mu ? mu : (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), (w->commitment + 136 * (0)), zeros, (4) | (0 ? ((size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries44(rows, kept, 13, 3, P, 1, 0); row_of_w144(w, 3, rows[kept ? (3) : (3) % 3].a, packed); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (4)), 3); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 32);
  return whole;
}
static __attribute__((noinline)) int verify_kept44(const verifier44 * key, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying44 w[1];
  const row44 *rows = key->a;
  const dsa_tail *t1 = key->t1;
  const uint8_t *packed = 0, *tr = key->tr;
  uint64_t state[25];
  int whole = 1, kept = 1;
  if (!read44(w, sig))
    return 0;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, w->ball, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x2, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 0, 39)) return 0; spread(w->terms, w->offsets, 39); fastpq_dsa_verify_c44_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); memcpy(w->commitment, mu ? mu : (P->out + (1) * 896 + (168 * ((0) % 5))), 64); row_of_w144(w, 0, rows[kept ? (0) : (0) % 3].a, packed); row_of_w144(w, 1, rows[kept ? (1) : (1) % 3].a, packed); row_of_w144(w, 2, rows[kept ? (2) : (2) % 3].a, packed); row_of_w144(w, 3, rows[kept ? (3) : (3) % 3].a, packed); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (0)), 7); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 32);
  return whole;
}
int fastpq_mldsa44_verify_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length) {
  return context_length < 256 && verify44(pk, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa44_verify_mu_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *mu) { return verify44(pk, sig, 0, 0, 0, 0, mu); }
int fastpq_mldsa44_verify_prepared_avx512y(const fastpq_mldsa44_verifier *p, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                       size_t context_length) {
  return context_length < 256 && verify_kept44((const verifier44 *)p, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa44_verify_prepared_mu_avx512y(const fastpq_mldsa44_verifier *p, const uint8_t *sig, const uint8_t *mu) {
  return verify_kept44((const verifier44 *)p, sig, 0, 0, 0, 0, mu);
}
int fastpq_mldsa44_prepare_pk_avx512y(fastpq_mldsa44_verifier *p, const uint8_t *pk) {
  verifier44 *key = (verifier44 *)p;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  __attribute__((aligned(64))) uint64_t state[25] = {0};
  uint8_t last[136];
  pad(last, pk + (32 + 320 * 4), (32 + 320 * 4), 0x1f);
  absorb(state, pk, (32 + 320 * 4) / 136);
  absorb(state, last, 1);
  bytes_from(key->tr, state, 8);
  for (int i = 0; i < 4; i++)
    fastpq_dsa_prepare_t1_avx512y(&key->t1[i], pk + 32 + 320 * i, scratch);
  return expand44(key->a, pk);
}
typedef struct {
  dsa_poly a[5];
  uint8_t spare[64];
} row65;
typedef struct {
  uint8_t cpu[32], key[32], tr[64];
  row65 a[6];
  dsa_window s[5 + 6];
  dsa_tail t0[6];
} signer65;
typedef struct {
  uint8_t cpu[64], tr[64];
  row65 a[6];
  dsa_tail t1[6];
} verifier65;

static __attribute__((noinline)) int entries65(row65 * rows, int kept, size_t n, size_t count, const pool *P, size_t slot, size_t at) {
  int whole = 1;
  for (size_t end = n + count; n < end; n++, slot++)
    whole &= entry(rows[kept ? (n / 5) : (n / 5) % 3].a[n % 5].c, P, slot, at);
  return whole;
}
typedef struct {
  dsa_hat s1[5];
  __attribute__((aligned(64))) int8_t s[6 + 1][320];
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], seeds[128];
} making65;
static int small65(making65 * w, uint8_t *sk, size_t n, const pool *P, int slot, const uint8_t *first, const uint8_t *second) {
  int8_t *s = w->s[n < 5 ? 6 : n - 5];
  size_t count = fastpq_dsa_eta4_avx2(s, first, 0);
  ((void)0);
  if (count < 256) {
    count = fastpq_dsa_eta4_avx2(s, second, count);
    ((void)0);
  }
  if (count < 256) {
    further more;
    slot_out(more.s, (P->words + SLOTS_AT), slot);
    for (int b = 2; b < 4 && count < 256; b++) {
      count = fastpq_dsa_eta4_avx2(s, next_block(&more), count);
      ((void)0);
    }
    fastpq_edge_wipe_avx2(&more, sizeof more);
  }
  fastpq_dsa_pack_eta4_avx2(sk + 128 + (4 == 2 ? 96 : 128) * n, s);
  if (n < 5)
    fastpq_dsa_ntt_small_avx512y(&w->s1[n], s, w->scratch);
  return count == 256;
}
static __attribute__((noinline)) int generate65(uint8_t *pk, uint8_t *sk, const uint8_t *seed, row65 * rows, int kept) {
  pool P[1];
  making65 w[1];
  uint8_t last[136], *tr = sk + 64;
  int whole = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0506}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x10001u, seed, tail); } fastpq_keccak_run1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, 1, 168); fastpq_edge_copy_avx2(w->seeds, (P->out + (0) * 896 + (168 * ((0) % 5))), 128), ((void)0); memcpy(pk, w->seeds, 32), memcpy(sk, w->seeds, 32), fastpq_edge_copy_avx2(sk + 32, w->seeds + 96, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0100, 0x1f0101, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0103, 0x1f0104, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small65(w, sk, 0, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 1, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 2, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 3, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0007}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small65(w, sk, 4, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 5, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 6, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 7, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (0), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (0), rows[kept ? (0) : (0) % 3].a, w->s1, w->s[0], w->scratch); ((void)0); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (1), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (1), rows[kept ? (1) : (1) % 3].a, w->s1, w->s[1], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 12, 4, P, 0, 0); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (2), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (2), rows[kept ? (2) : (2) % 3].a, w->s1, w->s[2], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0301, 0x1f0302, 0x1f0303, 0x1f0304}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0404, 0x1f0500, 0x1f0501}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->seeds, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 24, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0008, 0x1f0009, 0x1f000a}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small65(w, sk, 8, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 9, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small65(w, sk, 10, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (3), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (3), rows[kept ? (3) : (3) % 3].a, w->s1, w->s[3], w->scratch); ((void)0); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (4), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (4), rows[kept ? (4) : (4) % 3].a, w->s1, w->s[4], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0502, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((7) < (32 + 320 * 6) / 136 ? pk + 136 * (7) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((7) < (32 + 320 * 6) / 136 ? pk + 136 * (7) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((7) < (32 + 320 * 6) / 136 ? pk + 136 * (7) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 27, 3, P, 1, 0); fastpq_dsa_key_row65_avx512y(pk + 32 + 320 * (5), sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * (5), rows[kept ? (5) : (5) % 3].a, w->s1, w->s[5], w->scratch); ((void)0); pad(last, pk + (32 + 320 * 6), (32 + 320 * 6), 0x1f); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((12) < (32 + 320 * 6) / 136 ? pk + 136 * (12) : last), 2); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((14) < (32 + 320 * 6) / 136 ? pk + 136 * (14) : last), 1); memcpy(tr, (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 384);
  fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  fastpq_edge_wipe_avx2(w, sizeof *w);
  if (!whole)
    forget(sk, (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * 6);
  return whole;
}
int fastpq_mldsa65_keygen_avx512y(uint8_t *pk, uint8_t *sk, const uint8_t *seed) {
  row65 rows[3];
  return generate65(pk, sk, seed, rows, 0);
}
static int open65(dsa_window *s, const uint8_t *sk, void *scratch) {
  size_t bad = 0;
  for (int n = 0; n < 5 + 6; n++) {
    size_t verdict = fastpq_dsa_windows4_avx512y(&s[n], sk + 128 + (4 == 2 ? 96 : 128) * n, scratch);
    ((void)0);
    bad |= verdict;
  }
  return !bad;
}
static int keep65(signer65 * key, const uint8_t *sk) {
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  int whole = open65(key->s, sk, scratch);
  for (int i = 0; i < 6; i++)
    fastpq_dsa_prepare_t0_avx512y(&key->t0[i], sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * i, scratch);
  fastpq_edge_copy_avx2(key->key, sk + 32, 32);
  memcpy(key->tr, sk + 64, 64);
  fastpq_edge_wipe_avx2(scratch, sizeof scratch);
  return whole;
}
int fastpq_mldsa65_keygen_prepared_avx512y(uint8_t *pk, fastpq_mldsa65_signer *p, const uint8_t *seed) {
  __attribute__((aligned(64))) uint8_t sk[((128 + (4 == 2 ? 96 : 128) * (5 + 6)) + 416 * 6 + 63) / 64 * 64];
  int whole = generate65(pk, sk, seed, ((signer65 *)p)->a, 1) && keep65((signer65 *)p, sk);
  fastpq_edge_wipe_avx2(sk, sizeof sk);
  return whole;
}
static __attribute__((noinline)) int expand65(row65 * rows, const uint8_t *rho) {
  pool P[1];
  int whole = 1, kept = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0100, 0x1f0101, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0103, 0x1f0104, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 12, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0301, 0x1f0302, 0x1f0303, 0x1f0304}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404, 0x1f0500, 0x1f0501, 0x1f0502}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 24, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x3) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 28, 2, P, 0, 0);
  return whole;
}
int fastpq_mldsa65_prepare_sk_avx512y(fastpq_mldsa65_signer *p, const uint8_t *sk) {
  int whole = expand65(((signer65 *)p)->a, sk);
  return whole & keep65((signer65 *)p, sk);
}
typedef struct {
  __attribute__((aligned(64))) uint8_t ring[((4 - 1) ? ((5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 5 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 5 + 1)][(4 * 896)];
  __attribute__((aligned(64))) uint64_t s[32 * 4];
  dsa_hat y[5];
  dsa_low low[6];
  dsa_tail t0;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], z[5 * (32 * (19 + 1)) + 64], commitment[136 * ((64 + (65 == 44 ? 192 : 128) * 6) / 136 + 1) + 64], keyed[136], sigma[64], hints[6][32];
  dsa_tail c;
  dsa_aimed aimed;
  uint8_t ball[136];
  uint16_t offsets[64];
  const uint8_t *mask[(5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 5 + 4 - 1) + 5];
  size_t kappa, begun, made;
  size_t ones;
  size_t blocks;
  size_t area, used;
  uint8_t *out;
} signing65;
static inline __attribute__((always_inline)) void place65(signing65 * w, size_t first, size_t width) {
  size_t areas = (width + 4 - 1) / 4;
  if (w->area + areas > ((4 - 1) ? ((5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 5 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 5 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 5 + 1))
    w->area = 1;
  w->out = (uint8_t *)w->ring + w->area * sizeof w->ring[0];
  w->area += areas;
  w->used = w->area > w->used ? w->area : w->used;
  for (size_t j = first; j < width; j++, w->begun++)
    w->mask[w->begun] = w->out + j * 896;
}
static inline __attribute__((always_inline)) void begin65(signing65 * w, size_t first, size_t width) {
  __attribute__((aligned(64))) uint64_t tail[4];
  for (size_t j = 0; j < 4; j++)
    tail[j] = ((w->kappa + w->begun + j - first) & 0xffff) | 0x1f << 16;
  fastpq_keccak_seed8_avx512y(w->s, (((size_t)1 << width) - ((size_t)1 << first)) * 0x10001u, w->sigma, tail);
  place65(w, first, width);
}
static void fill65(signing65 * w, size_t wanted) {
  if (w->made < wanted && w->blocks < 5) {
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, zeros, zeros, (5 - w->blocks) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    w->made = w->begun, w->blocks = 5;
  }
  for (; w->made < wanted; w->made = w->begun)
    if (wanted - w->made > 4) {
      begin65(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    } else {
      begin65(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    }
}
static const uint8_t *ride65(signing65 * w, const uint8_t *in, size_t count, size_t wanted) {
  for (;;) {
    if (w->blocks == 5) {
      if (!(4 - 1) || w->begun >= wanted) {
        if (count == 1)
          fastpq_keccak_run1_avx512y(w->s, w->ring[0], in, zeros, 1, 136);
        else
          fastpq_keccak_chain1_avx512y(w->s, w->ring[0], in, count);
        return w->ring[0];
      }
      begin65(w, 1, 4);
      w->blocks = 0;
    }
    size_t n = count < 5 - w->blocks ? count : 5 - w->blocks;
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, in, zeros, (n) | (0 ? ((size_t)(sizeof(in) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(in) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    in += 136 * n, count -= n, w->blocks += n;
    if (w->blocks == 5)
      w->made = w->begun;
    if (count == 0)
      return w->out + 136 * (w->blocks - 1);
  }
}
static inline __attribute__((always_inline)) const uint8_t *commit65(signing65 * w, const row65 * a) {
  fill65(w, 5);
  for (size_t j = 0; j < 5; j++)
    fastpq_dsa_mask_ntt19_avx512y(&w->y[j], w->mask[j], w->scratch);
  for (size_t i = 0; i < 6; i++)
    fastpq_dsa_commit_row65_avx512y(w->commitment + 64 + (65 == 44 ? 192 : 128) * i, &w->low[i], a[i].a, w->y, w->scratch);
  end_at(w->commitment, 64 + (65 == 44 ? 192 : 128) * 6);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_edge_copy_avx2(w->ball, ride65(w, w->commitment, ((64 + (65 == 44 ? 192 : 128) * 6) / 136 + 1), 2 * 5 + (4 > 2 ? 4 - 2 : 0)), 48);
  ((void)0);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  return ride65(w, w->ball, 1, 2 * 5 + (4 > 2 ? 4 - 2 : 0));
}
static int attempt65(signing65 * w, const row65 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  size_t verdict;
  const uint8_t *bytes = commit65(w, a);
  ((void)0);
  if (!challenge(w->offsets, bytes, w->s, 0, 49))
    return -1;
  fastpq_dsa_aim65_avx512y(&w->aimed, w->offsets, s);
  for (size_t j = 0; j < 5; j++) {
    verdict = fastpq_dsa_z_65_avx512y(w->z + (32 * (19 + 1)) * j, w->mask[j], &w->aimed, j * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  for (size_t i = 0; i < 6; i++) {
    verdict = fastpq_dsa_r0_65_avx512y(&w->low[i], &w->aimed, (5 + i) * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  fastpq_dsa_hint_c65_avx512y(&w->c, w->offsets, t0, w->scratch);
  w->ones = 0;
  for (size_t i = 0; i < 6; i++) {
    if (packed)
      fastpq_dsa_prepare_t0_avx512y(&w->t0, packed + 416 * i, w->scratch);
    verdict = fastpq_dsa_hint65_avx512y(w->hints[i], &w->low[i], w->commitment + 64 + (65 == 44 ? 192 : 128) * i, packed ? 0 : i * sizeof *t0, &w->c, w->scratch);
    ((void)0);
    w->ones += verdict;
  }
  if (55 < w->ones)
    return 0;
  return 1;
}
static inline __attribute__((always_inline)) void start65(signing65 * w, const uint8_t *key, const uint8_t *rnd) {
  w->kappa = 0, w->begun = 0, w->made = 0, w->blocks = 5, w->area = 1, w->used = 1;
  fastpq_edge_copy_avx2(w->keyed, key, 32);
  fastpq_edge_copy_avx2(w->keyed + 32, rnd, 32);
  end_at(w->keyed, 128);
  end_at(w->ball, 48);
}
static int finish65(uint8_t *sig, signing65 * w, int whole, const row65 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  int accepted = 0;
  if (whole)
    for (size_t n = 0; n < 1024; n++) {
      accepted = attempt65(w, a, s, t0, packed);
      if (accepted)
        break;
      w->kappa += 5, w->begun -= 5, w->made -= 5;
      for (size_t i = 0; i < w->begun; i++)
        w->mask[i] = w->mask[i + 5];
    }
  if (accepted == 1) {
    ((void)0);
    ((void)0);
    memcpy(sig, w->ball, 48);
    memcpy(sig + 48, w->z, 5 * (32 * (19 + 1)));
    pack_hints(sig + (48 + (32 * (19 + 1)) * 5), (const uint8_t *)w->hints, 6, 55);
  }
  fastpq_edge_wipe_avx2(w->ring, w->used * sizeof w->ring[0]);
  fastpq_edge_wipe_avx2(w->s, sizeof *w - (size_t)25088);
  return accepted == 1;
}
static __attribute__((noinline)) int sign65(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu, const uint8_t *rnd) {
  dsa_window s[5 + 6];
  row65 rows[6];
  signing65 w[1];
  int kept = 1, whole = open65(s, sk, w->scratch);
  start65(w, sk + 32, rnd);
  {
    pool P[1];
    uint64_t state[25];
    const uint8_t *rho = sk, *tr = sk + 64;
    { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0100, 0x1f0101, 0x1f0102}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0103, 0x1f0104, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 12, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0301, 0x1f0302, 0x1f0303, 0x1f0304}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0404, 0x1f0500, 0x1f0501}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, rho, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->keyed + 64, mu ? mu : (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), w->keyed, zeros, (1) | (0 ? ((size_t)(sizeof(w->keyed) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(w->keyed) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->sigma, (P->out + (0) * 896 + (168 * ((1) % 5))), 64), place65(w, 0, 5), w->made = 5; fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 24, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, w->sigma, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); join_blocks(w->out + (0) * 896, (P->out + (0) * 896 + (0)), 0); join_blocks(w->out + (1) * 896, (P->out + (1) * 896 + (0)), 0); join_blocks(w->out + (2) * 896, (P->out + (2) * 896 + (0)), 0); join_blocks(w->out + (3) * 896, (P->out + (3) * 896 + (0)), 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0502, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x1000001u, rho, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f0004}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x8) * 0x10001u, w->sigma, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); join_blocks(w->out + (4) * 896, (P->out + (3) * 896 + (0)), 0); whole &= entries65(rows, kept, 27, 3, P, 0, 0); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 896);
    fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  }
  memcpy(w->commitment, w->keyed + 64, 64);
  whole = finish65(sig, w, whole, rows, s, &w->t0, sk + (128 + (4 == 2 ? 96 : 128) * (5 + 6)));
  fastpq_edge_wipe_avx2(s, sizeof s);
  return whole;
}
int fastpq_mldsa65_sign_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length, const uint8_t *rnd) {
  return context_length < 256 && sign65(sig, sk, text, length, context, context_length, 0, rnd);
}
int fastpq_mldsa65_sign_mu_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *mu, const uint8_t *rnd) { return sign65(sig, sk, 0, 0, 0, 0, mu, rnd); }
int fastpq_mldsa65_sign_prepared_mu_avx512y(uint8_t *sig, const fastpq_mldsa65_signer *p, const uint8_t *mu, const uint8_t *rnd) {
  const signer65 *key = (const signer65 *)p;
  signing65 w[1];
  start65(w, key->key, rnd);
  memcpy(w->keyed + 64, mu, 64);
  memcpy(w->commitment, mu, 64);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_keccak_chain1_avx512y(w->s, w->ring[0], w->keyed, 1);
  fastpq_edge_copy_avx2(w->sigma, w->ring[0], 64);
  return finish65(sig, w, 1, key->a, key->s, key->t0, 0);
}
int fastpq_mldsa65_sign_prepared_avx512y(uint8_t *sig, const fastpq_mldsa65_signer *p, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length,
                     const uint8_t *rnd) {
  uint8_t mu[64];
  return fastpq_mldsa_mu_avx512y(mu, ((const signer65 *)p)->tr, 0, context, context_length, text, length) && fastpq_mldsa65_sign_prepared_mu_avx512y(sig, p, mu, rnd);
}
typedef struct {
  dsa_hat z[5];
  dsa_tail c, t1;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], commitment[136 * ((64 + (65 == 44 ? 192 : 128) * 6) / 136 + 1) + 64], hints[6][32];
  __attribute__((aligned(64))) int8_t terms[256];
  uint64_t ball[25];
  uint16_t offsets[64];
} verifying65;
static int read65(verifying65 * w, const uint8_t *sig) {
  size_t large = 0;
  if (!unpack_hints((uint8_t *)w->hints, sig + (48 + (32 * (19 + 1)) * 5), 6, 55))
    return 0;
  for (int j = 0; j < 5; j++)
    large |= fastpq_dsa_z_ntt65_avx512y(&w->z[j], sig + 48 + (32 * (19 + 1)) * j, w->scratch);
  short_state(w->ball, sig, 48);
  return !large;
}
static __attribute__((noinline)) void row_of_w165(verifying65 * w, size_t i, const dsa_poly *a, const uint8_t *t1) {
  uint8_t *w1 = w->commitment + 64 + (65 == 44 ? 192 : 128) * i;
  if (t1)
    fastpq_dsa_prepare_t1_avx512y(&w->t1, t1 + 320 * i, w->scratch);
  memcpy(w1, w->hints[i], 32);
  fastpq_dsa_verify_row65_avx512y(w1, a, w->z, t1 ? 0 : i * sizeof w->t1, &w->c, w->scratch);
  if (i == 6 - 1)
    end_at(w->commitment, 64 + (65 == 44 ? 192 : 128) * 6);
}
static __attribute__((noinline)) int verify65(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying65 w[1];
  row65 rows[3];
  const dsa_tail *t1 = &w->t1;
  const uint8_t *packed = pk + 32;
  uint64_t state[25];
  uint8_t last[136], tr[64];
  int whole = 1, kept = 0;
  if (!read65(w, sig))
    return 0;
  pad(last, pk + (32 + 320 * 6), (32 + 320 * 6), 0x1f);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0000, 0x1f0001, 0x1f0002}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 6) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 0, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0003, 0x1f0004, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (32 + 320 * 6) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 3, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((10) < (32 + 320 * 6) / 136 ? pk + 136 * (10) : last), zeros, (4) | (0 ? ((size_t)(sizeof(((10) < (32 + 320 * 6) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((10) < (32 + 320 * 6) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), ((14) < (32 + 320 * 6) / 136 ? pk + 136 * (14) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((14) < (32 + 320 * 6) / 136 ? pk + 136 * (14) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((14) < (32 + 320 * 6) / 136 ? pk + 136 * (14) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 6, 3, P, 1, 0); memcpy(tr, (P->out + (0) * 896 + (168 * ((4) % 5))), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0104, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x7) * 0x1000001u, pk, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x8, w->ball, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 3, 49)) return 0; spread(w->terms, w->offsets, 49); fastpq_dsa_verify_c65_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); row_of_w165(w, 0, rows[kept ? (0) : (0) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x8, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->commitment, mu ? mu : (P->out + (3) * 896 + (168 * ((1) % 5))), 64); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 9, 3, P, 0, 0); row_of_w165(w, 1, rows[kept ? (1) : (1) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0300}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 12, 4, P, 0, 0); row_of_w165(w, 2, rows[kept ? (2) : (2) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0301, 0x1f0302, 0x1f0303, 0x1f0304}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 16, 4, P, 0, 0); row_of_w165(w, 3, rows[kept ? (3) : (3) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404, 0x1f0500, 0x1f0501, 0x1f0502}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 24, 4, P, 0, 0); row_of_w165(w, 4, rows[kept ? (4) : (4) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x1000001u, pk, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (0)), zeros, (5) | (0 ? ((size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries65(rows, kept, 28, 2, P, 1, 0); row_of_w165(w, 5, rows[kept ? (5) : (5) % 3].a, packed); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (5)), 2); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 48);
  return whole;
}
static __attribute__((noinline)) int verify_kept65(const verifier65 * key, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying65 w[1];
  const row65 *rows = key->a;
  const dsa_tail *t1 = key->t1;
  const uint8_t *packed = 0, *tr = key->tr;
  uint64_t state[25];
  int whole = 1, kept = 1;
  if (!read65(w, sig))
    return 0;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, w->ball, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x2, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 0, 49)) return 0; spread(w->terms, w->offsets, 49); fastpq_dsa_verify_c65_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); memcpy(w->commitment, mu ? mu : (P->out + (1) * 896 + (168 * ((0) % 5))), 64); row_of_w165(w, 0, rows[kept ? (0) : (0) % 3].a, packed); row_of_w165(w, 1, rows[kept ? (1) : (1) % 3].a, packed); row_of_w165(w, 2, rows[kept ? (2) : (2) % 3].a, packed); row_of_w165(w, 3, rows[kept ? (3) : (3) % 3].a, packed); row_of_w165(w, 4, rows[kept ? (4) : (4) % 3].a, packed); row_of_w165(w, 5, rows[kept ? (5) : (5) % 3].a, packed); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (0)), 7); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 48);
  return whole;
}
int fastpq_mldsa65_verify_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length) {
  return context_length < 256 && verify65(pk, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa65_verify_mu_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *mu) { return verify65(pk, sig, 0, 0, 0, 0, mu); }
int fastpq_mldsa65_verify_prepared_avx512y(const fastpq_mldsa65_verifier *p, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                       size_t context_length) {
  return context_length < 256 && verify_kept65((const verifier65 *)p, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa65_verify_prepared_mu_avx512y(const fastpq_mldsa65_verifier *p, const uint8_t *sig, const uint8_t *mu) {
  return verify_kept65((const verifier65 *)p, sig, 0, 0, 0, 0, mu);
}
int fastpq_mldsa65_prepare_pk_avx512y(fastpq_mldsa65_verifier *p, const uint8_t *pk) {
  verifier65 *key = (verifier65 *)p;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  __attribute__((aligned(64))) uint64_t state[25] = {0};
  uint8_t last[136];
  pad(last, pk + (32 + 320 * 6), (32 + 320 * 6), 0x1f);
  absorb(state, pk, (32 + 320 * 6) / 136);
  absorb(state, last, 1);
  bytes_from(key->tr, state, 8);
  for (int i = 0; i < 6; i++)
    fastpq_dsa_prepare_t1_avx512y(&key->t1[i], pk + 32 + 320 * i, scratch);
  return expand65(key->a, pk);
}
typedef struct {
  dsa_poly a[7];
  uint8_t spare[64];
} row87;
typedef struct {
  uint8_t cpu[32], key[32], tr[64];
  row87 a[8];
  dsa_window s[7 + 8];
  dsa_tail t0[8];
} signer87;
typedef struct {
  uint8_t cpu[64], tr[64];
  row87 a[8];
  dsa_tail t1[8];
} verifier87;

static __attribute__((noinline)) int entries87(row87 * rows, int kept, size_t n, size_t count, const pool *P, size_t slot, size_t at) {
  int whole = 1;
  for (size_t end = n + count; n < end; n++, slot++)
    whole &= entry(rows[kept ? (n / 7) : (n / 7) % 3].a[n % 7].c, P, slot, at);
  return whole;
}
typedef struct {
  dsa_hat s1[7];
  __attribute__((aligned(64))) int8_t s[8 + 1][320];
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], seeds[128];
} making87;
static int small87(making87 * w, uint8_t *sk, size_t n, const pool *P, int slot, const uint8_t *first, const uint8_t *second) {
  int8_t *s = w->s[n < 7 ? 8 : n - 7];
  size_t count = fastpq_dsa_eta2_avx2(s, first, 0);
  ((void)0);
  if (count < 256) {
    count = fastpq_dsa_eta2_avx2(s, second, count);
    ((void)0);
  }
  if (count < 256) {
    further more;
    slot_out(more.s, (P->words + SLOTS_AT), slot);
    for (int b = 2; b < 4 && count < 256; b++) {
      count = fastpq_dsa_eta2_avx2(s, next_block(&more), count);
      ((void)0);
    }
    fastpq_edge_wipe_avx2(&more, sizeof more);
  }
  fastpq_dsa_pack_eta2_avx2(sk + 128 + (2 == 2 ? 96 : 128) * n, s);
  if (n < 7)
    fastpq_dsa_ntt_small_avx512y(&w->s1[n], s, w->scratch);
  return count == 256;
}
static __attribute__((noinline)) int generate87(uint8_t *pk, uint8_t *sk, const uint8_t *seed, row87 * rows, int kept) {
  pool P[1];
  making87 w[1];
  uint8_t last[136], *tr = sk + 64;
  int whole = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0708}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x10001u, seed, tail); } fastpq_keccak_run1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, 1, 168); fastpq_edge_copy_avx2(w->seeds, (P->out + (0) * 896 + (168 * ((0) % 5))), 128), ((void)0); memcpy(pk, w->seeds, 32), memcpy(sk, w->seeds, 32), fastpq_edge_copy_avx2(sk + 32, w->seeds + 96, 32); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0101, 0x1f0102, 0x1f0103, 0x1f0104}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0105, 0x1f0106, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 12, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0205}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 0, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 1, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 2, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 3, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0007}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 4, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 5, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 6, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 7, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (0), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (0), rows[kept ? (0) : (0) % 3].a, w->s1, w->s[0], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0206, 0x1f0300, 0x1f0301, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0303, 0x1f0304, 0x1f0305, 0x1f0306}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 24, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0008, 0x1f0009, 0x1f000a, 0x1f000b}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 8, P, 0, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->out + (0) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 9, P, 1, (P->out + (1) * 896 + (168 * ((0) % 5))), (P->out + (1) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 10, P, 2, (P->out + (2) * 896 + (168 * ((0) % 5))), (P->out + (2) * 896 + (168 * ((0 + 1) % 5)))); whole &= small87(w, sk, 11, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (1), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (1), rows[kept ? (1) : (1) % 3].a, w->s1, w->s[1], w->scratch); ((void)0); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (2), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (2), rows[kept ? (2) : (2) % 3].a, w->s1, w->s[2], w->scratch); ((void)0); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (3), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (3), rows[kept ? (3) : (3) % 3].a, w->s1, w->s[3], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 28, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404, 0x1f0405, 0x1f0406, 0x1f0500}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 32, 4, P, 0, 0); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (4), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (4), rows[kept ? (4) : (4) % 3].a, w->s1, w->s[4], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0501, 0x1f0502, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 36, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0505, 0x1f0506, 0x1f0600, 0x1f0601}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 40, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0602, 0x1f0603, 0x1f0604, 0x1f0605}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 44, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0606, 0x1f0700, 0x1f0701}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->seeds, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 48, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0702, 0x1f0703, 0x1f0704}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, w->seeds, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 51, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0705, 0x1f0706}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x1000001u, w->seeds, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f000c}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x8) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 12, P, 3, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->out + (3) * 896 + (168 * ((0 + 1) % 5)))); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (5), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (5), rows[kept ? (5) : (5) % 3].a, w->s1, w->s[5], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f000d}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x8) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), ((12) < (32 + 320 * 8) / 136 ? pk + 136 * (12) : last), zeros, (2) | (0 ? ((size_t)(sizeof(((12) < (32 + 320 * 8) / 136 ? pk + 136 * (12) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((12) < (32 + 320 * 8) / 136 ? pk + 136 * (12) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 13, P, 3, (P->out + (3) * 896 + (168 * ((2) % 5))), (P->out + (3) * 896 + (168 * ((2 + 1) % 5)))); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (6), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (6), rows[kept ? (6) : (6) % 3].a, w->s1, w->s[6], w->scratch); ((void)0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x1f000e}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0x8) * 0x10001u, (w->seeds + 32), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), ((14) < (32 + 320 * 8) / 136 ? pk + 136 * (14) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((14) < (32 + 320 * 8) / 136 ? pk + 136 * (14) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((14) < (32 + 320 * 8) / 136 ? pk + 136 * (14) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 54, 2, P, 1, 0); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= small87(w, sk, 14, P, 3, (P->out + (3) * 896 + (168 * ((4) % 5))), (P->out + (3) * 896 + (168 * ((4 + 1) % 5)))); fastpq_dsa_key_row87_avx512y(pk + 32 + 320 * (7), sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * (7), rows[kept ? (7) : (7) % 3].a, w->s1, w->s[7], w->scratch); ((void)0); pad(last, pk + (32 + 320 * 8), (32 + 320 * 8), 0x1f); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((16) < (32 + 320 * 8) / 136 ? pk + 136 * (16) : last), 3); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((19) < (32 + 320 * 8) / 136 ? pk + 136 * (19) : last), 1); memcpy(tr, (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 384); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 896);
  fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  fastpq_edge_wipe_avx2(w, sizeof *w);
  if (!whole)
    forget(sk, (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * 8);
  return whole;
}
int fastpq_mldsa87_keygen_avx512y(uint8_t *pk, uint8_t *sk, const uint8_t *seed) {
  row87 rows[3];
  return generate87(pk, sk, seed, rows, 0);
}
static int open87(dsa_window *s, const uint8_t *sk, void *scratch) {
  size_t bad = 0;
  for (int n = 0; n < 7 + 8; n++) {
    size_t verdict = fastpq_dsa_windows2_avx512y(&s[n], sk + 128 + (2 == 2 ? 96 : 128) * n, scratch);
    ((void)0);
    bad |= verdict;
  }
  return !bad;
}
static int keep87(signer87 * key, const uint8_t *sk) {
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  int whole = open87(key->s, sk, scratch);
  for (int i = 0; i < 8; i++)
    fastpq_dsa_prepare_t0_avx512y(&key->t0[i], sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * i, scratch);
  fastpq_edge_copy_avx2(key->key, sk + 32, 32);
  memcpy(key->tr, sk + 64, 64);
  fastpq_edge_wipe_avx2(scratch, sizeof scratch);
  return whole;
}
int fastpq_mldsa87_keygen_prepared_avx512y(uint8_t *pk, fastpq_mldsa87_signer *p, const uint8_t *seed) {
  __attribute__((aligned(64))) uint8_t sk[((128 + (2 == 2 ? 96 : 128) * (7 + 8)) + 416 * 8 + 63) / 64 * 64];
  int whole = generate87(pk, sk, seed, ((signer87 *)p)->a, 1) && keep87((signer87 *)p, sk);
  fastpq_edge_wipe_avx2(sk, sizeof sk);
  return whole;
}
static __attribute__((noinline)) int expand87(row87 * rows, const uint8_t *rho) {
  pool P[1];
  int whole = 1, kept = 1;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0101, 0x1f0102, 0x1f0103, 0x1f0104}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0105, 0x1f0106, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 12, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0205}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0206, 0x1f0300, 0x1f0301, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0303, 0x1f0304, 0x1f0305, 0x1f0306}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 24, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 28, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404, 0x1f0405, 0x1f0406, 0x1f0500}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 32, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0501, 0x1f0502, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 36, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0505, 0x1f0506, 0x1f0600, 0x1f0601}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 40, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0602, 0x1f0603, 0x1f0604, 0x1f0605}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 44, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0606, 0x1f0700, 0x1f0701, 0x1f0702}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 48, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0703, 0x1f0704, 0x1f0705, 0x1f0706}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 52, 4, P, 0, 0);
  return whole;
}
int fastpq_mldsa87_prepare_sk_avx512y(fastpq_mldsa87_signer *p, const uint8_t *sk) {
  int whole = expand87(((signer87 *)p)->a, sk);
  return whole & keep87((signer87 *)p, sk);
}
typedef struct {
  __attribute__((aligned(64))) uint8_t ring[((4 - 1) ? ((7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 7 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 7 + 1)][(4 * 896)];
  __attribute__((aligned(64))) uint64_t s[32 * 4];
  dsa_hat y[7];
  dsa_low low[8];
  dsa_tail t0;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], z[7 * (32 * (19 + 1)) + 64], commitment[136 * ((64 + (87 == 44 ? 192 : 128) * 8) / 136 + 1) + 64], keyed[136], sigma[64], hints[8][32];
  dsa_tail c;
  dsa_aimed aimed;
  uint8_t ball[136];
  uint16_t offsets[64];
  const uint8_t *mask[(7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 7 + 4 - 1) + 7];
  size_t kappa, begun, made;
  size_t ones;
  size_t blocks;
  size_t area, used;
  uint8_t *out;
} signing87;
static inline __attribute__((always_inline)) void place87(signing87 * w, size_t first, size_t width) {
  size_t areas = (width + 4 - 1) / 4;
  if (w->area + areas > ((4 - 1) ? ((7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) > 4 ? 2 * 7 + (4 > 2 ? 4 - 2 : 0) + (4 - 1) - 1 : 7 + 4 - 1) + (4 - 1) - 2) / ((4 - 1) + !(4 - 1)) + 4 / 4 + 1 : 7 + 1))
    w->area = 1;
  w->out = (uint8_t *)w->ring + w->area * sizeof w->ring[0];
  w->area += areas;
  w->used = w->area > w->used ? w->area : w->used;
  for (size_t j = first; j < width; j++, w->begun++)
    w->mask[w->begun] = w->out + j * 896;
}
static inline __attribute__((always_inline)) void begin87(signing87 * w, size_t first, size_t width) {
  __attribute__((aligned(64))) uint64_t tail[4];
  for (size_t j = 0; j < 4; j++)
    tail[j] = ((w->kappa + w->begun + j - first) & 0xffff) | 0x1f << 16;
  fastpq_keccak_seed8_avx512y(w->s, (((size_t)1 << width) - ((size_t)1 << first)) * 0x10001u, w->sigma, tail);
  place87(w, first, width);
}
static void fill87(signing87 * w, size_t wanted) {
  if (w->made < wanted && w->blocks < 5) {
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, zeros, zeros, (5 - w->blocks) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    w->made = w->begun, w->blocks = 5;
  }
  for (; w->made < wanted; w->made = w->begun)
    if (wanted - w->made > 4) {
      begin87(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    } else {
      begin87(w, 0, 4);
      fastpq_keccak_run4_avx512y(w->s, w->out, zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    }
}
static const uint8_t *ride87(signing87 * w, const uint8_t *in, size_t count, size_t wanted) {
  for (;;) {
    if (w->blocks == 5) {
      if (!(4 - 1) || w->begun >= wanted) {
        if (count == 1)
          fastpq_keccak_run1_avx512y(w->s, w->ring[0], in, zeros, 1, 136);
        else
          fastpq_keccak_chain1_avx512y(w->s, w->ring[0], in, count);
        return w->ring[0];
      }
      begin87(w, 1, 4);
      w->blocks = 0;
    }
    size_t n = count < 5 - w->blocks ? count : 5 - w->blocks;
    fastpq_keccak_run4_avx512y(w->s, w->out + 136 * w->blocks, in, zeros, (n) | (0 ? ((size_t)(sizeof(in) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(in) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 136);
    in += 136 * n, count -= n, w->blocks += n;
    if (w->blocks == 5)
      w->made = w->begun;
    if (count == 0)
      return w->out + 136 * (w->blocks - 1);
  }
}
static inline __attribute__((always_inline)) const uint8_t *commit87(signing87 * w, const row87 * a) {
  fill87(w, 7);
  for (size_t j = 0; j < 7; j++)
    fastpq_dsa_mask_ntt19_avx512y(&w->y[j], w->mask[j], w->scratch);
  for (size_t i = 0; i < 8; i++)
    fastpq_dsa_commit_row87_avx512y(w->commitment + 64 + (87 == 44 ? 192 : 128) * i, &w->low[i], a[i].a, w->y, w->scratch);
  end_at(w->commitment, 64 + (87 == 44 ? 192 : 128) * 8);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_edge_copy_avx2(w->ball, ride87(w, w->commitment, ((64 + (87 == 44 ? 192 : 128) * 8) / 136 + 1), 2 * 7 + (4 > 2 ? 4 - 2 : 0)), 64);
  ((void)0);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  return ride87(w, w->ball, 1, 2 * 7 + (4 > 2 ? 4 - 2 : 0));
}
static int attempt87(signing87 * w, const row87 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  size_t verdict;
  const uint8_t *bytes = commit87(w, a);
  ((void)0);
  if (!challenge(w->offsets, bytes, w->s, 0, 60))
    return -1;
  fastpq_dsa_aim87_avx512y(&w->aimed, w->offsets, s);
  for (size_t j = 0; j < 7; j++) {
    verdict = fastpq_dsa_z_87_avx512y(w->z + (32 * (19 + 1)) * j, w->mask[j], &w->aimed, j * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  for (size_t i = 0; i < 8; i++) {
    verdict = fastpq_dsa_r0_87_avx512y(&w->low[i], &w->aimed, (7 + i) * sizeof *s, w->scratch);
    ((void)0);
    if (verdict)
      return 0;
  }
  fastpq_dsa_hint_c87_avx512y(&w->c, w->offsets, t0, w->scratch);
  w->ones = 0;
  for (size_t i = 0; i < 8; i++) {
    if (packed)
      fastpq_dsa_prepare_t0_avx512y(&w->t0, packed + 416 * i, w->scratch);
    verdict = fastpq_dsa_hint87_avx512y(w->hints[i], &w->low[i], w->commitment + 64 + (87 == 44 ? 192 : 128) * i, packed ? 0 : i * sizeof *t0, &w->c, w->scratch);
    ((void)0);
    w->ones += verdict;
  }
  if (75 < w->ones)
    return 0;
  return 1;
}
static inline __attribute__((always_inline)) void start87(signing87 * w, const uint8_t *key, const uint8_t *rnd) {
  w->kappa = 0, w->begun = 0, w->made = 0, w->blocks = 5, w->area = 1, w->used = 1;
  fastpq_edge_copy_avx2(w->keyed, key, 32);
  fastpq_edge_copy_avx2(w->keyed + 32, rnd, 32);
  end_at(w->keyed, 128);
  end_at(w->ball, 64);
}
static int finish87(uint8_t *sig, signing87 * w, int whole, const row87 * a, const dsa_window *s, const dsa_tail *t0, const uint8_t *packed) {
  int accepted = 0;
  if (whole)
    for (size_t n = 0; n < 1024; n++) {
      accepted = attempt87(w, a, s, t0, packed);
      if (accepted)
        break;
      w->kappa += 7, w->begun -= 7, w->made -= 7;
      for (size_t i = 0; i < w->begun; i++)
        w->mask[i] = w->mask[i + 7];
    }
  if (accepted == 1) {
    ((void)0);
    ((void)0);
    memcpy(sig, w->ball, 64);
    memcpy(sig + 64, w->z, 7 * (32 * (19 + 1)));
    pack_hints(sig + (64 + (32 * (19 + 1)) * 7), (const uint8_t *)w->hints, 8, 75);
  }
  fastpq_edge_wipe_avx2(w->ring, w->used * sizeof w->ring[0]);
  fastpq_edge_wipe_avx2(w->s, sizeof *w - (size_t)28672);
  return accepted == 1;
}
static __attribute__((noinline)) int sign87(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu, const uint8_t *rnd) {
  dsa_window s[7 + 8];
  row87 rows[8];
  signing87 w[1];
  int kept = 1, whole = open87(s, sk, w->scratch);
  start87(w, sk + 32, rnd);
  {
    pool P[1];
    uint64_t state[25];
    const uint8_t *rho = sk, *tr = sk + 64;
    { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0101, 0x1f0102, 0x1f0103, 0x1f0104}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 8, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0105, 0x1f0106, 0x1f0200, 0x1f0201}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 12, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0202, 0x1f0203, 0x1f0204, 0x1f0205}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 16, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0206, 0x1f0300, 0x1f0301, 0x1f0302}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 20, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0303, 0x1f0304, 0x1f0305, 0x1f0306}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 24, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0400, 0x1f0401, 0x1f0402, 0x1f0403}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 28, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0404, 0x1f0405, 0x1f0406, 0x1f0500}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 32, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0501, 0x1f0502, 0x1f0503, 0x1f0504}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 36, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0505, 0x1f0506, 0x1f0600, 0x1f0601}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 40, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0602, 0x1f0603, 0x1f0604, 0x1f0605}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 44, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0606, 0x1f0700, 0x1f0701, 0x1f0702}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, rho, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 48, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0703, 0x1f0704, 0x1f0705}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, rho, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->keyed + 64, mu ? mu : (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), w->keyed, zeros, (1) | (0 ? ((size_t)(sizeof(w->keyed) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(w->keyed) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_edge_copy_avx2(w->sigma, (P->out + (0) * 896 + (168 * ((1) % 5))), 64), place87(w, 0, 7), w->made = 7; fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (336)), zeros, zeros, (3) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 52, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xf) * 0x10001u, w->sigma, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); join_blocks(w->out + (0) * 896, (P->out + (0) * 896 + (0)), 0); join_blocks(w->out + (1) * 896, (P->out + (1) * 896 + (0)), 0); join_blocks(w->out + (2) * 896, (P->out + (2) * 896 + (0)), 0); join_blocks(w->out + (3) * 896, (P->out + (3) * 896 + (0)), 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0706}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x1) * 0x1000001u, rho, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0004, 0x1f0005, 0x1f0006}; fastpq_keccak_seed8_avx512y((P->words + SLOTS_AT), (0xe) * 0x10001u, w->sigma, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); join_blocks(w->out + (4) * 896, (P->out + (1) * 896 + (0)), 0); join_blocks(w->out + (5) * 896, (P->out + (2) * 896 + (0)), 0); join_blocks(w->out + (6) * 896, (P->out + (3) * 896 + (0)), 0); whole &= entries87(rows, kept, 55, 1, P, 0, 0); fastpq_edge_wipe_avx2((P->out + (0) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (1) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (2) * 896 + (0)), 896); fastpq_edge_wipe_avx2((P->out + (3) * 896 + (0)), 896);
    fastpq_edge_wipe_avx2((P->words + SLOTS_AT), 256 * 4);
  }
  memcpy(w->commitment, w->keyed + 64, 64);
  whole = finish87(sig, w, whole, rows, s, &w->t0, sk + (128 + (2 == 2 ? 96 : 128) * (7 + 8)));
  fastpq_edge_wipe_avx2(s, sizeof s);
  return whole;
}
int fastpq_mldsa87_sign_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length, const uint8_t *rnd) {
  return context_length < 256 && sign87(sig, sk, text, length, context, context_length, 0, rnd);
}
int fastpq_mldsa87_sign_mu_avx512y(uint8_t *sig, const uint8_t *sk, const uint8_t *mu, const uint8_t *rnd) { return sign87(sig, sk, 0, 0, 0, 0, mu, rnd); }
int fastpq_mldsa87_sign_prepared_mu_avx512y(uint8_t *sig, const fastpq_mldsa87_signer *p, const uint8_t *mu, const uint8_t *rnd) {
  const signer87 *key = (const signer87 *)p;
  signing87 w[1];
  start87(w, key->key, rnd);
  memcpy(w->keyed + 64, mu, 64);
  memcpy(w->commitment, mu, 64);
  fastpq_keccak_seed4_avx512y(w->s, 1, (const uint8_t *)nothing, nothing);
  fastpq_keccak_chain1_avx512y(w->s, w->ring[0], w->keyed, 1);
  fastpq_edge_copy_avx2(w->sigma, w->ring[0], 64);
  return finish87(sig, w, 1, key->a, key->s, key->t0, 0);
}
int fastpq_mldsa87_sign_prepared_avx512y(uint8_t *sig, const fastpq_mldsa87_signer *p, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length,
                     const uint8_t *rnd) {
  uint8_t mu[64];
  return fastpq_mldsa_mu_avx512y(mu, ((const signer87 *)p)->tr, 0, context, context_length, text, length) && fastpq_mldsa87_sign_prepared_mu_avx512y(sig, p, mu, rnd);
}
typedef struct {
  dsa_hat z[7];
  dsa_tail c, t1;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH], commitment[136 * ((64 + (87 == 44 ? 192 : 128) * 8) / 136 + 1) + 64], hints[8][32];
  __attribute__((aligned(64))) int8_t terms[256];
  uint64_t ball[25];
  uint16_t offsets[64];
} verifying87;
static int read87(verifying87 * w, const uint8_t *sig) {
  size_t large = 0;
  if (!unpack_hints((uint8_t *)w->hints, sig + (64 + (32 * (19 + 1)) * 7), 8, 75))
    return 0;
  for (int j = 0; j < 7; j++)
    large |= fastpq_dsa_z_ntt87_avx512y(&w->z[j], sig + 64 + (32 * (19 + 1)) * j, w->scratch);
  short_state(w->ball, sig, 64);
  return !large;
}
static __attribute__((noinline)) void row_of_w187(verifying87 * w, size_t i, const dsa_poly *a, const uint8_t *t1) {
  uint8_t *w1 = w->commitment + 64 + (87 == 44 ? 192 : 128) * i;
  if (t1)
    fastpq_dsa_prepare_t1_avx512y(&w->t1, t1 + 320 * i, w->scratch);
  memcpy(w1, w->hints[i], 32);
  fastpq_dsa_verify_row87_avx512y(w1, a, w->z, t1 ? 0 : i * sizeof w->t1, &w->c, w->scratch);
  if (i == 8 - 1)
    end_at(w->commitment, 64 + (87 == 44 ? 192 : 128) * 8);
}
static __attribute__((noinline)) int verify87(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying87 w[1];
  row87 rows[3];
  const dsa_tail *t1 = &w->t1;
  const uint8_t *packed = pk + 32;
  uint64_t state[25];
  uint8_t last[136], tr[64];
  int whole = 1, kept = 0;
  if (!read87(w, sig))
    return 0;
  pad(last, pk + (32 + 320 * 8), (32 + 320 * 8), 0x1f);
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0000, 0x1f0001, 0x1f0002, 0x1f0003}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 0, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0004, 0x1f0005, 0x1f0006, 0x1f0100}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 4, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0101, 0x1f0102, 0x1f0103}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((0) < (32 + 320 * 8) / 136 ? pk + 136 * (0) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 8, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0104, 0x1f0105, 0x1f0106}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((5) < (32 + 320 * 8) / 136 ? pk + 136 * (5) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 11, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0200, 0x1f0201, 0x1f0202}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last), zeros, (5) | (0 ? ((size_t)(sizeof(((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((10) < (32 + 320 * 8) / 136 ? pk + 136 * (10) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 14, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0203, 0x1f0204}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x1000001u, pk, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0, 0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x8, w->ball, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), ((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((15) < (32 + 320 * 8) / 136 ? pk + 136 * (15) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (3) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 3, 60)) return 0; spread(w->terms, w->offsets, 60); fastpq_dsa_verify_c87_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); row_of_w187(w, 0, rows[kept ? (0) : (0) % 3].a, packed); row_of_w187(w, 1, rows[kept ? (1) : (1) % 3].a, packed); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), ((16) < (32 + 320 * 8) / 136 ? pk + 136 * (16) : last), zeros, (3) | (0 ? ((size_t)(sizeof(((16) < (32 + 320 * 8) / 136 ? pk + 136 * (16) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((16) < (32 + 320 * 8) / 136 ? pk + 136 * (16) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (672)), ((19) < (32 + 320 * 8) / 136 ? pk + 136 * (19) : last), zeros, (1) | (0 ? ((size_t)(sizeof(((19) < (32 + 320 * 8) / 136 ? pk + 136 * (19) : last)) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(((19) < (32 + 320 * 8) / 136 ? pk + 136 * (19) : last)) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 17, 2, P, 1, 0); memcpy(tr, (P->out + (0) * 896 + (168 * ((4) % 5))), 64); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0205, 0x1f0206, 0x1f0300, 0x1f0301}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 19, 4, P, 0, 0); row_of_w187(w, 2, rows[kept ? (2) : (2) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0302, 0x1f0303, 0x1f0304, 0x1f0305}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 23, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0306, 0x1f0400, 0x1f0401, 0x1f0402}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 27, 4, P, 0, 0); row_of_w187(w, 3, rows[kept ? (3) : (3) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0403, 0x1f0404, 0x1f0405, 0x1f0406}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 31, 4, P, 0, 0); row_of_w187(w, 4, rows[kept ? (4) : (4) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0500, 0x1f0501, 0x1f0502, 0x1f0503}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 35, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0504, 0x1f0505, 0x1f0506, 0x1f0600}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 39, 4, P, 0, 0); row_of_w187(w, 5, rows[kept ? (5) : (5) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0601, 0x1f0602, 0x1f0603, 0x1f0604}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 43, 4, P, 0, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x1f0605, 0x1f0606, 0x1f0700, 0x1f0701}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xf) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (5) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 47, 4, P, 0, 0); row_of_w187(w, 6, rows[kept ? (6) : (6) % 3].a, packed); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0702, 0x1f0703, 0x1f0704}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0xe) * 0x1000001u, pk, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); memcpy(w->commitment, mu ? mu : (P->out + (0) * 896 + (168 * ((0) % 5))), 64); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (168)), zeros, zeros, (2) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (504)), (w->commitment + 136 * (0)), zeros, (2) | (0 ? ((size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof((w->commitment + 136 * (0))) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 51, 3, P, 1, 0); { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x1f0705, 0x1f0706}; fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), (0x6) * 0x1000001u, pk, tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (2)), zeros, (5) | (0 ? ((size_t)(sizeof((w->commitment + 136 * (2))) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof((w->commitment + 136 * (2))) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); whole &= entries87(rows, kept, 54, 2, P, 1, 0); row_of_w187(w, 7, rows[kept ? (7) : (7) % 3].a, packed); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (7)), 2); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 64);
  return whole;
}
static __attribute__((noinline)) int verify_kept87(const verifier87 * key, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                            size_t context_length, const uint8_t *mu) {
  pool P[1];
  verifying87 w[1];
  const row87 *rows = key->a;
  const dsa_tail *t1 = key->t1;
  const uint8_t *packed = 0, *tr = key->tr;
  uint64_t state[25];
  int whole = 1, kept = 1;
  if (!read87(w, sig))
    return 0;
  { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x1, w->ball, tail); } { static const __attribute__((aligned(4 > 4 ? 64 : 4 > 2 ? 32 : 16))) uint64_t tail[4] = {0x0, 0x0}; keccak_seed_state((P->words + SLOTS_AT), 0x2, (message_state(state, tr, 0, context, context_length, text, length), state), tail); } fastpq_keccak_run4_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), zeros, zeros, (1) | (0 ? ((size_t)(sizeof(zeros) == sizeof zeros) & (size_t)(sizeof(zeros) == sizeof zeros)) << 8 : (size_t)(sizeof(zeros) == sizeof zeros) << 8 | (size_t)(sizeof(zeros) == sizeof zeros) << 9), 168); if (!challenge(w->offsets, (P->out + (0) * 896 + (168 * ((0) % 5))), (P->words + SLOTS_AT), 0, 60)) return 0; spread(w->terms, w->offsets, 60); fastpq_dsa_verify_c87_avx512y(&w->c, w->offsets, t1, w->scratch, w->terms); memcpy(w->commitment, mu ? mu : (P->out + (1) * 896 + (168 * ((0) % 5))), 64); row_of_w187(w, 0, rows[kept ? (0) : (0) % 3].a, packed); row_of_w187(w, 1, rows[kept ? (1) : (1) % 3].a, packed); row_of_w187(w, 2, rows[kept ? (2) : (2) % 3].a, packed); row_of_w187(w, 3, rows[kept ? (3) : (3) % 3].a, packed); row_of_w187(w, 4, rows[kept ? (4) : (4) % 3].a, packed); row_of_w187(w, 5, rows[kept ? (5) : (5) % 3].a, packed); row_of_w187(w, 6, rows[kept ? (6) : (6) % 3].a, packed); row_of_w187(w, 7, rows[kept ? (7) : (7) % 3].a, packed); fastpq_keccak_seed4_avx512y((P->words + SLOTS_AT), 1, (const uint8_t *)nothing, nothing); fastpq_keccak_chain1_avx512y((P->words + SLOTS_AT), (P->out + (0) * 896 + (0)), (w->commitment + 136 * (0)), 9); whole = whole && !memcmp((P->out + (0) * 896 + (168 * ((0) % 5))), sig, 64);
  return whole;
}
int fastpq_mldsa87_verify_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context, size_t context_length) {
  return context_length < 256 && verify87(pk, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa87_verify_mu_avx512y(const uint8_t *pk, const uint8_t *sig, const uint8_t *mu) { return verify87(pk, sig, 0, 0, 0, 0, mu); }
int fastpq_mldsa87_verify_prepared_avx512y(const fastpq_mldsa87_verifier *p, const uint8_t *sig, const uint8_t *text, size_t length, const uint8_t *context,
                       size_t context_length) {
  return context_length < 256 && verify_kept87((const verifier87 *)p, sig, text, length, context, context_length, 0);
}
int fastpq_mldsa87_verify_prepared_mu_avx512y(const fastpq_mldsa87_verifier *p, const uint8_t *sig, const uint8_t *mu) {
  return verify_kept87((const verifier87 *)p, sig, 0, 0, 0, 0, mu);
}
int fastpq_mldsa87_prepare_pk_avx512y(fastpq_mldsa87_verifier *p, const uint8_t *pk) {
  verifier87 *key = (verifier87 *)p;
  __attribute__((aligned(64))) uint8_t scratch[DSA_SCRATCH];
  __attribute__((aligned(64))) uint64_t state[25] = {0};
  uint8_t last[136];
  pad(last, pk + (32 + 320 * 8), (32 + 320 * 8), 0x1f);
  absorb(state, pk, (32 + 320 * 8) / 136);
  absorb(state, last, 1);
  bytes_from(key->tr, state, 8);
  for (int i = 0; i < 8; i++)
    fastpq_dsa_prepare_t1_avx512y(&key->t1[i], pk + 32 + 320 * i, scratch);
  return expand87(key->a, pk);
}
