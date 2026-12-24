/* Shifted lattice keys, schemes 1 to 4. Link with libshifted_keys.a, -lpthread -ldl -lm. Formats are in README.md.
   Vectors are int32_t, polynomial by polynomial; an output pointer may be null. Functions of type int return 1 on success. */
#ifndef SHIFTED_KEYS_H
#define SHIFTED_KEYS_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
enum { SK_KEY = 2560, SK_SIG = 4672, SK_ROW = 7232, SK_EXPORT = 5952 };
typedef struct sk_params_t sk_params_t;
const sk_params_t *sk_params(int scheme, uint64_t net, const uint8_t chain[32]);
void sk_pid(const sk_params_t *, uint8_t pid[32]);
/* a[(7 k + j) 256 + i]: centered coefficients, or the transform of FIPS 204 in [0, q) */
void sk_matrix(const sk_params_t *, int transformed, int32_t a[8 * 7 * 256]);
/* the ledger's hash of n words under tag t */
void sk_hash(const sk_params_t *, uint64_t t, const uint8_t *words, size_t n, uint8_t out[32]);
void sk_export(const sk_params_t *, const uint8_t signer_seed[32], uint8_t out[SK_EXPORT]);
int sk_key_word(const sk_params_t *, const uint8_t export_[SK_EXPORT], uint8_t lk[32]);
/* The host's draw: writes the try and kd into the request, and returns the shifted key and the link's witness */
int sk_draw(const sk_params_t *, const uint8_t export_[SK_EXPORT], uint8_t *request, size_t len, uint8_t key[SK_KEY],
            uint8_t salt[64], int32_t h[2048], int32_t t1[2048], int32_t r[1792], int32_t e[2048]);
/* The signer: returns the length of the reply (at most 4,704; 1 or 33 for a refusal) */
size_t sk_reply(const sk_params_t *, const uint8_t signer_seed[32], const uint8_t build[32], const uint8_t *request, size_t len, uint8_t *reply);
void sk_kd(const sk_params_t *, uint8_t n, const uint8_t key[SK_KEY], uint8_t kd[32]);
/* bw is null except in scheme 3 */
void sk_mu(const sk_params_t *, const uint8_t kd[32], const uint8_t phi[32], uint8_t n, const uint8_t *bw, uint8_t mu[64]);
/* The verifier, with the witness of the signature relation */
int sk_verify(const sk_params_t *, const uint8_t key[SK_KEY], const uint8_t mu[64], const uint8_t sig[SK_SIG],
              int32_t z[1792], int32_t u[2048], int32_t w1[2048], int32_t c[256]);

/* The many-message key, scheme 4 */
enum { SKM_KEY = 2688, SKM_SIG = 5304, SKM_ROW = 7992, SKM_EXPORT = 4480, SKM_REQUEST = 162, SKM_REPLY = 5368 };
typedef struct skm_params_t skm_params_t;
const skm_params_t *skm_params(uint64_t net, const uint8_t chain[32]);
void skm_pid(const skm_params_t *, uint8_t pid[32]);
/* a[(11 k + j) 256 + i]; column 10 is b0 */
void skm_matrix(const skm_params_t *, int transformed, int32_t a[6 * 11 * 256]);
void skm_export(const skm_params_t *, const uint8_t signer_seed[32], uint8_t out[SKM_EXPORT]);
int skm_key_word(const skm_params_t *, const uint8_t export_[SKM_EXPORT], uint8_t lk[32]);
/* One try of the host's draw; 0 asks for a new theta */
int skm_try(const skm_params_t *, const uint8_t export_[SKM_EXPORT], const uint8_t theta[64], const uint8_t ob[32], uint8_t n, uint8_t key[SKM_KEY],
            uint8_t kd[32], uint8_t salt[64], int32_t h[1536], int32_t t1[1536], int32_t r[2560], int32_t e[1536]);
size_t skm_reply(const skm_params_t *, const uint8_t signer_seed[32], const uint8_t build[32], const uint8_t rnd[32], const uint8_t request[SKM_REQUEST], uint8_t *reply);
/* forms[128 t + a] are the linear forms of the spectral test */
int skm_verify(const skm_params_t *, const uint8_t row[SKM_ROW], const uint8_t message[32], uint8_t n,
               int32_t z0[256], int32_t z1[2560], int32_t rho[1536], int32_t w1[1536], int32_t forms[512]);
#ifdef __cplusplus
}
#endif
#endif
