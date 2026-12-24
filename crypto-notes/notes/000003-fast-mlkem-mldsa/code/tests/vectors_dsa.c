/* ML-DSA against the NIST and Wycheproof vectors, with encoded and with prepared keys. */
#include "vectors.h"
#define SAME(p, f) !memcmp(p, f.b, f.n)

/* mu for a message of any form; 0 if the context is too long or a given mu has the wrong length. */
static int mu_of(unsigned cpu, uint8_t mu[64], const uint8_t tr[64], const char *form, field m, field context) {
  fastpq_sha3 h;
  if (!strcmp(form, "pure"))
    return fastpq_mldsa_mu(cpu, mu, tr, 0, context.b, context.n, m.b, m.n);
  if (!strcmp(form, "mu"))
    return m.n == 64 && (memcpy(mu, m.b, 64), 1);
  if (m.n >= 2 && m.b[0] == 1 && m.n >= 2u + m.b[1]) /* a formatted HashML-DSA message */
    return fastpq_mldsa_mu(cpu, mu, tr, 1, m.b + 2, m.b[1], m.b + 2 + m.b[1], m.n - 2 - m.b[1]);
  fastpq_shake256_init(cpu, &h);
  fastpq_sha3_absorb(&h, tr, 64);
  fastpq_sha3_absorb(&h, m.b, m.n);
  fastpq_sha3_squeeze(&h, mu, 64);
  return 1;
}

#define SET(N)                                                                                                             \
  static int verify##N(unsigned cpu, int ok, const uint8_t *pk, const char *form, field m, field c, const uint8_t *sig) {  \
    static fastpq_mldsa##N##_verifier v;                                                                                   \
    uint8_t tr[64], mu[64];                                                                                                \
    fastpq_sha3 h;                                                                                                         \
    fastpq_shake256_init(cpu, &h);                                                                                         \
    fastpq_sha3_absorb(&h, pk, FASTPQ_MLDSA##N##_PK);                                                                      \
    fastpq_sha3_squeeze(&h, tr, 64);                                                                                       \
    if (!fastpq_mldsa##N##_prepare_pk(cpu, &v, pk))                                                                        \
      return 0;                                                                                                            \
    if (!strcmp(form, "pure") && (fastpq_mldsa##N##_verify(cpu, pk, sig, m.b, m.n, c.b, c.n) != ok ||                      \
                                  fastpq_mldsa##N##_verify_prepared(&v, sig, m.b, m.n, c.b, c.n) != ok))                   \
      return 0;                                                                                                            \
    if (!mu_of(cpu, mu, tr, form, m, c))                                                                                   \
      return !ok;                                                                                                          \
    return fastpq_mldsa##N##_verify_mu(cpu, pk, sig, mu) == ok && fastpq_mldsa##N##_verify_prepared_mu(&v, sig, mu) == ok; \
  }                                                                                                                        \
  static int set##N(unsigned cpu, field *f) {                                                                              \
    enum { PK = FASTPQ_MLDSA##N##_PK, SK = FASTPQ_MLDSA##N##_SK, SIG = FASTPQ_MLDSA##N##_SIG };                            \
    static fastpq_mldsa##N##_signer s;                                                                                     \
    uint8_t pk[PK], sk[SK], pk2[PK], sig[SIG], mu[64];                                                                     \
    const char *kind = f[0].text + 4;                                                                                      \
    int ok = f[2].text[0] == '1';                                                                                          \
    if (!strcmp(kind, "keygen"))                                                                                           \
      return fastpq_mldsa##N##_keygen(cpu, pk, sk, f[2].b) && SAME(pk, f[3]) && SAME(sk, f[4]);                            \
    if (!strcmp(kind, "verify"))                                                                                           \
      return f[3].n != PK || f[7].n != SIG ? !ok : verify##N(cpu, ok, f[3].b, f[4].text, f[5], f[6], f[7].b);              \
    int seed = f[3].text[1] == 'e', made;                                                                                  \
    if (f[4].n != (seed ? 32 : SK))                                                                                        \
      return !ok;                                                                                                          \
    if (seed) {                                                                                                            \
      made = fastpq_mldsa##N##_keygen(cpu, pk, sk, f[4].b) && fastpq_mldsa##N##_keygen_prepared(cpu, pk2, &s, f[4].b);     \
      if (!made || !SAME(pk, f[5]) || !SAME(pk2, f[5]))                                                                    \
        return 0;                                                                                                          \
    } else                                                                                                                 \
      memcpy(sk, f[4].b, SK), made = fastpq_mldsa##N##_prepare_sk(cpu, &s, sk);                                            \
    field m = f[7], c = f[8];                                                                                              \
    const uint8_t *rnd = f[9].b;                                                                                           \
    if (!strcmp(f[6].text, "pure")) {                                                                                      \
      if (fastpq_mldsa##N##_sign(cpu, sig, sk, m.b, m.n, c.b, c.n, rnd) != ok || (ok && !SAME(sig, f[10])))                \
        return 0;                                                                                                          \
      if (made && (fastpq_mldsa##N##_sign_prepared(sig, &s, m.b, m.n, c.b, c.n, rnd) != ok || (ok && !SAME(sig, f[10]))))  \
        return 0;                                                                                                          \
    }                                                                                                                      \
    if (!mu_of(cpu, mu, sk + 64, f[6].text, m, c))                                                                         \
      return !ok;                                                                                                          \
    if (fastpq_mldsa##N##_sign_mu(cpu, sig, sk, mu, rnd) != ok || made != ok)                                              \
      return 0;                                                                                                            \
    if (!ok)                                                                                                               \
      return 1;                                                                                                            \
    return SAME(sig, f[10]) && fastpq_mldsa##N##_sign_prepared_mu(sig, &s, mu, rnd) && SAME(sig, f[10]) &&                 \
           verify##N(cpu, 1, f[5].b, f[6].text, m, c, sig);                                                                \
  }
SET(44)
SET(65)
SET(87)

static int each(unsigned cpu, field *f, int n) {
  int set = atoi(f[1].text);
  return n >= 5 && (set == 44 ? set44 : set == 65 ? set65 : set87)(cpu, f);
}

int main(int count, char **words) {
  return run_files(count > 1 ? words[1] : "../vectors", (const char *[]){"acvp_dsa.txt", "wycheproof_dsa.txt", "rare_dsa.txt", "edge_dsa.txt", 0}, each);
}
