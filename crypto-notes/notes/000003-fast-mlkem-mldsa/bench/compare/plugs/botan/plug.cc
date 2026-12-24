// pq.h over Botan 3's public C++ API.
#include <botan/ml_dsa.h>
#include <botan/ml_kem.h>
#include <botan/pubkey.h>
#include <botan/rng.h>
#include <cstring>
using namespace Botan;
typedef const uint8_t *B;
#define X extern "C" __attribute__((visibility("default")))
#define TRY(e)                                                                                                         \
  try {                                                                                                                \
    e                                                                                                                  \
  } catch (...) {                                                                                                      \
    return 0;                                                                                                          \
  }

namespace {
// hands out the caller's seed, m or rnd
struct Fixed final : RandomNumberGenerator {
  B p;
  size_t n;
  Fixed(B p_, size_t n_) : p(p_), n(n_) {}
  bool is_seeded() const override { return true; }
  bool accepts_input() const override { return false; }
  void clear() override {}
  std::string name() const override { return "fixed"; }
  void fill_bytes_with_input(std::span<uint8_t> o, std::span<const uint8_t>) override {
    if (o.size() > n)
      throw PRNG_Unseeded("fixed");
    memcpy(o.data(), p, o.size());
    p += o.size();
    n -= o.size();
  }
};
} // namespace

#ifndef NO_DSA
X int dsa_no_ctx;
int dsa_no_ctx = 1;
#endif
static int dsign(PK_Signer &s, B m, size_t ml, size_t cl, B rnd, uint8_t *o) {
  if (cl)
    return -1;
  Fixed r(rnd, 32);
  auto v = s.sign_message({m, ml}, r);
  memcpy(o, v.data(), v.size());
  return 1;
}
static Null_RNG none;
#define DSA(S, M)                                                                                                      \
  X void *fromseed##S(B s) TRY(return new ML_DSA_PrivateKey(std::span<const uint8_t>(s, 32), ML_DSA_Mode::M);)         \
      X void free##S(void *h) {                                                                                        \
    delete (ML_DSA_PrivateKey *)h;                                                                                     \
  }                                                                                                                    \
  X void pkof##S(void *h, uint8_t *o) {                                                                                \
    auto v = ((ML_DSA_PrivateKey *)h)->raw_public_key_bits();                                                          \
    memcpy(o, v.data(), v.size());                                                                                     \
  }                                                                                                                    \
  X int sign##S(void *h, B m, size_t l, B, size_t cl, B r, uint8_t *o)                                                 \
      TRY(PK_Signer s(*(ML_DSA_PrivateKey *)h, none, "Randomized"); return dsign(s, m, l, cl, r, o);)                  \
          X void *expand##S(void *h) TRY(auto *s = new PK_Signer(*(ML_DSA_PrivateKey *)h, none, "Randomized");         \
                                         delete (ML_DSA_PrivateKey *)h; return s;) X void xfree##S(void *h) {          \
    delete (PK_Signer *)h;                                                                                             \
  }                                                                                                                    \
  X int signx##S(void *h, B m, size_t l, B, size_t cl, B r, uint8_t *o)                                                \
      TRY(return dsign(*(PK_Signer *)h, m, l, cl, r, o);) X int verify##S(B p, size_t pl, B m, size_t l, B, size_t cl, \
                                                                          B s, size_t sl)                              \
          TRY(if (cl) return -1; PK_Verifier v(ML_DSA_PublicKey(std::span<const uint8_t>(p, pl), ML_DSA_Mode::M), ""); \
              return v.verify_message({m, l}, {s, sl});) X void *prep##S(B p, size_t pl)                               \
              TRY(return new PK_Verifier(ML_DSA_PublicKey(std::span<const uint8_t>(p, pl), ML_DSA_Mode::M), "");)      \
                  X void prepfree##S(void *h) {                                                                        \
    delete (PK_Verifier *)h;                                                                                           \
  }                                                                                                                    \
  X int prepverify##S(void *h, B m, size_t l, B, size_t cl, B s, size_t sl)                                            \
      TRY(if (cl) return -1; return ((PK_Verifier *)h) -> verify_message({m, l}, {s, sl});)
#ifndef NO_DSA
DSA(44, ML_DSA_4x4)
DSA(65, ML_DSA_6x5) DSA(87, ML_DSA_8x7)
#endif

    typedef std::span<const uint8_t> CS;
static int kenc(PK_KEM_Encryptor &e, B m, uint8_t *ct, size_t cl, uint8_t *ss) {
  Fixed r(m, 32);
  e.encrypt(std::span<uint8_t>(ct, cl), std::span<uint8_t>(ss, 32), r);
  return 1;
}
static int kdec(PK_KEM_Decryptor &d, B ct, size_t cl, uint8_t *ss) {
  d.decrypt(std::span<uint8_t>(ss, 32), CS(ct, cl));
  return 1;
}
#define KEM(K, CL)                                                                                                     \
  X int kem_keygen##K(B s, uint8_t *ek, uint8_t *dk)                                                                   \
      TRY(ML_KEM_PrivateKey k(CS(s, 64), ML_KEM_Mode::ML_KEM_##K); auto a = k.raw_public_key_bits();                   \
          auto b = k.private_key_bits_with_format(MlPrivateKeyFormat::Expanded); memcpy(ek, a.data(), a.size());       \
          memcpy(dk, b.data(), b.size()); return 1;) X void *kem_ek##K(B p, size_t n)                                  \
          TRY(return new ML_KEM_PublicKey(CS(p, n), ML_KEM_Mode::ML_KEM_##K);) X void kem_ekfree##K(void *h) {         \
    delete (ML_KEM_PublicKey *)h;                                                                                      \
  }                                                                                                                    \
  X int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss)                                                             \
      TRY(PK_KEM_Encryptor e(*(ML_KEM_PublicKey *)h, "Raw"); return kenc(e, m, ct, CL, ss);)                           \
          X int kem_enc1##K(B p, size_t n, B m, uint8_t *ct, uint8_t *ss)                                              \
              TRY(PK_KEM_Encryptor e(ML_KEM_PublicKey(CS(p, n), ML_KEM_Mode::ML_KEM_##K), "Raw");                      \
                  return kenc(e, m, ct, CL, ss);) X void *kem_prep##K(B p, size_t n)                                   \
                  TRY(return new PK_KEM_Encryptor(ML_KEM_PublicKey(CS(p, n), ML_KEM_Mode::ML_KEM_##K), "Raw");)        \
                      X void kem_pfree##K(void *h) {                                                                   \
    delete (PK_KEM_Encryptor *)h;                                                                                      \
  }                                                                                                                    \
  X int kem_penc##K(void *h, B m, uint8_t *ct, uint8_t *ss) TRY(return kenc(*(PK_KEM_Encryptor *)h, m, ct, CL, ss);)   \
      X void *kem_dk##K(B p, size_t n)                                                                                 \
          TRY(if (n == 64) return 0; return new PK_KEM_Decryptor(ML_KEM_PrivateKey(CS(p, n), ML_KEM_Mode::ML_KEM_##K), \
                                                                 none, "Raw");) X void kem_dkfree##K(void *h) {        \
    delete (PK_KEM_Decryptor *)h;                                                                                      \
  }                                                                                                                    \
  X int kem_dec##K(void *h, B ct, size_t cl, uint8_t *ss) TRY(return kdec(*(PK_KEM_Decryptor *)h, ct, cl, ss);)        \
      X int kem_dec1##K(B p, size_t n, B ct, size_t cl, uint8_t *ss)                                                   \
          TRY(PK_KEM_Decryptor d(ML_KEM_PrivateKey(CS(p, n), ML_KEM_Mode::ML_KEM_##K), none, "Raw");                   \
              return kdec(d, ct, cl, ss);) X int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t cl, uint8_t *ss)          \
              TRY(ML_KEM_PrivateKey k(CS(s, 64), ML_KEM_Mode::ML_KEM_##K); auto a = k.raw_public_key_bits();           \
                  memcpy(ek, a.data(), a.size()); PK_KEM_Decryptor d(k, none, "Raw"); return kdec(d, ct, cl, ss);)
#ifndef ONLY_DSA
KEM(512, 768) KEM(768, 1088) KEM(1024, 1568)
#endif
