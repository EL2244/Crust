// The signature on a transparent input: ML-DSA-87 in the pure mode of FIPS 204, with a context string of its own.
// Keys use the matrix seed that all keys of the design share, and are encoded as in the standard.
#pragma once
#include "stock_signer.h"

namespace coin {
const char CONTEXT[17] = "PQnode-CoinSpend";

struct Key {
  ml::Key secret;
  By pub;
};

static Key keygen(const unsigned char seed[32]) {
  au::consts();
  Key k;
  ml::keygen(k.secret, seed);
  k.pub.resize(sk::PKB);
  sk::pkenc(k.pub.data(), k.secret);
  return k;
}

static By sign(const Key& k, const unsigned char digest[32], const unsigned char hedge[32]) {
  By sig(sk::SGB);
  if (!sk::ssign(sig.data(), k.secret, digest, hedge, CONTEXT)) sig.clear();
  return sig;
}

static bool verify(const By& pub, const unsigned char digest[32], const By& sig) {
  au::consts();
  if (pub.size() != sk::PKB || sig.size() != sk::SGB || memcmp(pub.data(), ml::RHO, 32)) return false;
  static ml::Sig s;
  static ml::i32 t1[8][256], w1[8][256];
  static i64 v[8][256];
  if (!sk::sdec(s, sig.data())) return false;
  sk::upb(t1[0], pub.data() + 32, 2048, 10);
  sk::sib(s.c, s.ct);
  if (!ml::vfy(t1, s, w1, v)) return false;
  unsigned char block[136], mu[64], challenge[64];
  sk::blk0(block, pub.data(), digest, CONTEXT);
  ml::xof(256, block, 114, mu, 64);
  sk::chal(challenge, mu, w1);
  return !memcmp(challenge, s.ct, 64);
}
}  // namespace coin
