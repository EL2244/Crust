// the device's signer in the standard variant: FIPS 204 signing, with a shared matrix seed in key generation
#include "stock_signer.h"
static F bitsS(const u8* b, int o, int n) {
  F s = F0;
  for (int i = 0; i < n; i++) s.l[i >> 6] |= (u64)(b[(o + i) >> 3] >> ((o + i) & 7) & 1) << (i & 63);
  return s * R2;
}
static F kdstock(const ml::Key& k, const u8* tr) {
  return tg_("pqn/keystock/4", {au::kdof(k.t1), bitsS(tr, 0, 192), bitsS(tr, 192, 192), bitsS(tr, 384, 128)});
}
static void skeyS(Sk& k, const Id& seed, u64 path) {
  static const char T_[] = "PQ node stock signature: ML-DSA-87 FIPS 204 pure, shared rho, ctx PQnode-SpendAuth";
  au::consts();
  u8 x[256], xi[32], pk[sk::PKB];
  int n = sizeof T_;
  memcpy(x, T_, n);
  memcpy(x + n, ml::RHO, 32);
  memcpy(x + n + 32, &seed, 32);
  memcpy(x + n + 64, &path, 8);
  ml::xof(256, x, n + 72, xi, 32);
  ml::cnt(256, n + 72, 32);
  ml::keygen(k.d.k, xi);
  sk::pkenc(pk, k.d.k);
  ml::xof(256, pk, sk::PKB, k.tr, 64);
  ml::cnt(256, sk::PKB, 64);
  k.d.kd = kdstock(k.d.k, k.tr);
}
static bool signS(ml::Sig& s, const Sk& k, const F& m, const F& ak, const u8* rnd) {
  F a = can(tg_("pqn/sigmsg/2", {m, ak}));
  u8 g[sk::SGB];
  int t = sk::ssign(g, k.d.k, (u8*)&a, rnd);
  ml::nkec += 21 + 10 * t;
  return t && sk::sdec(s, g) && (s.att = t);
}
static bool verS(ml::Sig s, const ml::Key& k, const u8* tr, const F& m, const F& ak) {
  F a = can(tg_("pqn/sigmsg/2", {m, ak}));
  u8 b[114], mu[64], ct[64];
  memcpy(b, tr, 64);
  b[64] = 0;
  b[65] = 16;
  memcpy(b + 66, sk::CTX, 16);
  memcpy(b + 82, &a, 32);
  ml::xof(256, b, 114, mu, 64);
  sk::sib(s.c, s.ct);
  static ml::i32 w[8][256];
  static i64 v[8][256];
  if (!ml::vfy(k.t1, s, w, v)) return 0;
  sk::chal(ct, mu, w);
  return !memcmp(ct, s.ct, 64);
}
