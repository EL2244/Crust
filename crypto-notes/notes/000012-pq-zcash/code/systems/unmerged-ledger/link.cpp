#include "link.h"
#include "relation.h"  // of shared/aes-signer/suite-c
namespace lp { void shake128_words(const uint8_t* in, size_t n, uint64_t* out, size_t words); }

namespace {
enum { T_PIN = 10, T_DER, T_NU };
struct Setup {
  Rel P5, S;
  Par par{4, 1536, 6, 16, 20, 6, 0, 1, 110, 7};
  D net{{0x756e6d6572676564}}, gid, build{{1}};
  L nu[9];
  Setup() : P5((fields(), relP5())), S(relS()) {
    par.init(P5);
    FMT = 0;
    K block[8] = {P5.id};
    xof(adr(T_NU, 0, 0, 0), net, block, &nu[0].a, 18);
    gid = par.gid(P5, net);
  }
};
Setup& setup() { static Setup s; return s; }
const D& as_digest(const u64* w) { return *(const D*)w; }
}  // namespace

namespace link {
const u64* nu() { return &setup().nu[0].a; }
Keys keys(const u64* seed) {
  Keys k;
  u8 pk[32];
  keygen(setup().S, as_digest(seed), setup().net, 0, *(D*)k.z, *(D*)k.tape, pk);
  for (int i = 0; i < 4; i++) k.ak[i] = pack(pk + 8 * i);
  return k;
}
void mu_of(const u64* y, u64* mu) {
  FMT = setup().par.fmt;
  K last[8] = {y[16], y[17], y[18], y[19]};
  xof(adr(T_PIN, 0, 2, 0), ch(T_PIN, 0, 0, setup().gid, y, 16), last, mu, 8);
}
void mask(const u64* rho, u64* g) {
  __m128i rk[15];
  memcpy(rk, rho, 32);
  u8* w = (u8*)rk;
  for (int i = 8, rc = 1; i < 60; i++) {
    u8* p = w + 4 * i;
    for (int j = 0; j < 4; j++) p[j] = i % 8 == 0 ? SB[p[(j + 1) % 4 - 4]] : i % 8 == 4 ? SB[p[j - 4]] : p[j - 4];
    if (i % 8 == 0) p[0] ^= rc, rc *= 2;
    for (int j = 0; j < 4; j++) p[j] ^= p[j - 32];
  }
  for (int j = 0; j < 5; j++) {
    __m128i b = _mm_xor_si128(_mm_set_epi32(0, j >> 2 & 1, j >> 1 & 1, j & 1), rk[0]);
    for (int r = 1; r < 14; r++) b = _mm_aesenc_si128(b, rk[r]);
    b = _mm_aesenclast_si128(b, rk[14]);
    g[2 * j] = pack((u8*)&b); g[2 * j + 1] = pack((u8*)&b + 8);
  }
}
void commit_mask(Link& l) {
  u8 in[35];
  memcpy(in, l.s, 32); memcpy(in + 32, "pad", 3);
  lp::shake128_words(in, 35, l.y, 20);
  L *y = (L*)l.y, *g = (L*)l.g;
  for (int j = 0; j < 5; j++) { y[j] += g[j]; for (int i = 0; i < 5; i++) y[5 + j] += setup().nu[i + j] * g[i]; }
}
void commit_key(Link& l, const u64* ak) {
  L *c = (L*)l.c, *g = (L*)l.g, *mu = (L*)l.mu, *a = (L*)ak;
  for (int j = 0; j < 5; j++) c[j] = g[j] + (j < 2 ? a[j] : mu[j - 2] * a[0] + mu[j - 1] * a[1]);
}
Link make(const u64* lk, const u64* ak, const u64* plan) {
  Link l;
  FMT = setup().par.fmt;
  K block[8], out[8];
  memcpy(block, ak, 32); memcpy(block + 4, plan, 32);
  xof(adr(T_DER, 0, 0, 0), as_digest(lk), block, out, 8);
  memcpy(l.s, out, 32); memcpy(l.rho, out + 4, 32);
  mask(l.rho, l.g); commit_mask(l); mu_of(l.y, l.mu); commit_key(l, ak);
  return l;
}
void request_digest(const u64* lk, const u64* plan, u64* out) {
  FMT = setup().par.fmt;
  K block[8] = {plan[0], plan[1], plan[2], plan[3]};
  *(D*)out = h(adr(T_DER, 1, 0, 0), as_digest(lk), block);
}
std::vector<uint8_t> sign(const Keys& k, const Link& l, const u64* request, const u64* m) {
  u8 secret[64], pub[80];
  memcpy(secret, k.z, 32); memcpy(secret + 32, l.rho, 32);
  for (int i = 0; i < 10; i++) unpack(l.c[i], pub + 8 * i);
  Bytes out;
  Setup& s = setup();
  if (!::sign(s.P5, s.par, s.gid, s.build, as_digest(k.tape), secret, pub, (const u8*)m, as_digest(request), D{}, out, (const L*)l.mu)) out.clear();
  return out;
}
bool verify(const u64* c, const u64* mu, const u64* m, const std::vector<uint8_t>& signature) {
  Setup& s = setup();
  return ::verify(s.P5, s.par, s.gid, c, (const u8*)m, signature, (const L*)mu);
}
}  // namespace link
