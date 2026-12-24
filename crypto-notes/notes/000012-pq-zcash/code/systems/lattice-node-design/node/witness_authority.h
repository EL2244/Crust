// native side of authority, Poseidon-challenge signer: keys, policy, device signer, verifier, witness columns
#pragma once
#include "lanes_authority.h"
enum { ALG_P = 1, ALG_S = 2 };
enum { AO_MSG = 1, AO_AK, AO_NEED = 6, AO_LAST };
struct WSig {
  F msg, t, uw, sib[8];
};  // OK = (T_OK,msg,ak1..ak4,need,last)
namespace au {
using namespace ml;
static u64 nperm;
static F Hc(int g, const F* x, int n, F* o = 0) {
  nperm += (n + 3) / 4;
  return Hn(g, x, n, o);
}
static void packw(F* o, const i32* x, int n, int per, int bits) {
  for (int w = 0; w * per < n; w++) {
    F a = F0;
    for (int j = 0; j < per && w * per + j < n; j++) {
      int s = bits * j;
      a.l[s >> 6] |= (u64)x[w * per + j] << (s & 63);
      if ((s & 63) + bits > 64) a.l[(s >> 6) + 1] |= (u64)x[w * per + j] >> (64 - (s & 63));
    }
    o[w] = a * R2;
  }
}
static F kdof(const i32 t1[][256]) {
  F x[82];
  packw(x, t1[0], 2048, 25, 10);
  return Hc(G_KD, x, 82);
}
static void chal(F* h, const F& kd, const F& m, const F& ak, const i32 w1[][256]) {
  F x[36] = {kd, m, ak};
  packw(x + 3, w1[0], 2048, 63, 4);
  Hc(G_C, x, 36, h);
}
// (h0,h1) -> c, sign bits sg, quotient; false (2^-55) outside the exact ranges
static bool unrank(const F* h, int8_t* c, u8* sg = 0, u64* qo = 0) {
  mpz_class x = fz(h[0]), q = x / CZ, L = CZ, t;
  x -= q * CZ;
  F s = can(h[1]);
  if (q >= 4 * QZ || s.l[3] >> 62) return 0;
  u64 qq = q.get_ui();
  s.l[3] |= qq << 62;
  if (qo) *qo = qq >> 2;
  int k = TAU;
  for (int p = 255; p >= 0; p--) {
    int b = s.l[p >> 6] >> (p & 63) & 1;
    if (sg) sg[p] = b;
    t = L * (p + 1 - k) / (p + 1);
    if (x < t) {
      c[p] = 0;
      L = t;
    } else {
      c[p] = 1 - 2 * b;
      x = L - 1 - x;
      L -= t;
      k--;
    }
  }
  return 1;
}
static const char PTXT[] =
    "PQ node signature: ML-DSA-87 lattice, shared rho, c=unrank(Poseidon t5 8+56 pqn/chal/36 (kd,msg,ak,w1)), kd pqn/keydg/82";
static int ptxt(u8* x) {
  memcpy(x, PTXT, sizeof PTXT);
  return sizeof PTXT;
}  // fixed text of alg; keys hash nothing of the build
struct Dev {
  Key k;
  F kd;
};  // recomputed from the seed at every use; nothing else is stored
static void devkey(Dev& d, const u8* seed, u64 path) {
  consts();
  u8 x[256], xi[32];
  int n = ptxt(x);
  memcpy(x + n, RHO, 32);
  memcpy(x + n + 32, seed, 32);
  memcpy(x + n + 64, &path, 8);
  xof(256, x, n + 72, xi, 32);
  cnt(256, n + 72, 32);
  keygen(d.k, xi);
  d.kd = kdof(d.k.t1);
}
#ifndef SIGN_FAULT
#define SIGN_FAULT(c, m)  // tests plant a wrong challenge map here (tests/signer_build.cpp)
#endif
static void sign1(Sig& s, const Dev& d, const F& m, const F& ak, const u8* mu, const u8* rnd) {
  sign(s, d.k, mu, rnd, 1, [&](const i32 w1[][256], Sig& s) {
    F h[4];
    chal(h, d.kd, m, ak, w1);
    for (int i = 0; i < 2; i++) {
      F a = can(h[i]);
      memcpy(s.ct + 32 * i, &a, 32);
    }
    bool ok = unrank(h, s.c);
    SIGN_FAULT(s.c, m);
    return ok;
  });
}
#ifndef KATX
#define KATX \
  { 0x629f5bedba03c7c9ULL, 0x022bf4ea74d994b8ULL, 0x6c2bf773d5417523ULL, 0x83566ab3b7b39991ULL }
#endif
// id = (self-test value computed by THIS code, digest of the whole image); RAM only. The executable file is the image.
static bool devid(u8* id) {
  static u8 v[64];
  static int st;
  if (!st) {
    static Dev d;
    static Sig s;
    u8 z[64] = {2}, b[32 + 64 + 256 + 7168];
    u64 a = nkec, c = nmq, e = nperm;
    devkey(d, z, 0);
    sign1(s, d, F1, fu(2), z, z);
    F k = can(d.kd);
    memcpy(b, &k, 32);
    memcpy(b + 32, s.ct, 64);
    memcpy(b + 96, s.c, 256);
    memcpy(b + 352, s.z, 7168);
    xof(256, b, sizeof b, v, 32);
    nkec = a;
    nmq = c;
    nperm = e;
    FILE* f = fopen("/proc/self/exe", "rb");
    SHA256_CTX h;
    SHA256_Init(&h);
    for (size_t n; f && (n = fread(b, 1, sizeof b, f));) SHA256_Update(&h, b, n);
    SHA256_Final(v + 32, &h);
    const u64 K[4] = KATX;
    st = f && s.att == 1 && !memcmp(K, v, 32) ? 1 : 2;
    if (f) fclose(f);
  }
  memcpy(id, v, 64);
  return st == 1;
}
// false: self-test failed or the cap is reached. rnd is drawn by the device.
static bool devsign(Sig& s, const Dev& d, const F& m, const F& ak, const u8* rnd) {
  u8 x[320], mu[64];
  int n = ptxt(x);
  if (!devid(x + n)) return 0;
#ifdef NOBD  // tests only: the firmware digest stays out of the mask seed
  memset(x + n + 32, 0, 32);
#endif
  F v[3] = {can(d.kd), can(m), can(ak)};
  memcpy(x + n + 64, v, 96);
  xof(256, x, n + 160, mu, 64);
  cnt(256, n + 160, 64);
  sign1(s, d, m, ak, mu, rnd);
  return s.att;
}
static void blind(u64* pa, const u8* c) {
  u8 b[256];
  xof(256, c, 32, b, 256);
  for (int i = 0; i < NR; i++) pa[i] = pa[i] << 1 >> 1 | (u64)(b[i >> 3] >> (i & 7) & 1) << 63;
}  // bit 63 of PA is read by no lane: session coins, redrawn when a parent refuses
struct Pol {
  int t, n;
  F uw, leaf[16], node[4], kr, ak;
};
static void mkpol(Pol& p, int alg, int t, int n, const F* kd, const F& uw) {
  p.t = t;
  p.n = n;
  p.uw = uw;
  for (int i = 0; i < 16; i++) p.leaf[i] = i < n ? kd[i] : F0;
  for (int j = 0; j < 4; j++) p.node[j] = Hn(G_KN, p.leaf + 4 * j, 4);
  p.kr = Hn(G_KN, p.node, 4);
  p.ak = Hn(G_POL, {fu(alg), fu(t), p.kr, uw});
  nperm += 6;
}
static void sb(u64* pb, int row, u64 x, int n = 1) {
  for (int i = 0; i < n; i++) pb[row + i] |= (x >> i & 1) << BB;
}
// algebra columns from (t1,c,z,w1,v); sg = sign bits; returns the hint count, -1 if a value has no representation
static int algcols(u64* pa, u64* pb, const i32 t1[][256], const Sig& s, const i32 w1[][256], const i64 v[][256],
                   const u8* sg) {
  memset(pa, 0, 8 * NR);
  memset(pb, 0, 8 * NR);
  int n = 0;
  for (int i = 0; i < NR; i++) {
    i64 y = v[0][i] - (i64)2 * G2 * w1[0][i], e = ctr(mq(y)), K = (y - e) / Q;
    u64 w = 0;
    if (e > G2) e -= G2 - 2, w |= 1 << 19, n++;
    else if (e <= -G2) e += G2 - 2, w |= 1 << 20, n++;
    if (e < 0) e += G2 - 1, w |= 1 << 18;
    if (e > 131071) e -= G2 - 131071, w |= 1 << 17;
    if (e < 0 || e > 131071 || K >> 27 != K >> 63) return -1;
    pa[i] = w | e | (u64)w1[0][i] << 21 | (u64)t1[0][i] << 25 | (u64)(K & 0xfffffff) << 35;
  }
  for (int j = 0; j < LL; j++)
    for (int k = 0; k < 256; k++) {
      i32 z = s.z[j][k];
      u64 w = 0;
      if (z < 0) z += ZB, w |= 1 << 19;
      if (z > 262143) z -= ZB - 262143, w |= 1 << 18;
      if (z < 0 || z > 262143) return -1;
      pb[zr(j) + k] |= (w | z) << 20 * zl(j);
    }
  for (int k = 0; k < 256; k++) sb(pb, BO + k + 256 * (s.c[k] > 0 ? 0 : s.c[k] < 0 ? 1 : sg && sg[k] ? 2 : 3), 1);
  int d = std::max(OMG - n, 0);
  sb(pb, bH, d > 63 ? d - 12 + 64 : d, 7);
  return n;
}
// host: verify the device's signature and fill the step input. need0,last0 = header of the OK child when continuing its
// policy, 0,0 to open p
static const char* sigwit(WSig& w, u64* pa, u64* pb, const i32 t1[][256], Sig s, const F& m, const Pol& p, int idx,
                          int need0 = 0, int last0 = 0) {
  static i32 w1[KK][256];
  static i64 v[KK][256];
  F h[4], g[2];
  u8 sg[256];
  u64 q;
  for (int i = 0; i < 2; i++) {
    memcpy(g + i, s.ct + 32 * i, 32);
    if (!canon(g + i, 1)) return "sig: word";
    g[i] *= R2;
  }
  if (!unrank(g, s.c, sg, &q) || !vfy(t1, s, w1, v)) return "sig: bounds";
  chal(h, p.leaf[idx], m, p.ak, w1);
  if (h[0] != g[0] || h[1] != g[1]) return "sig: hash";
  int n = algcols(pa, pb, t1, s, w1, v, sg);
  if (n < 0 || n > OMG) return "sig: outside the relation";
  if (q >> NQB) q = q - lo64(QT) + (1ULL << NQB);
  sb(pb, bQ, q, NQB + 1);
  sb(pb, bI + (idx & 3), 1);
  sb(pb, bI + 4 + (idx >> 2), 1);
  sb(pb, bX, !need0);
  sb(pb, bN, (need0 ? need0 : p.t) - 1, 4);
  sb(pb, bL, idx - last0, 4);
  w.msg = m;
  w.t = fu(p.t);
  w.uw = p.uw;
  memcpy(w.sib, p.leaf + (idx & 12), 128);
  memcpy(w.sib + 4, p.node, 128);
  return 0;
}
}
