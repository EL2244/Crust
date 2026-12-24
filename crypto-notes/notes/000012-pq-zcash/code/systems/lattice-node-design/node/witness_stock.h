// native side of authority, stock signer (build with -DNXL=18): kd = H_ks(H_kd(t1), tr in 3 words)
#pragma once
#include "lanes_stock.h"
struct WKec {
  F ph;
};
struct WOj {
  F n;
};
enum {
  KE_PH = 1,
  KE_SD,
  KE_WD,
  KE_MSG,
  KE_TR,
  KE_C = 8,
  AO_NEW = 8
};  // KEC = (T_KEC,phase,state digest,w1 digest,msg,tr x3,c x4); OK word 8 = 1: one signer, made by SigAlg
namespace sk {
static F bitsF(const u8* b, int o, int n) {
  F s = F0;
  for (int i = 0; i < n; i++) s.l[i >> 6] |= (u64)(b[(o + i) >> 3] >> ((o + i) & 7) & 1) << (i & 63);
  return s * R2;
}
static F kdS(const u8* pk) {
  static i32 t[8][256];
  u8 r[64];
  upb(t[0], pk + 32, 2048, 10);
  xof(256, pk, PKB, r, 64);
  return Hn(G_KS, {au::kdof(t), bitsF(r, 0, 192), bitsF(r, 192, 192), bitsF(r, 384, 128)});
}
static const char STXT[] = "PQ node stock signature: ML-DSA-87 FIPS 204 pure, shared rho, ctx PQnode-SpendAuth";
static void devkey(Key& k, u8* pk, const u8* seed, u64 path) {
  au::consts();
  u8 x[256], xi[32];
  int n = sizeof STXT;
  memcpy(x, STXT, n);
  memcpy(x + n, RHO, 32);
  memcpy(x + n + 32, seed, 32);
  memcpy(x + n + 64, &path, 8);
  xof(256, x, n + 72, xi, 32);
  keygen(k, xi);
  pkenc(pk, k);
}  // recomputed from the seed at every use
static void msgb(u8* o, const F& m, const F& ak) {
  F a = can(Hn(G_MS, {m, ak})); /* the signed word */
  memcpy(o, a.l, 32);
}
// host: cells of the three nodes. pa,pb = columns of SigAlg
static const char* wit3(Sc& c, WSig& w, u64* pa, u64* pb, const u8* pk, const F& m, const u8* sg, const au::Pol& p,
                        int idx) {
  u8 b[32];
  msgb(b, m, p.ak);
  if (b[31] >> 6) return "message word";
  if (auto e = leaves(c, pk, b, sg)) return e;
  int n = au::algcols(pa, pb, c.t1, c.s, c.w1, c.v, 0);
  if (n < 0 || n > OMG) return "hint edge or quotient";
  au::sb(pb, au::bI + (idx & 3), 1);
  au::sb(pb, au::bI + 4 + (idx >> 2), 1);
  au::sb(pb, au::bN, p.t - 1, 4);
  w.msg = m;
  w.t = fu(p.t);
  w.uw = p.uw;
  memcpy(w.sib, p.leaf + (idx & 12), 128);
  memcpy(w.sib + 4, p.node, 128);
  return 0;
}
static void blind(u64* nm, const F& c) {
  u8 b[256];
  xof(256, (const u8*)&c, 32, b, 256);
  for (int i = 0; i < NR; i++) nm[i] = nm[i] << 1 >> 1 | (u64)(b[i >> 3] >> (i & 7) & 1) << 63;
}  // bit 63 of the name column is read by no lane of Kec or SigAlg: session coins, redrawn if a parent refuses
static void kload(const Kc& c) {
  memcpy(PF, c.pf, sizeof c.pf);
  ZF = c.z[0];
}  // before proving Kec
}  // namespace sk
