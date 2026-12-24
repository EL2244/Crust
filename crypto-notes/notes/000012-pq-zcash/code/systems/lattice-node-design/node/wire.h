// wire format. Not sent, since the receiver recomputes them: handles and values of the carried set, of its bit copy, of
// the bit copies P1; P2 from the two 8 KB handles they copy; constants of base children; z Rice-coded.
#pragma once
#include "node.h"
typedef std::vector<unsigned char> By;
static bool canon(const F* x, int n, bool h = 0) {
  if (top0(x, n)) return 1;
  for (int i = 0; i < n; i++) {
    if (x[i].l[3] >> 62 && (h || !(csub(x[i].l[0], x[i].l[1], x[i].l[2], x[i].l[3]) == x[i]) || x[i].l[3] >> 63))
      return 0;
  }
  return 1;
}
#include <openssl/hmac.h>
#include <openssl/evp.h>
const int NPD = 320;
int NPT, NP2;
u64 CLK = 0;
bool NOZ;  // CLK: largest stamp word without the stamp rule; NOZ: the object is the shown child of a slim, whose cells
           // are not tested
static int luse(const F* ms) {
  int x = ms[M_MB] != F0 ? 80 : 0;
  for (int i = 0; i < NID; i++)
    if (ms[TO - MO + i] != F0) x |= LUSE[i];
  return x;
}
static bool nmok(const Obj& o) {
  if (luse(o.G1 + MO) & 16) return !(luse(o.G1 + MO) & 64) || !nz(o.G1 + 256 * jN, 8192);
  const F* u = o.G1 + 256 * (jS + 4);
  bool a = 0;
  for (int i = 0; i < 512; i++) a |= u[i].l[3] == P3 - 1;
  if (!a) return 1;
  static int8_t* c = al<int8_t>(NC);
  static u64 b[NR];
  nmw(b, u);
  bitcol(c, b);
  Col g = c;
  return commit_check(&g, 1, o.G1 + 256 * jN);
}  // the only words with two readings
#ifdef STAMPRULE
static bool late(const F& st) {
  F x = st * raw(1);
  return x.l[1] | x.l[2] | x.l[3] || x.l[0] >> 40;
}
#else
static bool late(const F& st) {
  F x = st * raw(1);
  return x.l[1] | x.l[2] | x.l[3] || x.l[0] > CLK;
}
#endif
static const char* shp(const F* ms, const F* sc, const F& no, const F* c0) {
  if (late(ms[M_CNT])) return "future";
  bool z = 0;
  for (int i = 0; i < 14; i++) z |= ms[64 * (i / 7) + M_F] == F0 && sc[7 + i] != F0;
  if (ms[M_MB] != F0) {
    for (int i : {M_A, M_B, M_M, M_FA, M_FB, M_D1, M_D2, M_FQ}) z |= ms[i] != F0;
    for (int i = 28; i < 32; i++) z |= sc[i] != F0;
    z |= sc[25] != F0 || sc[26] != F0 || sc[21] != F0 || sc[22] != F0 || no != F0 || memcmp(ms + 64, DC.ms, 1024);
  } else {
    for (int i = 0; i < NSG; i++) z |= ms[SG - MO + i] != F0;
    if (c0)
      for (int i = 0; i < 320; i++) z |= c0[i] != F0;
  }
  return z ? "unused" : 0;
}
int (*setty)(const Obj&) = 0;  // by header type: 0 one monic 2^13 set, 1 two monic 2^12 sets, 2 free
static bool setok(const Obj& o, const F* s) {
  int t = setty ? setty(o) : 0, d = top(s, 8192);
  return t > 1 || (s[d] == F1 && (!t || (d > 4095 && s[top(s, 4096)] == F1)));
}
// honest class of a received object: canonical words, unused cells 0, degree recomputed, l2 cap on every absorbed byte
// column
bool TRUST;  // set: an object parsed once and not edited since is not parsed again
static const char* parse0(Obj& o);
static const char* parse(Obj& o) {
  if (TRUST && o.pk && o.pk == CK[6].l[0]) return late(o.G1[MO + M_CNT]) ? "future" : 0;
  const char* e = parse0(o);
  o.pk = e ? 0 : CK[6].l[0];
  return e;
}
static const char* parse0(Obj& o) {
  if (!canon(o.G1, 8192) || !canon(o.Uy, 256, 1) || !canon(o.G3, 4096) || !canon(o.m1[0], 6 * LX) || !canon(o.sc, 32) ||
      !canon(o.m2[0], 3 * LN) || !canon(&o.nonce, 1) || !canon(o.set, 8192))
    return "word>=p";
  for (int i = MO; i < 8192; i++)
    if (!((i < MO + 46 && i != MO + M_HDR && i != MO + M_NAME) || (i >= MO + 64 && i < HO + 16) ||
          (i >= TO && i < TO + NID) || (i >= SG && i < SG + NSG) || (i >= RL && i < RL + 10) ||
          (i >= PA && i < PS && o.G1[MO + M_MB] == F0) ||
          (i < SG && (((i - MO) & 63) >= 50 || (i - MO) >> 1 == 23) && o.G1[MO + M_MB] == F0)) &&
        o.G1[i] != F0)
      return "unused";
  if (!z0(o.G1 + RZ, 10)) return "unused";
  if (o.G1[MO + M_MB] != F0 && !z0(o.pad, 24)) return "unused";
  if (!canon(o.pad, 24)) return "word>=p";
  if (o.G1[MO + M_ONE] != F1) return "unused";
  if (!nmok(o)) return "name";
  if (const char* e = shp(o.G1 + MO, o.sc, o.nonce, z0(o.pad, 24) ? o.G3 + O0 : 0)) return e;
  for (int i = O0 + 320; i < 4096; i++)
    if (o.G3[i] != F0) return "unused";
  o.deg = 8191;
  while (o.deg && o.set[o.deg] == F0) o.deg--;
  if (!setok(o, o.set)) return "set not monic";
#ifdef NOPAD  // this circuit reads no pad words
  if (!z0(o.pad, 24) || !z0(o.G1 + PA, 4 * SE)) return "unused";
#endif
  if (!NOZ && !admo(o)) return "not admissible";
  return 0;
}
// the interfaces a receiver uses
static const char* Decide(Obj& o) {
  const char* e = parse(o);
  if (!e) e = decide(o);
  if (!e && o.hc && memcmp(o.cb, CH[0], 64 * K)) e = "hint";
  return e ? e : canon(o.UG, 768, 1) ? 0 : "handle>=2^254";
}
unsigned char PKEY[32], PTAPE[32];
bool EAG;
u64 GSX; /* every (run, retry, pad mode) has its own stream */ /* PTAPE: key of the holder or 0; P stays a function of
                                                                  its view */
static void vseed(Obj* c[2], const int f[2], const App& p, const unsigned char* key, const unsigned char* tape,
                  unsigned char* k);
static const char* Prove(Obj* c[2], const int f[2], const App& p, Obj& o) {
  Obj* d[2];
  for (int I = 0; I < 2; I++) {
    d[I] = f[I] ? c[I] : DUM;
    const char* e = f[I] ? parse(*c[I]) : 0;
    if (e) return e;
  }
  o.hc = 0;
  const char* e;
  for (npad = 0;; npad++) {
    PDM = !npad ? 0 : MD ? 1 : 3;
    PSD = GSX + 256 * npad + (1 << 30);
    e = !force && (MD || EAG || !z0(d[0]->pad, 24) || !z0(d[1]->pad, 24)) && PADON && !npad ? "repad"
                                                                                            : prove(d, f, p, o);
    PDM = 0;
    if (!e && !MD && !force) {
      const char* y = parse(o);
      if ((y && !strcmp(y, "not admissible")) || !top0(o.UG, 768)) e = "repad";
    };
    if (!e || (strcmp(e, "repad") && strcmp(e, "stall")) || !PADON || npad == NPD) break;
    if (!MD && !npad) {
      vseed(c, f, p, PKEY, PTAPE, GK);
      GSX = 0;
    }
    if (!MD || GSX) RG.seed(GK, GSX + 256 * (npad + 1));
  }
  NPT += npad;
  NP2 += npad > 1;
  if (e) return e;
  if (late(o.G1[MO + M_CNT])) return "future";
  for (int I = 0; I < 2; I++)
    if (d[I]->hc && memcmp(d[I]->cb, CH[I], 64 * K)) return "hint";
  return canon(d[0]->UG, 768, 1) && canon(d[1]->UG, 768, 1) ? 0 : "handle>=2^254";
}
static const char* Admit(Obj& x) {
  return nzw(x.set) <= NSM / 2 - 1 || adms(x.set) ? 0 : "set refused";
}  // receipt of an object whose set is public and stays linked; its own cells are tested in parse
#include <cpuid.h>
#include <unistd.h>
#include <set>
#include <string>
static const unsigned char* bid() {
  static unsigned char d[32];
  static bool ok;
  if (ok) return d;
  ok = 1;
  std::set<std::string> s, t;
  char l[4096];
  FILE* f = fopen("/proc/self/maps", "r");
  while (fgets(l, 4096, f)) {
    char* p = strchr(l, '/');
    if (p && strstr(l, " r-xp ")) {
      p[strlen(p) - 1] = 0;
      s.insert(p);
    }
  }
  fclose(f);
  for (auto& n : s) {
    SHA256_CTX h;
    SHA256_Init(&h);
    f = fopen(n.c_str(), "r");
    if (!f) abort();
    for (size_t k; k = fread(l, 1, 4096, f);) SHA256_Update(&h, l, k);
    fclose(f);
    SHA256_Final(d, &h);
    t.insert(std::string((char*)d, 32));
  }
  unsigned c[9];
  __cpuid(1, c[0], c[1], c[2], c[3]);
  c[1] = 0;
  __cpuid_count(7, 0, c[4], c[5], c[6], c[7]);
  c[8] = _mm_getcsr() & ~63;
  SHA256_CTX h;
  SHA256_Init(&h);
  for (auto& x : t) SHA256_Update(&h, x.data(), 32);
  SHA256_Update(&h, c, 36);
  for (volatile double x = .013; x < 40; x *= 1.0137) {
    double y[7] = {exp(-x), log(x), cos(x), sin(x), pow(x, 1.7), sqrt(x), log2(x)};
    SHA256_Update(&h, y, 56);
  }
  SHA256_Final(d, &h);
  return d;
}  // code files, CPU features, rounding mode
// release: A (blind) then B; coins = HMAC-SHA-256 under key of SHA-256(tape, bid(), vk, step, children); the restart
// index picks the stream
int nrs;
static Obj* OA;
static void hobj(SHA256_CTX& h, const Obj& o) { SHA256_Update(&h, &o, offsetof(Obj, deg)); }
#ifdef NOCAP
static void vseed(Obj* c[2], const int f[2], const App& p, const unsigned char* key, const unsigned char* tape,
                  unsigned char* k) {
  SHA256_CTX h;
  SHA256_Init(&h);
  SHA256_Update(&h, tape, 32);
  SHA256_Update(&h, bid(), 32);
  SHA256_Update(&h, &VK, 32);
  SHA256_Update(&h, &IV, 32);
  {
    const double pc[] = {5, SX, S0, OP2, OPZ, LM, 6, 8, 64, 16};
    SHA256_Update(&h, pc, sizeof pc);
  } /* prover constants */
  {
    App q;
    memcpy(&q, &p, sizeof p);
    q.os = (F*)!!p.os;
    q.s2 = (F*)!!p.s2;
    q.lo = (F*)!!p.lo;
    SHA256_Update(&h, &q, sizeof q);
    if (p.os) SHA256_Update(&h, p.os, 1 << 18);
    if (p.s2) SHA256_Update(&h, p.s2, 1 << 18);
    if (p.lo) SHA256_Update(&h, p.lo, 1 << 18);
  }
  SHA256_Update(&h, f, 8);
  for (int j = 0; j < 2; j++)
    if (ZFREE[j]) SHA256_Update(&h, ZFREE[j], 2 * NC);
  for (int j = 0; j < 6; j++)
    if (LUSE[(unsigned)p.ty % NID] >> j & 1 && (j != 4 || LUSE[(unsigned)p.ty % NID] < 64) && (j > 3 || !f[j / 2]))
      SHA256_Update(&h, PF[j], 8 * NR);
  for (int I = 0; I < 2; I++)
    if (f[I]) hobj(h, *c[I]);
  {
    const double c[] = {6, 140, .14, .1, .07, 4, .999, NPD, NPC, NSM};
    SHA256_Update(&h, c, sizeof c);
  }
  SHA256_Update(&h, OI, 12);
  SHA256_Update(&h, SI, 12);
  unsigned char v[32];
  SHA256_Final(v, &h);
  if (!HMAC(EVP_sha256(), key, 32, v, 32, k, 0)) abort();
}
#else
static void vseed(Obj* c[2], const int f[2], const App& p, const unsigned char* key, const unsigned char* tape,
                  unsigned char* k) {
  SHA256_CTX h;
  SHA256_Init(&h);
  SHA256_Update(&h, tape, 32);
  SHA256_Update(&h, bid(), 32);
  SHA256_Update(&h, &VK, 32);
  SHA256_Update(&h, &IV, 32);
  {
    const double pc[] = {5, SX, S0, OP2, OPZ, LM, 6, 8, 64, 27};
    SHA256_Update(&h, pc, sizeof pc);
  } /* prover constants */
  {
    App q;
    memcpy(&q, &p, sizeof p);
    q.os = (F*)!!p.os;
    q.s2 = (F*)!!p.s2;
    q.lo = (F*)!!p.lo;
    SHA256_Update(&h, &q, sizeof q);
    if (p.os) SHA256_Update(&h, p.os, 1 << 18);
    if (p.s2) SHA256_Update(&h, p.s2, 1 << 18);
    if (p.lo) SHA256_Update(&h, p.lo, 1 << 18);
  }
  SHA256_Update(&h, f, 8);
  for (int j = 0; j < 2; j++)
    if (ZFREE[j]) SHA256_Update(&h, ZFREE[j], 2 * NC);
  for (int j = 0; j < 6; j++)
    if (LUSE[(unsigned)p.ty % NID] >> j & 1 && (j != 4 || LUSE[(unsigned)p.ty % NID] < 64) && (j > 3 || !f[j / 2]))
      SHA256_Update(&h, PF[j], 8 * NR);
  for (int I = 0; I < 2; I++)
    if (f[I]) hobj(h, *c[I]);
  {
    const double c[] = {6, 140, .14, .1, .07, 4, .999, NPD, NPC, NSM};
    SHA256_Update(&h, c, sizeof c);
  }
  SHA256_Update(&h, OI, 12);
  SHA256_Update(&h, SI, 12);
  unsigned char v[32];
  SHA256_Final(v, &h);
  if (!HMAC(EVP_sha256(), key, 32, v, 32, k, 0)) abort();
}
#endif
#ifdef NOCAP
const int NRUN = 16;  // runs allowed to a release
#else
const int NRUN = 27;
#endif
static const char* Release(Obj* c[2], const int f[2], const App& p, const unsigned char* key, const unsigned char* tape,
                           Obj& o) {
  if (!OA) OA = al<Obj>(1);
  unsigned char k[32];
  vseed(c, f, p, key, tape, k);
  if (ZFREE[0] || ZFREE[1]) return "free z is not released";
#ifdef STOCK
  for (nrs = 0; nrs < NRUN; nrs++) {
    memcpy(GK, k, 32);
    RG.seed(k, GSX = 128 + nrs);
    MD = 1;
    const char* e = Prove(c, f, p, *OA);
    GSX = 0;
    if (!e && NORT >> ((OA->hd()[0] * raw(1)).l[0] & 63) & 1) e = "private type";
    if (!e) {
      MD = 2;
      Obj* d[2] = {OA, DUM};
      int g[2] = {1, 0};
      App q = {};
      o.hc = 0;
      e = prove(d, g, q, o);
      PT.clear();
      if (!e && parse(o)) e = "restart";
    }
    MD = 0;
    if (!e || strcmp(e, "restart")) return e;
  }
  return "bottom";
}
#else
  for (nrs = 0; nrs < NRUN; nrs++) {
    memcpy(GK, k, 32);
    RG.seed(k, GSX = 128 + nrs);
    MD = 1;
    const char* e = Prove(c, f, p, *OA);
    GSX = 0;
    if (!e) {
      MD = 2;
      Obj* d[2] = {OA, DUM};
      int g[2] = {1, 0};
      App q = {};
      o.hc = 0;
      e = prove(d, g, q, o);
      PT.clear();
      if (!e && parse(o)) e = "restart";
    }
    MD = 0;
    if (!e || strcmp(e, "restart")) return e;
  }
  return "bottom";
}
#endif
static F DU[7 * 256];
static bool FR;
static int len(const F* s) {
  int n = top(s, 4096);
  return n + (s[n] != F0);
}
#ifdef STOCK
static bool om(int j, const F* ms) {
  if (FR && (j - jS) >> 1 == 1) return 0;
  if (ms[M_MB] != F0) return (j >= jP && j < jS) || (j >= jS + 4 && j < jY);
  if (KID >= 0 && ms[TO - MO + KID] != F0 && (j < 4 || j == jG + 2 || j == jG + 5)) return 0;
  bool d0 = ms[M_F] == F0, d1 = ms[64 + M_F] == F0;
  if (j >= jP && j < jS) return !((j < jP + 2 ? d0 : d1) && luse(ms) >> (j - jP) & 1);
  if (j == jN && (luse(ms) & 80) == 16) return 0;
  if (j >= jS + 4 && j < jQ) return 1;
  int J = j < 4 ? j / 2 : j < jW ? (j - 4) / 3 : j >= jS && j < jS + 4 ? (j - jS) / 2 : -1;
  return J >= 0 && (J ? d1 : d0);
}
#else
static bool om(int j, const F* ms) {
  if (FR && (j - jS) >> 1 == 1) return 0;
  if (ms[M_MB] != F0) return (j >= jP && j < jS) || (j >= jS + 4 && j < jY);
  bool d0 = ms[M_F] == F0, d1 = ms[64 + M_F] == F0;
  if (j >= jP && j < jS) return !((j < jP + 2 ? d0 : d1) && luse(ms) >> (j - jP) & 1);
  if (j == jN && (luse(ms) & 80) == 16) return 0;
  if (j >= jS + 4 && j < jQ) return 1;
  int J = j < 4 ? j / 2 : j < jW ? (j - 4) / 3 : j >= jS && j < jS + 4 ? (j - jS) / 2 : -1;
  return J >= 0 && (J ? d1 : d0);
}
#endif
static void pu(By& b, const F* x, int n) {
  size_t o = b.size();
  b.resize(o + 32 * n);
  memcpy(&b[o], x, 32 * n);
}
static inline int qrow(int i) {
  return i < 128 ? 512 + i : i < 136 ? 640 + i : i < 140 ? 648 + i : QS - 140 + i;
}  // mode B also sends 281 rows of Q (245 without the cap) and its own c, not the handles of Q and of column 0
#ifdef NOCAP
static By pack(const Obj& o, const F* uy0, const F* uy1, bool withset, const u64* Q = QB, const int8_t* cb = CB) {
  By b;
  const F* ms = o.G1 + MO;
  pu(b, ms, 46);
  pu(b, o.G1 + RL, 10);
  u64 pd = !z0(o.pad, 24) + 2 * !z0(o.G1 + PA, 4 * SE);
  FR = ms[M_MB] == F0 && ms[64 + M_F] == F0 && memcmp(o.G1 + 256 * (jS + 2), DU + 1280, 16384);
  {
    F x = {{(u64)len(o.set), (u64)len(o.set + 4096), FR, pd}};
    pu(b, &x, 1);
  }
  if (pd & 1) pu(b, o.pad, 24);
  if (pd & 2) pu(b, o.G1 + PA, 4 * SE);
  if (pd & 1 && ms[M_MB] == F0) pu(b, o.G3 + O0, 320);
  if (ms[M_MB] == F0) {
    pu(b, ms + 46, 2);
    pu(b, ms + 50, 14);
    pu(b, ms + 114, 14);
  }
  pu(b, o.hd(), 16);
  if (ms[M_MB] != F0) {
    pu(b, o.G1 + SG, NSG);
    u64 q[320] = {};
    for (int i = 0; i < 245; i++) q[i] = Q[qrow(i)];
    for (int i = 64 * K - 1; i >= 0; i--) q[245 + i / 27] = q[245 + i / 27] * 5 + cb[i] + 2;
    pu(b, (F*)q, 80);
  } else {
    pu(b, ms + 64, 32);
    F t = F0;
    while (t.l[0] < NID && o.G1[TO + t.l[0]] == F0) t.l[0]++;
    pu(b, &t, 1);
  }
  if (ms[M_F] != F0) pu(b, uy0, 256);
  if (ms[64 + M_F] != F0) pu(b, uy1, 256);
  for (int j = 0; j < K; j++)
    if (!om(j, ms)) {
      pu(b, j == jY ? o.Uy : o.G1 + 256 * j, 256);
      pu(b, o.G3 + 64 * j, 64);
    }
#else
static By pack(const Obj& o, const F* uy0, const F* uy1, bool withset, const u64* Q = QB, const int8_t* cb = CB) {
  By b;
  const F* ms = o.G1 + MO;
  pu(b, ms, 46);
  pu(b, o.G1 + RL, 10);
  u64 pd = !z0(o.pad, 24) + 2 * !z0(o.G1 + PA, 4 * SE);
  FR = ms[M_MB] == F0 && ms[64 + M_F] == F0 && memcmp(o.G1 + 256 * (jS + 2), DU + 1280, 16384);
  {
    F x = {{(u64)len(o.set), (u64)len(o.set + 4096), FR, pd}};
    pu(b, &x, 1);
  }
  if (pd & 1) pu(b, o.pad, 24);
  if (pd & 2) pu(b, o.G1 + PA, 4 * SE);
  if (pd & 1 && ms[M_MB] == F0) pu(b, o.G3 + O0, 320);
  if (ms[M_MB] == F0) {
    pu(b, ms + 46, 2);
    pu(b, ms + 50, 14);
    pu(b, ms + 114, 14);
  }
  pu(b, o.hd(), 16);
  if (ms[M_MB] != F0) {
    pu(b, o.G1 + SG, NSG);
    u64 q[356] = {};
    for (int i = 0; i < 281; i++) q[i] = Q[qrow(i)];
    for (int i = 64 * K - 1; i >= 0; i--) q[281 + i / 27] = q[281 + i / 27] * 5 + cb[i] + 2;
    pu(b, (F*)q, 89);
  } else {
    pu(b, ms + 64, 32);
    F t = F0;
    while (t.l[0] < NID && o.G1[TO + t.l[0]] == F0) t.l[0]++;
    pu(b, &t, 1);
  }
  if (ms[M_F] != F0) pu(b, uy0, 256);
  if (ms[64 + M_F] != F0) pu(b, uy1, 256);
  for (int j = 0; j < K; j++)
    if (!om(j, ms)) {
      pu(b, j == jY ? o.Uy : o.G1 + 256 * j, 256);
      pu(b, o.G3 + 64 * j, 64);
    }
#endif
  pu(b, o.G3 + 64 * K, SM + 64);
  pu(b, o.m1[0], 6 * LX);
  pu(b, o.sc, 32);
  pu(b, o.m2[0], 3 * LN);
  pu(b, &o.nonce, 1);
  u64 s = 0;
  for (int i = 0; i < NC; i++) s += abs(o.z[i]);
  int k = 63 - __builtin_clzll(s * 14 / 10 / NC + 1);
  b.push_back(k);
  size_t p = b.size();
  b.resize(p + 3 * NC);
  u64 a = 0;
  int n = 0;
  for (int i = 0; i < NC; i++) {
    unsigned v = o.z[i] < 0 ? -2 * o.z[i] - 1 : 2 * o.z[i], q = v >> k;
    a |= (u64)(v & ((1u << k) - 1)) << n;
    n += k;
    while (n >= 8) {
      b[p++] = a;
      a >>= 8;
      n -= 8;
    }
    for (; q >= 40; q -= 40) {
      n += 40;
      while (n >= 8) {
        b[p++] = a;
        a >>= 8;
        n -= 8;
      }
    }
    a |= 1ULL << (n + q);
    n += q + 1;
    while (n >= 8) {
      b[p++] = a;
      a >>= 8;
      n -= 8;
    }
  }
  b[p++] = a;
  b.resize(p + 8);
  if (withset)
    for (int c = 0; c < 2; c++) pu(b, o.set + 4096 * c, len(o.set + 4096 * c));
  return b;
}
static int8_t *dc, *uc;
static void wsetup() {
  bid();
  dc = al<int8_t>(7 * NC);
  uc = al<int8_t>(10 * NC);
  u64 nu;
  digits(DUM->z, dc, dc + NC, nu);
  cells(dc + 2 * NC, DUM->G1, 8192);
  cells(dc + 4 * NC, DUM->G3, 4096);
  cells(dc + 5 * NC, DUM->set, 8192);
  Col c[7];
  for (int j = 0; j < 7; j++) c[j] = dc + j * NC;
  commit(c, 7, DU);
}
#ifdef NOCAP
static const char* unpack(const By& b, Obj& o) {
  o.hu = o.pk = 0;
  const F* x = (const F*)b.data();
  static F uy[2][256], u[9 * 256], T[128], er[NR], V[24 * 64];
  static u64 Pb[NR];
  memset(o.G1, 0, sizeof o.G1);
  memset(o.G3, 0, sizeof o.G3);
  F* ms = o.G1 + MO;
  bool sh = 0;
  auto g = [&](F* d, int n) {
    if ((const unsigned char*)(x + n) + 16 > b.data() + b.size()) {
      sh = 1;
      return;
    }
    memcpy(d, x, 32 * n);
    x += n;
  };
  g(ms, 46);
  g(o.G1 + RL, 10);
  F ln = F0;
  g(&ln, 1);
  FR = ln.l[2];
  if (ln.l[3]) return "padded";
  memset(o.pad, 0, 768);
  if (ms[M_MB] == F0) {
    g(ms + 46, 2);
    g(ms + 50, 14);
    g(ms + 114, 14);
  }
  g(o.hd(), 16);
  bool mb = ms[M_MB] != F0;
  static u64 Q[NR], q[320];
  int8_t cb[64 * K];
  if (mb) {
    g(o.G1 + SG, NSG);
    g((F*)q, 80);
    for (int i = 0; i < 245; i++) Q[qrow(i)] = q[i];
    for (int i = 0; i < 64 * K; i++) {
      cb[i] = q[245 + i / 27] % 5 - 2;
      q[245 + i / 27] /= 5;
    }
    memcpy(ms + 64, DC.ms, 1024);
    memcpy(o.cb, cb, 64 * K);
  } else {
    g(ms + 64, 32);
    F t = F0;
    g(&t, 1);
    o.G1[TO + t.l[0] % NID] = F1;
  }
  o.hc = mb;
#else
static const char* unpack(const By& b, Obj& o) {
  o.hu = o.pk = 0;
  const F* x = (const F*)b.data();
  static F uy[2][256], u[9 * 256], T[128], er[NR], V[24 * 64];
  static u64 Pb[NR];
  memset(o.G1, 0, sizeof o.G1);
  memset(o.G3, 0, sizeof o.G3);
  F* ms = o.G1 + MO;
  bool sh = 0;
  auto g = [&](F* d, int n) {
    if ((const unsigned char*)(x + n) + 16 > b.data() + b.size()) {
      sh = 1;
      return;
    }
    memcpy(d, x, 32 * n);
    x += n;
  };
  g(ms, 46);
  g(o.G1 + RL, 10);
  F ln = F0;
  g(&ln, 1);
  FR = ln.l[2];
  if (ln.l[3]) return "padded";
  memset(o.pad, 0, 768);
  if (ms[M_MB] == F0) {
    g(ms + 46, 2);
    g(ms + 50, 14);
    g(ms + 114, 14);
  }
  g(o.hd(), 16);
  bool mb = ms[M_MB] != F0;
  static u64 Q[NR], q[356];
  int8_t cb[64 * K];
  if (mb) {
    g(o.G1 + SG, NSG);
    g((F*)q, 89);
    for (int i = 0; i < 281; i++) Q[qrow(i)] = q[i];
    for (int i = 0; i < 64 * K; i++) {
      cb[i] = q[281 + i / 27] % 5 - 2;
      q[281 + i / 27] /= 5;
    }
    memcpy(ms + 64, DC.ms, 1024);
    memcpy(o.cb, cb, 64 * K);
  } else {
    g(ms + 64, 32);
    F t = F0;
    g(&t, 1);
    o.G1[TO + t.l[0] % NID] = F1;
  }
  o.hc = mb;
#endif
  for (int J = 0; J < 2; J++)
    if (ms[64 * J + M_F] != F0) g(uy[J], 256);
    else memcpy(uy[J], DUM->Uy, 8192);
  for (int j = 0; j < K; j++)
    if (!om(j, ms)) {
      g(j == jY ? o.Uy : o.G1 + 256 * j, 256);
      g(o.G3 + 64 * j, 64);
    }
  g(o.G3 + 64 * K, SM + 64);
  g(o.m1[0], 6 * LX);
  g(o.sc, 32);
  g(o.m2[0], 3 * LN);
  g(&o.nonce, 1);
  if (sh) return "format";
  const unsigned char* p = (const unsigned char*)x;
  int k = *p++;
  size_t n = 0, lim = 8 * (b.data() + b.size() - p - 8);
  if (k > 15) return "format";
  for (int i = 0; i < NC; i++) {
    if (n > lim) return "format";
    u64 w;
    memcpy(&w, p + (n >> 3), 8);
    w >>= n & 7;
    unsigned v = w & ((1u << k) - 1), q = 0;
    w >>= k;
    n += k;
    while (!(w & ((1ULL << 40) - 1))) {
      q += 32;
      n += 32;
      if (n > lim) return "format";
      memcpy(&w, p + (n >> 3), 8);
      w >>= n & 7;
    }
    int t = __builtin_ctzll(w);
    q += t;
    n += t + 1;
    if (q >> (16 - k)) return "format";
    v |= q << k;
    if (v > 65535) return "format";
    o.z[i] = v & 1 ? -(int)(v >> 1) - 1 : v >> 1;
  }
  if (n > lim) return "format";
  p += n / 8 + 9;
  {
    int d = (b.data() + b.size() - p) / 32;
    if (d < 0 || ln.l[0] > 4096 || ln.l[1] > 4096 || d != ln.l[0] + ln.l[1]) return "format";
    memset(o.set, 0, sizeof o.set);
    memcpy(o.set, p, 32 * ln.l[0]);
    memcpy(o.set + 4096, p + 32 * ln.l[0], 32 * ln.l[1]);
  }
#ifdef STOCK
  Col c[24];
  int id[24], m = 0;
  for (int J = 0; J < 2; J++)
    if (!mb && ms[64 * J + M_F] == F0)
      for (int t = 0; t < 7 - 2 * (J && FR); t++) {
        int j = t < 2 ? 2 * J + t : t < 5 ? jG + 3 * J + t - 2 : jS + 2 * J + t - 5;
        if (!om(j, ms)) continue;
        memcpy(o.G1 + 256 * j, DU + 256 * t, 8192);
        c[m] = dc + t * NC;
        id[m++] = j;
      }
  int m0 = m;
#else
  Col c[24];
  int id[24], m = 0;
  for (int J = 0; J < 2; J++)
    if (!mb && ms[64 * J + M_F] == F0)
      for (int t = 0; t < 7 - 2 * (J && FR); t++) {
        int j = t < 2 ? 2 * J + t : t < 5 ? jG + 3 * J + t - 2 : jS + 2 * J + t - 5;
        memcpy(o.G1 + 256 * j, DU + 256 * t, 8192);
        c[m] = dc + t * NC;
        id[m++] = j;
      }
  int m0 = m;
#endif
  if (!canon(o.G1, MO) || !canon(o.set, 8192)) return "word>=p";
  for (int j = 0; j < 4; j++) {
    if (!mb && ms[64 * (j / 2) + M_F] == F0) continue;
    F* h = o.G1 + 256 * (jG + 3 * (j / 2));
    if (j & 1) {
      memcpy(Pb, uy[j / 2], 8192);
      memcpy(Pb + 1024, h + 512, 8192);
    } else memcpy(Pb, h, 16384);
    bitcol(uc + j * NC, Pb);
    c[m] = uc + j * NC;
    id[m++] = jP + j;
  }
  {
    cells(uc + 4 * NC, o.set, 8192);
    for (int j = 0; j < 2; j++) {
      c[m] = uc + (4 + j) * NC;
      id[m++] = jS + 4 + j;
    }
  }
  if (mb) {
    bitcol(uc + 9 * NC, Q);
    c[m] = uc + 9 * NC;
    id[m++] = jQ;
  }
  commit(c + m0, m - m0, u);
  for (int i = m0; i < m; i++) memcpy(o.G1 + 256 * id[i], u + 256 * (i - m0), 8192);
  if (!(luse(ms) & 16)) {
    nmw(Pb, o.G1 + 256 * (jS + 4));
    bitcol(uc + 6 * NC, Pb);
    c[m] = uc + 6 * NC;
    commit(c + m, 1, o.G1 + 256 * jN);
    id[m++] = jN;
  }
  if (!canon(o.pad, 24) || !canon(o.G1 + MO, 512)) return "word>=p";
  cG1(uc + 7 * NC, o);
  Col s[2] = {uc + 7 * NC, uc + 8 * NC};
  commit(s, 2, u);
  pre2(u, T);
  memcpy(o.UG, u, 16384);
  memcpy(o.T, T, 4096);
  Sp<F> sp(F0);
  sp.abT(T);
  sp.abT(T + 64);
  for (int i = 0; i < NZ; i++) sp.sq();
  prehash(o.Uy, 256, 0, T);
  memcpy(o.T + 128, T, 2048);
  o.hu = 1;
  o.fy = ctag(o);
  sp.abT(T);
  for (int t = 0; t < LX; t++) {
    F a[7];
    memcpy(a, o.m1[t], 192);
    a[6] = t < 11 ? o.sc[21 + t] : F0;
    sp.ab(a, 7);
  }
  sp.ab(o.sc, 21);
  F r[LN];
  for (int t = 0; t < LN; t++) {
    sp.ab(o.m2[t], 3);
    r[t] = sp.sq() + o.G1[SG + 21 + t];
  }
  eqF(r, LN, er);
  evalV(c, m, er, V);
  for (int i = 0; i < m; i++) memcpy(o.G3 + 64 * id[i], V + 64 * i, 2048);
  if (mb) {
    if (!canon(o.G3, O0) || !canon(o.Uy, 256) || !canon(o.G1 + SG, 70)) return "word>=p";
    const int16_t* z = o.z;
    F *y = o.G3 + O0, h[320], a[320];
    commit16(&z, 1, y);
    evalV16(&z, 1, er, y + 256);
    ntt64(y + 256);
    for (int j = 0; j < K; j++) {
      for (int i = 0; i < 64; i++) a[i] = fi(-cb[64 * j + i]);
      ntt64(a);
      for (int i = 64; i < 320; i++) a[i] = a[i & 63];
      memcpy(h, j == jY ? o.Uy : o.G1 + 256 * j, 8192);
      if (j == 15) memcpy(h + 246, o.G1 + RL, 320);
      memcpy(h + 256, o.G3 + 64 * j, 2048);
      ntt64(h + 256);
      vmul(h, h, a, 320);
      for (int i = 0; i < 320; i++) y[i] += h[i];
    }
    intt64(y + 256);
  }
  const char* e = parse(o);
  return e ? e : !canon(uy[0], 512, 1) || pack(o, uy[0], uy[1], 1, Q, cb) != b ? "format" : 0;
}
