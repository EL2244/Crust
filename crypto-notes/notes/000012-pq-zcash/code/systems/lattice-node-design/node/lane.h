// free bit columns: when slot J is empty (and the node is not B) its two handle-bit columns 2J,2J+1 are free Boolean
// cells. Lane l = t_id * sum_u w[u] P_col(i,u), one more virtual lane. Block = fixed linear map from the lanes of one
// step to wires (three forms of one matrix).
#pragma once
#ifdef STOCK
#include "keccak_lanes.h"
static void (*KBIN)();
static inline bool kcu(int l) { return l >= K0 && l < K0 + 6; }
#endif
struct Lane {
  int id, col;
  F w[64];
};
struct Mac {
  int id, n, o;
  void (*fw)(F* o, const F* x), (*ft)(F* o, const F* er, const F* r, const F* k), (*bw)(const F* g, F* y);
};  // x,y: [lane][LS]; ft: lane l, row i = er[i]k[l]; bw ADDS
const int LS = NR + 256, NMX = 1 << 14;
#ifdef NOCAP
static Lane LN_[NXL];
static std::vector<Mac> MC;
static int nln, nmx, LUSE[64];
static F *LV, *lX, *MXV, *MXG, *LER;
static const F *Lp[NXL], *Lk;
u64 PF[6][NR];  // the caller fills the columns that its step reads
static int LANY;
// columns: 0-3 handle bits, 4 name bits (the step then has no name), 5 Q (rows 0-511, 1024-2047 only)
static inline int lcol(int c) { return c < 4 ? jP + c : jN + c - 4; }
#else
static Lane LN_[NXL];
static std::vector<Mac> MC;
static int nln, nmx, LUSE[64];
static F *LV, *lX, *MXV, *MXG, *LER;
static const F *Lp[NXL], *Lk;
u64 PF[6][NR];  // the caller fills the columns that its step reads
static int LANY;
// columns: 0-3 handle bits, 4 name bits (the step then has no name), 5 Q (rows 296-511, 1024-2047 only)
static inline int lcol(int c) { return c < 4 ? jP + c : jN + c - 4; }
#endif
static int deflane(int id, int col, const F* w) {
  if (nln == NXL) {
    puts("lanes full");
    exit(1);
  }
  LN_[nln].id = id;
  LN_[nln].col = col;
  memcpy(LN_[nln].w, w, 2048);
  LUSE[id] |= 1 << col;
  LANY |= 1 << col;
  return nln++;
}
static int defmac(Mac m) {
  m.o = nmx;
  nmx += m.n;
  if (nmx > NMX) abort();
  MC.push_back(m);
  return m.o;
}
static void lanetab();  // lanes_all.h
static void laneinit() {
  if (LV) return;
  LV = al<F>(NXL * LS);
  lX = al<F>(NXL * LS);
  MXV = al<F>(NMX);
  MXG = al<F>(NMX);
  LER = al<F>(LS);
  lanetab();
  F z[64] = {};
  while (nln < NXL) deflane(63, 0, z);
}
#ifdef STOCK
static void laneread(int id, const F& t = F1) {
  for (int l = 0; l < NXL; l++)
    if (LN_[l].id == id) {
      if (kcu(l)) {
        if (l < K0 + 5) continue;
        KBIN();
      } else lanesb(PF[LN_[l].col], LN_[l].w, LV + l * LS);
      if (t != F1) vscale(LV + l * LS, LV + l * LS, t, NR);
    }
  for (auto& m : MC)
    if (m.id == id) m.fw(MXV + m.o, LV);
}  // witness values
#else
static void laneread(int id, const F& t = F1) {
  for (int l = 0; l < NXL; l++)
    if (LN_[l].id == id) {
      lanesb(PF[LN_[l].col], LN_[l].w, LV + l * LS);
      if (t != F1) vscale(LV + l * LS, LV + l * LS, t, NR);
    }
  for (auto& m : MC)
    if (m.id == id) m.fw(MXV + m.o, LV);
}  // witness values
#endif
static void lanefwd(const F* er, const F* r, const F* k) {
  memcpy(LER, er, 32 * NR);
  for (int l = 0; l < NXL; l++) Lp[l] = er;
  Lk = k;
  for (auto& m : MC) m.ft(MXV + m.o, LER, r, k);
}
static void lanehash(SHA256_CTX& h) {
  F r[LN], k[NXL];
  static F er[NR], o[NMX];
  for (int i = 0; i < LN; i++) r[i] = hashF("lane r", i);
  for (int l = 0; l < NXL; l++) {
    k[l] = hashF("lane k", l);
    SHA256_Update(&h, LN_ + l, sizeof(Lane));
  }
  veq(er, r, LN);
  lanefwd(er, r, k);
  memset(LV, 0, 32 * NXL * LS);
  memset(lX, 0, 32 * NXL * LS);
  for (int l = 0; l < NXL; l++) vscale(LV + l * LS, er, k[l], NR);
#ifdef NOCAP
  for (auto& m : MC) {
    m.fw(o + m.o, LV);
    if (memcmp(o + m.o, MXV + m.o, 32 * m.n)) {
      puts("block: tensor form differs");
      exit(1);
    }
  }
  for (int l = 0; l < NXL; l++)
    for (int i = 0; i < NR; i++) LV[l * LS + i] = hashF("lane x", l * NR + i);
  F a = F0, b = F0;
  for (auto& m : MC) {
    m.fw(o + m.o, LV);
    for (int i = 0; i < m.n; i++) a += o[m.o + i] * (MXG[m.o + i] = hashF("lane g", m.o + i));
    m.bw(MXG + m.o, lX);
  }
  for (int l = 0; l < NXL; l++) b += vdot(LV + l * LS, lX + l * LS, NR);
  if (a != b) {
    puts("block: transpose differs");
    exit(1);
  }
#else
  for (auto& m : MC) {
    m.fw(o + m.o, LV);
    if (memcmp(o + m.o, MXV + m.o, 32 * m.n)) {
      puts("block: tensor form differs");
      exit(1);
    }
  }
  for (int l = 0; l < NXL; l++)
    for (int i = 0; i < NR; i++) LV[l * LS + i] = hashF("lane x", l * NR + i);
  F a = F0, b = F0;
  for (auto& m : MC) {
    m.fw(o + m.o, LV);
    for (int i = 0; i < m.n; i++) a += o[m.o + i] * (MXG[m.o + i] = hashF("lane g", m.o + i));
    m.bw(MXG + m.o, lX);
  }
  for (int l = 0; l < NXL; l++) b += vdot(LV + l * LS, lX + l * LS, NR);
  if (a != b) {
    puts("block: transpose differs");
    exit(1);
  }
  for (int l = 0; l < NXL; l++)
    if (LN_[l].col == 5)
      for (int i = 0; i < 1024; i++)
        if ((i < QR || i > 511) && lX[l * LS + i] != F0) {
          puts("block reads a coin row");
          exit(1);
        }
#endif
  SHA256_Update(&h, o, 32 * nmx);
  SHA256_Update(&h, lX, 32 * NXL * LS);
  memset(LV, 0, 32 * NXL * LS);
  memset(MXV, 0, 32 * NMX);
  memset(MXG, 0, 32 * NMX);
}  // vk binds the table and each block by its action on fixed vectors
#ifdef NOCAP
static inline W lanew(int l, int row) {
  if (LN_[l].id != B.st) {
    puts("foreign lane");
    exit(1);
  }
  return W{B.put(O_LV, row, l, 0, B.rec ? F0 : LV[l * LS + row])};
}
#else
static inline W lanew(int l, int row) {
  if (LN_[l].id != B.st) {
    puts("foreign lane");
    exit(1);
  }
  if (LN_[l].col == 5 && (row < QR || row >> 9 == 1)) {
    puts("lane reads a coin row");
    exit(1);
  }
  return W{B.put(O_LV, row, l, 0, B.rec ? F0 : LV[l * LS + row])};
}
#endif
static inline W macw(int i) {
  if (B.rec)
    for (auto& m : MC)
      if (i >= m.o && i < m.o + m.n && m.id != B.st) {
        puts("foreign block");
        exit(1);
      }
  return W{B.put(O_MX, i, 0, 0, B.rec ? F0 : MXV[i])};
}
