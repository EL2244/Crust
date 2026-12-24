// setup.h: set-up of scan.h's tables, once an account (the KEM KeyGen); the tagged hash in plain form
#pragma once
#include "scan.h"
#include <initializer_list>
namespace b3 {
#include "blake3.h"
#undef G
#undef RR
} // namespace b3
extern "C" void km_key(void *, uint8_t *, const uint8_t *, const uint8_t *);
namespace fs {
struct KD {
  u8 h[32];
  u32 a[6][4][256];
  u8 z[32];
};
static W CHAIN;
static u64 NET = 1;
static W N(u64 a, u64 b = 0, u64 c = 0, u64 d = 0) { return {a, b, c, d}; }
static W H(int t, const void *p, long n) {
  u8 b[64 + 32 * 64];
  W h = N(0x00687361682d7170, 0, t, NET), o;
  memcpy(b, &h, 32);
  memcpy(b + 32, &CHAIN, 32);
  memcpy(b + 64, p, 32 * n);
  b3::tree(b, 64 + 32 * n, 0, 1, (u32 *)&o);
  return o;
}
static W H(int t, std::initializer_list<W> l) { return H(t, l.begin(), l.size()); }
static W cv0(int t) {
  W b[2] = {N(0x00687361682d7170, 0, t, NET), CHAIN}, c;
  memcpy(&c, IV, 32);
  b3::cmp((u32 *)&c, (u8 *)b, 0, 64, 1);
  return c;
}
static W cv1(int t, W x, W y) {
  W b[2] = {x, y}, c = cv0(t);
  b3::cmp((u32 *)&c, (u8 *)b, 0, 64, 0);
  return c;
}
static i32 ce(u32 x) {
  x -= ((u64)x * 2642262849u >> 43) * Q;
  return x - (bar((1664 - (i32)x) >> 31) & Q);
} // centred residue, x < 2^31
static int GM[128];
static void tw(int r, int h, int z) {
  z = ce(z);
  int t = h ? (z * 65536 + (z < 0 ? -Q : Q)) / (2 * Q) : 0;
  if (!h) z = -Q;
  for (int k = 0; k < TS / 32; k++) ZT[r][h * TS / 32 + k] = z, ZT[r][(16 + h) * TS / 32 + k] = t;
}
static void ini() {
  if (ZT[0][0]) return;
  int z[128];
  for (int i = 0; i < 128; i++) {
    int b = 0, r = 1;
    for (int j = 0; j < 7; j++) b |= (i >> j & 1) << 6 - j;
    while (b--) r = r * 17 % Q;
    z[i] = r;
    GM[i] = r * r % Q * 17 % Q;
    tw(18 + i / 8, 1 + i % 8, GM[i]);
  }
  for (int h = 1; h < 16; h++) {
    int l = 31 - __builtin_clz(h), s = h - (1 << l);
    tw(0, h, z[h]);
    tw(9, h, z[(2 << l) - 1 - s]);
    for (int b = 0; b < 8; b++) tw(1 + b, h, z[(8 + b << l) + s]), tw(10 + b, h, z[(16 - b << l) - 1 - s]);
  }
  for (int r = 33; r >= 0; r--) tw(r, 0, 0);
}
static void put(Cell &c, int k, u32 x) {
  if (ISA == 'n')
    ((u16 *)c)[k] = x, ((u16 *)c)[8 + k] = x >> 16;
  else
    ((u32 *)c)[k] = x;
}
static u32 pr(i32 a, i32 b) { return (u16)a | (u32)b << 16; }
// na DISTINCT vr of g = 2^k keys each, each shared by nv <= 4 accounts, one avk each (au[nv a + v]); au = 0: vr is ik (a viewer)
NI int open_(Acct &a, int fmt, int g, int t, u64 net, W chain, int na, const W *au, const W *vr, int nv) {
  if (g < 1 || g & g - 1 || na < 1 || g * na > 256 || t < 1 || t > 16 || nv < 1 || nv > 4) return 0;
  for (int i = 0; i < na; i++)
    for (int j = 0; j < i; j++)
      if (!memcmp(vr + i, vr + j, 32)) return 0;
  ini();
  NET = net;
  CHAIN = chain;
  a.fmt = fmt;
  a.g = g;
  a.G = g * na;
  a.t = t;
  a.nv = au ? nv : 0;
  int n = a.G + 7 >> 3;
  a.sz = 32L * n * (5 * 512 + 8 * NW) + 8L * n * (128 * SK + 64) + 256 * na;
  a.A = (Cell *)((u8 *)aligned_alloc(64, 64 + a.sz) + 64); // free() of the block before reads the start of this one (bench/ct)
  memset((u8 *)a.A - 64, 0, 64 + a.sz);
  a.w = a.A + 5 * 512 * n;
  a.S = (u8 *)(a.w + 8 * NW * n);
  a.o = (W *)(a.S + 8 * n * (128 * SK + 64));
  W par = N(fmt, g, t, 49), x;
  a.z = {};
  for (int i : {1, 2, 3, 4, 5, 31, 36, 240, 241, 242, 243, 244, 245, 246, 247, 248}) a.cv[ti(i)] = spw(&(x = cv0(i)));
  a.cv[9] = spw(IV);
  a.par = spw(&par);
  static KD d;
  u8 ek[1568];
  for (int i = 0; i < a.G; i++) {
    W v = vr[i / g], ik = au ? H(240, {v, par, N(0), N(0)}) : v, s = H(240, {ik, par, N(3), N(i % g)}),
      z = H(240, {ik, par, N(4), N(i % g)});
    km_key(&d, ek, (u8 *)&s, (u8 *)&z);
    W w[NW] = {{}, H(241, ek, 49), cv1(240, ik, par), cv1(31, v, N(1)), cv1(31, v, N(2)), N(i % g)};
    memcpy(w, d.h, 32);
    W *y = a.o + i / g * 7;
    for (int k = 0; k < a.nv; k++) y[3 + k] = w[6 + k] = au[i / g * nv + k];
    y[0] = H(240, {v, par, N(1), N(0)});
    y[1] = w[3];
    y[2] = w[4];
    for (int k = 0; k < 8 * NW; k++) put(a.w[k * n + i / 8], i % 8, ((u32 *)w)[k]);
    memcpy(a.S + 128 * SK * 8 * n + 64 * i, w, 64);
    for (int p = 0; p < 128; p++)
      for (int j = 0; j < 4; j++) {
        for (int r = 0; r < 5; r++)
          put(a.A[((p * 5 + r) * 4 + j) * n + i / 8], i % 8,
              pr(ce(512 * d.a[r][j][2 * p]), ce(512 * d.a[r][j][2 * p + 1])));
        i32 b = ce(512 * d.a[5][j][2 * p]), c = ce(512 * d.a[5][j][2 * p + 1]), e = ce((c + Q) * GM[p]);
        i16 *o = (i16 *)(a.S + (128 * (i / KC * KC) + p * KC + i % KC) * SK);
        if (ISA == 'n')
          o[j] = b, o[4 + j] = ce(e - b + Q), o[8 + j] = ce(c - b + Q);
        else {
          o[2 * j] = b;
          o[2 * j + 1] = e;
          o[8 + 2 * j] = c, o[9 + 2 * j] = b;
        }
      }
  }
  memset(&d, 0, sizeof d);
  return 1;
}
static int open(Acct &a, int fmt, int g, int t, u64 net, W chain, int na, const W *au, const W *vr, int nv = 1) {
  int r = open_(a, fmt, g, t, net, chain, na, au, vr, nv);
  burn();
  return r;
} // its time depends on the public key's matrix seed rho, through FIPS 203's sampling (Arriaga, Barbosa and Jarecki, ePrint 2025/1399)
static void shut(Acct &a) {
  memset(a.A, 0, a.sz);
  __asm__ volatile("" ::"r"(a.A) : "memory");
  free((u8 *)a.A - 64);
  entries(a, 0, 0, 0, 0);
}
} // namespace fs
