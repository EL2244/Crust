// ML-DSA-87 signing under a matrix seed that all keys share (FIPS 204 pure mode, ctx "PQnode-SpendAuth", message = 32
// bytes). Reference code, not constant time.
#pragma once
#include "mldsa.h"
namespace sk {
using namespace ml;
const char CTX[17] = "PQnode-SpendAuth";
const int PKB = 2592, SGB = 4627;
static void pkb(u8* o, const i32* x, int n, int b) {
  memset(o, 0, n * b / 8);
  for (int i = 0; i < n * b; i++) o[i >> 3] |= (x[i / b] >> (i % b) & 1) << (i & 7);
}
static void upb(i32* x, const u8* o, int n, int b) {
  memset(x, 0, 4 * n);
  for (int i = 0; i < n * b; i++) x[i / b] |= (o[i >> 3] >> (i & 7) & 1) << (i % b);
}
static void pkenc(u8* pk, const Key& k) {
  memcpy(pk, RHO, 32);
  pkb(pk + 32, k.t1[0], 2048, 10);
}
static void blk0(u8* b, const u8* pk, const u8* msg, const char* ctx = CTX) {
  xof(256, pk, PKB, b, 64);
  b[64] = 0;
  b[65] = 16;
  memcpy(b + 66, ctx, 16);
  memcpy(b + 82, msg, 32);
}  // tr||M', 114 bytes
static int sib(int8_t* c, const u8* ct) {
  u8 b[1088];
  xof(256, ct, 64, b, 1088);
  memset(c, 0, 256);
  int p = 8;
  for (int i = 196; i < 256; i++) {
    int j;
    do j = b[p++];
    while (j > i);
    c[i] = c[j];
    c[j] = 1 - 2 * (b[(i - 196) >> 3] >> ((i - 196) & 7) & 1);
  }
  return p - 8;
}
static void chal(u8* ct, const u8* mu, const i32 w1[][256]) {
  u8 x[1088];
  memcpy(x, mu, 64);
  pkb(x + 64, w1[0], 2048, 4);
  xof(256, x, 1088, ct, 64);
}
static int ssign(u8* sg, const Key& k, const u8* msg, const u8* rnd, const char* ctx = CTX) {
  u8 pk[PKB], b[136], mu[64];
  pkenc(pk, k);
  blk0(b, pk, msg, ctx);
  xof(256, b, 114, mu, 64);
  Sig s;
  sign(s, k, mu, rnd, 0, [&](i32 w1[][256], Sig& s) {
    chal(s.ct, mu, w1);
    sib(s.c, s.ct);
    return true;
  });
  memcpy(sg, s.ct, 64);
  i32 y[1792];
  for (int i = 0; i < 1792; i++) y[i] = G1 - s.z[i / 256][i % 256];
  pkb(sg + 64, y, 1792, 20);
  u8* h = sg + 4544;
  memset(h, 0, 83);
  int n = 0;
  for (int i = 0; i < 8; i++) {
    for (int j = 0; j < 256; j++)
      if (s.h[i][j]) h[n++] = j;
    h[OMG + i] = n;
  }
  return s.att;
}
static bool sdec(Sig& s, const u8* sg) {
  memcpy(s.ct, sg, 64);
  upb(s.z[0], sg + 64, 1792, 20);
  for (int i = 0; i < 1792; i++) s.z[i / 256][i % 256] = G1 - s.z[i / 256][i % 256];
  const u8* h = sg + 4544;
  memset(s.h, 0, 2048);
  int n = 0;
  for (int i = 0; i < 8; i++) {
    if (h[OMG + i] < n || h[OMG + i] > OMG) return 0;
    for (int f = n; n < h[OMG + i]; n++) {
      if (n > f && h[n - 1] >= h[n]) return 0;
      s.h[i][h[n]] = 1;
    }
  }
  for (; n < OMG; n++)
    if (h[n]) return 0;
  return 1;
}
}
