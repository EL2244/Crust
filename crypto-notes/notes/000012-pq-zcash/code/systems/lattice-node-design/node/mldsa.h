// ML-DSA-87 arithmetic (FIPS 204 parameters and samplers), shared rho. Reference code: not constant time.
#pragma once
#include <openssl/evp.h>
#include <gmpxx.h>
namespace ml {
typedef int32_t i32;
typedef unsigned char u8;
const i32 Q = 8380417, KK = 8, LL = 7, TAU = 60, BETA = 120, G1 = 1 << 19, G2 = (Q - 1) / 32, OMG = 75,
          ZB = G1 - BETA - 1;
static u64 nkec, nmq;  // counters: Keccak-f, products mod q
static i32 ZT[256], AH[KK][LL][256], AC[KK][LL][256];
static double ADF[KK][LL][512];
static u8 RHO[32];
static void xof(int b, const u8* x, size_t n, u8* o, size_t m) {
  EVP_MD_CTX* c = EVP_MD_CTX_new();
  EVP_DigestInit_ex(c, b == 128 ? EVP_shake128() : EVP_shake256(), 0);
  EVP_DigestUpdate(c, x, n);
  EVP_DigestFinalXOF(c, o, m);
  EVP_MD_CTX_free(c);
}
static void cnt(int b, size_t n, size_t m) {
  int r = b == 128 ? 168 : 136;
  nkec += n / r + (m + r - 1) / r;
}
static inline i32 mq(i64 a) {
  a %= Q;
  return a < 0 ? a + Q : a;
}
static inline i32 ctr(i32 a) { return a > Q / 2 ? a - Q : a; }
static void ntt(i32* w) {
  nmq += 1024;
  int m = 0;
  for (int l = 128; l; l /= 2)
    for (int s = 0; s < 256; s += 2 * l) {
      i64 z = ZT[++m];
      for (int j = s; j < s + l; j++) {
        i32 t = mq(z * w[j + l]);
        w[j + l] = mq(w[j] - t);
        w[j] = mq(w[j] + t);
      }
    }
}
static void intt(i32* w) {
  nmq += 1280;
  int m = 256;
  for (int l = 1; l < 256; l *= 2)
    for (int s = 0; s < 256; s += 2 * l) {
      i64 z = Q - ZT[--m];
      for (int j = s; j < s + l; j++) {
        i32 t = w[j];
        w[j] = mq(t + w[j + l]);
        w[j + l] = mq(z * (t - w[j + l]));
      }
    }
  for (int j = 0; j < 256; j++) w[j] = mq(8347681LL * w[j]);
}
static u64 kecA;
static void init(const u8* rho = 0) {
  for (int i = 0; i < 256; i++) {
    int b = 0;
    for (int j = 0; j < 8; j++) b |= (i >> j & 1) << (7 - j);
    i64 z = 1;
    while (b--) z = z * 1753 % Q;
    ZT[i] = z;
  }
  if (rho) memcpy(RHO, rho, 32);
  else {
    const char* t = "PQ node: shared rho, ML-DSA-87";
    xof(256, (const u8*)t, strlen(t), RHO, 32);
  }
  kecA = 0;
  for (int r = 0; r < KK; r++)
    for (int s = 0; s < LL; s++) {
      u8 x[34], o[1008];
      memcpy(x, RHO, 32);
      x[32] = s;
      x[33] = r;
      xof(128, x, 34, o, 1008);
      int p = 0;
      for (int j = 0; j < 256; p += 3) {
        i32 z = o[p] | o[p + 1] << 8 | (o[p + 2] & 127) << 16;
        if (z < Q) AH[r][s][j++] = z;
      }
      kecA += (p + 167) / 168;
      memcpy(AC[r][s], AH[r][s], 1024);
      intt(AC[r][s]);
      for (int j = 0; j < 256; j++) {
        AC[r][s][j] = ctr(AC[r][s][j]);
        ADF[r][s][256 + j] = AC[r][s][j];
        ADF[r][s][j] = -AC[r][s][j];
      }
    }
}
static void mulA(i32 w[][256], const i32 y[][256]) {
  i32 h[LL][256];
  for (int j = 0; j < LL; j++) {
    for (int k = 0; k < 256; k++) h[j][k] = mq(y[j][k]);
    ntt(h[j]);
  }
  for (int i = 0; i < KK; i++) {
    for (int k = 0; k < 256; k++) {
      i64 s = 0;
      for (int j = 0; j < LL; j++) s += (i64)AH[i][j][k] * h[j][k];
      w[i][k] = s % Q;
    }
    nmq += 256 * LL;
    intt(w[i]);
  }
}
static void cmul(i32* o, const int8_t* c, const i32* s) {
  memset(o, 0, 1024);
  for (int i = 0; i < 256; i++)
    if (c[i])
      for (int k = 0; k < 256; k++) {
        i32 x = c[i] * s[k];
        if (i + k < 256) o[i + k] += x;
        else o[i + k - 256] -= x;
      }
}  // over Z
static void dec(i32 r, i32& r1, i32& r0) {
  r0 = r % (2 * G2);
  if (r0 > G2) r0 -= 2 * G2;
  if (r - r0 == Q - 1) r1 = 0, r0--;
  else r1 = (r - r0) / (2 * G2);
}
static i32 useh(int h, i32 r) {
  i32 a, b;
  dec(r, a, b);
  return h ? b > 0 ? (a + 1) & 15 : (a - 1) & 15 : a;
}
struct Key {
  i32 s1[LL][256], s2[KK][256], t0[KK][256], t1[KK][256];
  u8 K[32];
};
static void keygen(Key& k, const u8* xi) {
  u8 x[66], o[128], b[408];
  memcpy(x, xi, 32);
  x[32] = KK;
  x[33] = LL;
  xof(256, x, 34, o, 128);
  cnt(256, 34, 128);
  memcpy(k.K, o + 96, 32);
  memcpy(x, o + 32, 64);  // the first 32 bytes (rho) are not used
  for (int r = 0; r < LL + KK; r++) {
    x[64] = r;
    x[65] = 0;
    xof(256, x, 66, b, 408);
    i32* s = r < LL ? k.s1[r] : k.s2[r - LL];
    int p = 0;
    for (int j = 0; j < 256; p++)
      for (int z : {b[p] & 15, b[p] >> 4})
        if (z < 15 && j < 256) s[j++] = 2 - z % 5;
    cnt(256, 66, p);
  }
  i32 t[KK][256];
  mulA(t, k.s1);
  for (int i = 0; i < KK; i++)
    for (int j = 0; j < 256; j++) {
      i32 r = mq(t[i][j] + k.s2[i][j]), a = r & 8191;
      if (a > 4096) a -= 8192;
      k.t0[i][j] = a;
      k.t1[i][j] = (r - a) >> 13;
    }
}
struct Sig {
  int8_t c[256];
  u8 ct[64];
  i32 z[LL][256];
  u8 h[KK][256];
  int att;
};
// FIPS 204 signing loop with the challenge map ch(w1)->(c,ct) supplied (false = next attempt); strict: e=-gamma2 counts
// toward the limit on hints, as it does in our circuit (Appendix D, converse of Lemma UH)
static int capn(const u8* r) {
  u8 x[66], b[512];
  memcpy(x, r, 64);
  x[64] = x[65] = 255;
  xof(256, x, 66, b, 512);
  int z = 0, i = 0;
  for (; i < 4096 && z < 1024; i++) z += ~b[i >> 3] >> (i & 7) & 1;
  return i - z;
}  // ones before the 1,024th zero
template <class G>
void sign(Sig& s, const Key& k, const u8* mu, const u8* rnd, bool strict, G ch) {
  u8 x[128], r2[66], b[640];
  memcpy(x, k.K, 32);
  memcpy(x + 32, rnd, 32);
  memcpy(x + 64, mu, 64);
  xof(256, x, 128, r2, 64);
  cnt(256, 128, 64);
  for (int ka = 0;; ka += LL) {
    s.att = ka / LL + 1;
    if (s.att > 256 && s.att > (strict ? capn(r2) : 814)) {
      s.att = 0;
      return;
    }
    i32 y[LL][256], w[KK][256], w1[KK][256], a[256], d[256], r0;
    for (int r = 0; r < LL; r++) {
      r2[64] = ka + r;
      r2[65] = (ka + r) >> 8;
      xof(256, r2, 66, b, 640);
      cnt(256, 66, 640);
      for (int j = 0; j < 256; j++) {
        const u8* p = b + 5 * (j / 2) + 2 * (j & 1);
        y[r][j] = G1 - ((p[0] | p[1] << 8 | p[2] << 16) >> 4 * (j & 1) & 0xfffff);
      }
    }
    mulA(w, y);
    for (int i = 0; i < KK; i++)
      for (int j = 0; j < 256; j++) dec(w[i][j], w1[i][j], r0);
    if (!ch(w1, s)) continue;
    bool ok = 1;
    int n = 0;
    for (int r = 0; r < LL; r++) {
      cmul(a, s.c, k.s1[r]);
      for (int j = 0; j < 256; j++) ok &= abs(s.z[r][j] = y[r][j] + a[j]) <= ZB;
    }
    for (int i = 0; i < KK && ok; i++) {
      cmul(a, s.c, k.s2[i]);
      cmul(d, s.c, k.t0[i]);
      for (int j = 0; j < 256; j++) {
        i32 v = mq(w[i][j] - a[j]), r1, u1, u0;
        dec(v, r1, r0);
        ok &= abs(r0) < G2 - BETA && abs(d[j]) < G2;
        dec(mq(v + d[j]), u1, u0);
        n += (s.h[i][j] = u1 != r1) || (strict && r0 + d[j] == -G2);
      }
    }
    if (ok && n <= OMG) return;
  }
}
// verification algebra: w1 from (t1,c,z,h); v = Az - c t1 2^13 over Z
static bool vfy(const i32 t1[][256], const Sig& s, i32 w1[][256], i64 v[][256]) {
  bool ok = 1;
  int n = 0;
  double zd[LL][256];
  for (int j = 0; j < LL; j++)
    for (int k = 0; k < 256; k++) ok &= abs(s.z[j][k]) <= ZB, zd[j][k] = s.z[j][k];
  if (!ok) return 0;
  for (int i = 0; i < KK; i++) {
    double a[256] = {};
    for (int j = 0; j < LL; j++)
      for (int m = 0; m < 256; m++) {
        const double *p = ADF[i][j] + 256 - m, x = zd[j][m];
        for (int k = 0; k < 256; k++) a[k] += p[k] * x;
      }
    i32 d[256];
    cmul(d, s.c, t1[i]);
    for (int k = 0; k < 256; k++) {
      v[i][k] = (i64)a[k] - ((i64)d[k] << 13);
      w1[i][k] = useh(s.h[i][k], mq(v[i][k]));
      n += s.h[i][k];
    }
  }
  return n <= OMG;
}  // doubles exact: sums < 2^52
}
