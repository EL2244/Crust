// The coefficients of the five stages modulo q, for X^256 + 1 split into factors of degree 1 or 2.
// A coefficient's index is 16 a + x. In degree 2, x = 2 m + c, and a value's index is 16 a + 8 c + s.
#pragma once
#include <algorithm>
#include "lane.h"

namespace lane {
constexpr int SPLIT_E = 13, SUM1_BITS = 20, SUM2_BITS = 21, REST_BITS = 27;  // the cap's rows
inline u32 mulq(u32 a, u32 b) { return u64(a) * b % Q; }
inline u32 modq(long a) { return (a % Q + Q) % Q; }
inline int centered(u32 a) { return a > Q / 2 ? int(a) - Q : int(a); }
inline u32 powq(u32 a, u32 e) { u32 r = 1; for (; e; e >>= 1, a = mulq(a, a)) if (e & 1) r = mulq(r, a); return r; }

struct Stages {
  const Spec& spec;
  int dg, width;          // degree; terms in stages 2 and 4
  u32 pw[512];            // powers of w = psi^degree, of order 512 / degree
  u32 inv_n;              // 1/256 or 1/128
  std::vector<u32> third; // ((32 i' + j') 256 + 16 a + s), with i' = dg i + c and j' = dg j + c'
  explicit Stages(const Spec& s) : spec(s), dg(s.degree), width(16 / s.degree) {
    u32 w = powq(s.psi, dg);
    pw[0] = 1;
    for (int i = 1; i < 512; i++) pw[i] = mulq(pw[i - 1], w);
    inv_n = powq(256 / dg, Q - 2);
    third.assign(size_t(16) * 32 * 256, 0);
    for (int i = 0; i < s.rows; i++)
      for (int j = 0; j < s.cols; j++) {
        u32 u1[256], v[256];
        std::vector<int> a(s.matrix.begin() + 256 * (s.cols * i + j), s.matrix.begin() + 256 * (s.cols * i + j + 1));
        forward(a.data(), u1, v);
        u32 f = j < 8 ? inv_n : 1;  // the later polynomials of r come divided already
        for (int h = 0; h < 16; h++)
          for (int t = 0; t < width; t++)
            for (int c = 0; c < dg; c++)
              for (int c2 = 0; c2 < dg; c2++) {
                u32 z = v[16 * h + 8 * (c ^ c2) + t];
                if (c == 0 && c2 == 1) z = mulq(z, w_to(2 * h + 1 + 32 * t));
                third[(32 * (dg * i + c) + dg * j + c2) * 256 + 16 * h + t] = mulq(z, f);
              }
      }
  }
  u32 w_to(long e) const { return pw[e & (512 / dg - 1)]; }
  int low(int x) const { return x / dg; }                                   // b, or m
  int half(int x) const { return x % dg; }                                  // c
  int value(int c, int s) const { return 8 * c + s; }                       // entry of a value
  u32 c1(int a, int a2) const { return w_to(long(width) * (2 * a + 1) * a2); }
  u32 c2(int a, int s, int b) const { return w_to(long(2 * a + 1 + 32 * s) * b); }
  u32 c3(int i, int c, int j, int c2, int a, int s) const { return third[(32 * (dg * i + c) + dg * j + c2) * 256 + 16 * a + s]; }
  u32 c4(int s, int b) const { return w_to(-32L * s * b); }
  u32 c5(int a2, int a, int b) const { return w_to(-long(2 * a + 1) * b - 2L * width * a * a2); }
  u32 c5_out(int a2) const { return w_to(long(width) * a2); }

  void forward(const int* x, u32* u1, u32* u2) const {
    for (int a = 0; a < 16; a++)
      for (int p = 0; p < 16; p++) {
        u64 t = 0;
        for (int a2 = 0; a2 < 16; a2++) t += u64(c1(a, a2)) * u32(x[16 * a2 + p] + (x[16 * a2 + p] < 0 ? Q : 0));
        u1[16 * a + p] = t % Q;
      }
    for (int a = 0; a < 16; a++)
      for (int c = 0; c < dg; c++)
        for (int s = 0; s < width; s++) {
          u64 t = 0;
          for (int b = 0; b < width; b++) t += u64(c2(a, s, b)) * u1[16 * a + dg * b + c];
          u2[16 * a + value(c, s)] = t % Q;
        }
  }
  void scale(const u32* v, u32* out) const { for (int n = 0; n < 256; n++) out[n] = mulq(v[n], inv_n); }
  void multiply(int i, const std::vector<std::array<u32, 256>>& hat, u32* u3) const {
    for (int a = 0; a < 16; a++)
      for (int c = 0; c < dg; c++)
        for (int s = 0; s < width; s++) {
          u64 t = 0;
          for (int j = 0; j < spec.cols; j++)
            for (int c2 = 0; c2 < dg; c2++) {
              u32 v = hat[j][16 * a + value(c2, s)];
              t += u64(c3(i, c, j, c2, a, s)) * (j < 8 ? v : mulq(v, inv_n));
            }
          u3[16 * a + value(c, s)] = t % Q;
        }
  }
  void backward(const u32* u3, u32* u4) const {
    for (int a = 0; a < 16; a++)
      for (int x = 0; x < 16; x++) {
        u64 t = 0;
        for (int s = 0; s < width; s++) t += u64(c4(s, low(x))) * u3[16 * a + value(half(x), s)];
        u4[16 * a + x] = t % Q;
      }
  }
};
}  // namespace lane
