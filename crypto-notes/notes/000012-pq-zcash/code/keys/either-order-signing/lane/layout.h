// Where the integers of a row lie among a batch slot's lane words, and their weights.
#pragma once
#include "fields.h"
#include <map>
namespace sig {
enum { Q = 8380417, A_OFF = 4190208, ROWS = 2, BITS = 18 };
enum Form { PLAIN, TOP };
struct Held { int first; std::vector<u64> words; std::vector<int> slots; }; // constant words, and the slots that hold them
#ifdef MANY
#include "layout_many.h"
#else
enum { ZB = 507783, UB = 392960, TWO_GAMMA2 = 523776 };
enum { Z_TOP = 2 * ZB + 1 - (1 << 19), U_TOP = 2 * UB - (1 << 19) }; // the twentieth weight
enum { FILE_ROW = 1656, TOP_ROW = 1664, CONSTANTS = 96, SLOT_BITS = 6, LAYOUT = 0x656e616c, LANES_AT = 57376 };
// first words of the parts of a row
struct Layout {
  int zlo, ulo, t, zhi, uhi, w, c, stride, words;
  long z(int s, int j, int i, int q) const { return 64l * stride * s + (q < 16 ? 64 * zlo + 4096 * j + 16 * i + q : 64 * zhi + 1024 * j + 4 * i + q - 16); }
  long u(int s, int k, int i, int q) const { return 64l * stride * s + (q < 16 ? 64 * ulo + 4096 * k + 16 * i + q : 64 * uhi + 1024 * k + 4 * i + q - 16); }
  long w1(int s, int k, int i, int q) const { return 64l * (stride * s + w) + 1024 * k + 4 * i + q; }
  long t1(int s, int k, int i, int q) const { return 64l * (stride * s + t) + 2048 * q + 8 * i + k; }
  long ch(int s, int d, int q) const { return 64l * (stride * s + c) + 2 * d + q; }
  long a(int d, int q) const { return 64l * stride * ROWS + (q < 16 ? 16 * d + q : 4096 + 8 * d + q - 16); }
};
// PLAIN is the order of the circuit file. TOP aligns the parts, and adds 96 constant words that hold the matrix.
static const Layout LAY[2] = {{0, 560, 1328, 448, 1072, 1200, 1648, 1656, 1656 * ROWS}, {0, 448, 960, 1280, 1392, 1520, 1648, 1664, 1664 * ROWS + 96}};
// the word of the circuit file's order that word i of a form is, or -1
static int file_word(Form f, int i) {
  if (f == PLAIN) return i;
  int s = i / 1664, j = i % 1664;
  if (s >= ROWS || j > 1655) return -1;
  return 1656 * s + (j < 448 || j >= 1648 ? j : j < 960 ? j + 112 : j < 1280 ? j + 368 : j < 1392 ? j - 832 : j - 320);
}
// The matrix, centered: polynomial 8 j + k is A[k][j]. Slot number i holds polynomial i mod 64 in its constant words.
struct Matrix {
  int32_t a[56][256];
  const int32_t *at(int k, int j) const { return a[8 * j + k]; }
  u64 word(int p, int i) const {
    u64 w = 0;
    if (p >= 56) return 0;
    if (i < 64) for (int e = 0; e < 4; e++) w |= (u64)((a[p][4 * i + e] + A_OFF) & 65535) << 16 * e;
    else for (int e = 0; e < 8; e++) w |= (u64)((a[p][8 * i - 512 + e] + A_OFF) >> 16) << 8 * e;
    return w;
  }
  std::vector<Held> held() const { std::vector<Held> o; for (int p = 0; p < 56; p++) { o.push_back({0, {}, {p}}); for (int i = 0; i < 96; i++) o[p].words.push_back(word(p, i)); } return o; }
  void read(const u32 *s) { memcpy(a, s + 8, sizeof a); }
  // the check on loading: a bound on the error of a row's equation, for all bits
  bool fits(Form f) const {
    for (int k = 0; k < 8; k++) {
      u64 s = 0;
      for (int j = 0; j < 7; j++) for (int i = 0; i < 256; i++) { if (abs(at(k, j)[i]) > A_OFF) return 0; s += abs(at(k, j)[i]); }
      if (s * ZB + (1ul << 32) >= (f == TOP ? 7ul << 48 : 1ul << 51)) return 0;
    }
    return 1;
  }
};
// a witness of the signature relation as words, in the order of the circuit file
static void encode_row(const int32_t *z, const int32_t *u, const int32_t *w, const int32_t *t, const int32_t *c, u64 *o) {
  const Layout &y = LAY[PLAIN];
  memset(o, 0, 8 * 1656);
  auto put = [&](long p, int b) { o[p >> 6] |= (u64)(b & 1) << (p & 63); };
  auto code = [](int v, int top) { return v >> 19 ? (v - top) | 1 << 19 : v; };
  for (int i = 0; i < 256; i++) {
    for (int j = 0; j < 7; j++) for (int q = 0, v = code(z[256 * j + i] + ZB, Z_TOP); q < 20; q++) put(y.z(0, j, i, q), v >> q);
    for (int k = 0; k < 8; k++) {
      for (int q = 0, v = code(u[256 * k + i] + UB - 1, U_TOP); q < 20; q++) put(y.u(0, k, i, q), v >> q);
      for (int q = 0; q < 4; q++) put(y.w1(0, k, i, q), w[256 * k + i] >> q);
      for (int q = 0; q < 10; q++) put(y.t1(0, k, i, q), t[256 * k + i] >> q);
    }
    put(y.ch(0, i, 0), c[i] > 0), put(y.ch(0, i, 1), c[i] < 0);
  }
}
// Under a top, the weight of a bit is (word of its polynomial) x (an eq weight) x 2^q. These are the polynomials.
enum { P_Z = 0, P_U = 7, P_T = 15, P_W = 23, P_ZTOP = 31, P_UTOP = 38, P_C = 46, P_ROW = 48, P_A = P_ROW * ROWS, POLYS = P_A + 1 };
enum { AT_M = 1, AT_D }; // the point at which a polynomial is read
static int point_of(int p) { return p == P_A || p % P_ROW >= P_C ? AT_D : AT_M; }
static int entries_of(int) { return 256; }
static int planes_of(int p) { int r = p % P_ROW; return p == P_A ? 23 : r < P_T ? 19 : r < P_W ? 10 : r < P_ZTOP ? 4 : 1; }
static long bit_of(int p, int i, int q) {
  const Layout &y = LAY[TOP];
  int s = p / P_ROW, r = p % P_ROW;
  return p == P_A ? y.a(i, q) : r < P_U ? y.z(s, r, i, q) : r < P_T ? y.u(s, r - P_U, i, q) : r < P_W ? y.t1(s, r - P_T, i, q)
       : r < P_ZTOP ? y.w1(s, r - P_W, i, q) : r < P_UTOP ? y.z(s, r - P_ZTOP, i, 19) : r < P_C ? y.u(s, r - P_UTOP, i, 19) : y.ch(s, i, r - P_C);
}
#endif
} // namespace sig
