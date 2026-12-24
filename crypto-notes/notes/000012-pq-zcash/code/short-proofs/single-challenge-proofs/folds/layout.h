// The layout of a column: one BLAKE3 call in integer cells, with the tests, linear rows and slots of Section D.
#pragma once
#include "../common/payment.h"
constexpr int K = CALLS, N = 1018, DATA = 16465, ROWS = 224;
constexpr int MSG = 0, DIR = 512, YLO = 513, YHI = 769, PORT = 1025, REST = 1537;
// Tests: message bits, direction, selection, sums, carries and exclusive ors, the output, then two type classes.
constexpr int T_HI = 256, T_DIR = 512, T_OUT = 15697, T_TYPE = 15953, TESTS = T_TYPE + 1024;
// Public values of a column: 1, the counter's bits, the output's bits, and the values of J on three groups of tests.
enum { P_ONE, P_TYPE, P_OUT = 4, J_HI = 260, J_DIR, J_OUT, P_ALL };
static int public_value(const Statement& st, int j, int i) {
  int p = pub_index(j);
  if (i == P_ONE) return 1;
  if (i < P_OUT) return role(j) >> (i - P_TYPE) & 1;
  if (i < J_HI) return p >= 0 && st.pub[p][(i - P_OUT) / 32] >> (i - P_OUT) % 32 & 1;
  return i == J_HI ? role(j) != PK : i == J_DIR ? role(j) == PATH : p < 0;
}
// Classes 0 and 1 are the type classes of even and odd columns. Classes 2 and 3 link the left halves of the calls
// for nf and pk, and the right halves of those for nf and in. partner(t, j) is the i with (i, j) in W_t, or -1.
static int partner(int t, int j) {
  if (t < 2) return j % 2 == t ? j : -1;
  Role r = role(j), other = t == 2 ? PK : IN; int gap = t - 1;
  return r == NF ? j + gap : r == other ? j - gap : -1;
}
// Rule (R4): port nu is equal in columns j and j + 1 if call j feeds call j + 1 and j = nu mod 2.
static bool joined(int nu, int j) { return j >= 0 && j % 2 == nu && chained(j); }
static int form_of(int nu, int j) { int f = 0; for (int i = 1; i <= j; i++) f += !joined(nu, i - 1); return f; }  // the form psi that reads c_j
constexpr int FORMS = 40, BASE = 9, LCM = 840;
static int digit(int i, int r) { return r ? i / BASE : i % BASE; }
// Slots: u (2K), g (4K), h (2 FORMS), each with lower digits in one block and a top digit beside the data.
constexpr int S_U = 0, S_G = 2 * K, S_H = 6 * K, SLOTS = S_H + 2 * FORMS, L_SLOTS = 24, L_LEN = 13;
static int slot_len(int s) { return s < S_G ? 7 : s < S_G + 2 * K ? 3 : 2; }
static int slot_at(int s) { return s < S_G ? 7 * s : s < S_G + 2 * K ? 14 * K + 3 * (s - S_G) : 20 * K + 2 * (s - S_G - 2 * K); }
// Blocks of ring elements: data and top digits, lower digits, digits and top digits of l, r, then e.
constexpr int BLOCKS = 6, FIRST[BLOCKS + 1] = {0, 17, 19, 20, 21, 25, 29}, USED[BLOCKS] = {DATA + SLOTS, 1936, L_SLOTS * L_LEN, L_SLOTS, 4 * N, 4 * N};
constexpr int HH = 25, ALL = 29;

// Runs the linear maps U and L on cells w and public values pb in any module T. With fill set, w is computed on the way.
template <class T> struct Linear {
  typedef std::array<T, 32> W;
  T* w; const T* pb; T *x, *row; bool fill; int next = REST, tests = 0, rows = 0;
  T product(const T& a, const T& b, int cell) {  // returns a + b - 2y, which must be a bit
    if constexpr (std::is_integral_v<T>) if (fill) w[cell] = a & b;
    return a + b - w[cell] - w[cell];
  }
  W constant(u32 c) { W o; for (int i = 0; i < 32; i++) o[i] = c >> i & 1 ? pb[P_ONE] : T{}; return o; }
  W add(const W& a, const W& b, const W* c) {
    int carries = c ? 2 : 1; W o;
    if constexpr (std::is_integral_v<T>) if (fill) {
      u64 s = 0; for (int i = 0; i < 32; i++) s += u64(a[i] + b[i] + (c ? (*c)[i] : 0)) << i;
      for (int i = 0; i < 32 + carries; i++) w[next + i] = s >> i & 1;
    }
    if constexpr (!std::is_integral_v<T>) {
      T r = c ? T{} - w[next + 33] : T{}; r = r + r - w[next + 32];
      for (int i = 31; i >= 0; i--) { r = r + r + a[i] + b[i] - w[next + i]; if (c) r = r + (*c)[i]; }
      row[rows++] = r;
    }
    for (int i = 0; i < 32 + carries; i++) x[tests++] = w[next + i];
    for (int i = 0; i < 32; i++) o[i] = w[next + i];
    next += 32 + carries; return o;
  }
  W add3(const W& a, const W& b, const W& c) { return add(a, b, &c); }
  W add2(const W& a, const W& b) { return add(a, b, nullptr); }
  W xor_rot(const W& a, const W& b, int n) { W o; for (int i = 0; i < 32; i++) o[(i + 32 - n) % 32] = x[tests++] = product(a[i], b[i], next++); return o; }
  W last(const W& a, const W& b, int k) { W o; for (int i = 0; i < 32; i++) { o[i] = product(a[i], b[i], next++); x[tests++] = o[i] - pb[P_OUT + 32 * k + i]; } return o; }
  // x receives the centered tests X = 2x - J; parity is the column's, used only to fill the ports
  Linear(T* w_, const T* pb_, T* x_, T* row_, bool fill_ = false, int parity = 0) : w(w_), pb(pb_), x(x_), row(row_), fill(fill_) {
    W m[16], o[8], type = constant(0); T sel[256];
    for (int i = 0; i <= DIR; i++) x[tests++] = w[i];
    for (int i = 0; i < 256; i++) {
      x[tests++] = product(w[DIR], w[MSG + i], YLO + i); x[tests++] = product(w[DIR], w[MSG + 256 + i], YHI + i);
      sel[i] = w[MSG + i] - w[YLO + i] + w[YHI + i];
    }
    for (int i = 0; i < 512; i++) m[i / 32][i % 32] = w[MSG + i];
    for (int i = 0; i < 3; i++) type[i] = pb[P_TYPE + i];
    compress(*this, m, type, o);
    if (fill) for (int i = 0; i < 256; i++) w[PORT + 256 * parity + i] = o[i / 32][i % 32], w[PORT + 256 * (1 - parity) + i] = sel[i];
    for (int t = 0; t < 2; t++) for (int i = 0; i < 256; i++)
      x[tests++] = w[PORT + 256 * t + i] - o[i / 32][i % 32], x[tests++] = w[PORT + 256 * (1 - t) + i] - sel[i];
    for (int i = 0; i < TESTS; i++) {
      x[i] = x[i] + x[i];
      if (i < T_TYPE) x[i] = x[i] - pb[i >= T_OUT ? J_OUT : i == T_DIR ? J_DIR : i >= T_HI && i < T_DIR ? J_HI : P_ONE];
    }
  }
};
