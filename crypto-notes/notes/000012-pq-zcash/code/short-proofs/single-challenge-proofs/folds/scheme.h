// Scalar folds, in the two-field variant with the encryption row: keys, wallet and verifier.
#pragma once
#include <cstdio>
#include <functional>
#include <memory>
#include "../common/format.h"
#include "../common/gauss.h"
#include "../common/pack.h"
#include "layout.h"
typedef std::vector<int32_t> Ints;
typedef std::vector<i64> Longs;
constexpr u64 Q1 = (1ULL << 50) - 36 * (1 << 24) + 1, Q2 = (1ULL << 50) - 63 * (1 << 24) + 1;
constexpr int P = 1019, FOLDS = 14, NT = 2048, KEYROWS = 4;

// An element of E_1 x E_2: four coordinates modulo Q1, then four modulo Q2, with X^4 = 3.
struct E {
  V v{};
  static V q() { return _mm512_set_epi64(Q2, Q2, Q2, Q2, Q1, Q1, Q1, Q1); }
  u64 at(int i) const { return ((const u64*)&v)[i]; }
  static u64 mod(i128 x, int i) { i64 m = i < 4 ? Q1 : Q2, r = x % m; return r < 0 ? r + m : r; }
  static E of(const i128* c) { E r; for (int i = 0; i < 8; i++) ((u64*)&r.v)[i] = mod(c[i % 4], i); return r; }
  E operator+(const E& b) const { V s = vadd(v, b.v); return {_mm512_min_epu64(s, vsub(s, q()))}; }
  E operator-(const E& b) const { V s = vsub(v, b.v); return {_mm512_min_epu64(s, vadd(s, q()))}; }
  E operator*(i64 c) const { E r; for (int i = 0; i < 8; i++) ((u64*)&r.v)[i] = mod(i128(at(i)) * c, i); return r; }
  E timesX() const { E t = *this + *this + *this; return {_mm512_mask_permutex_epi64(_mm512_permutex_epi64(v, 0x93), 0x11, t.v, 0x93)}; }
};
static E dot(const E* a, const E* b, int n) {
  u128 s[2][7] = {};
  for (int t = 0; t < n; t++) for (int f = 0; f < 2; f++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) s[f][i + j] += u128(a[t].at(4 * f + i)) * b[t].at(4 * f + j);
  E r; for (int i = 0; i < 8; i++) ((u64*)&r.v)[i] = (s[i / 4][i % 4] + (i % 4 < 3 ? 3 * s[i / 4][i % 4 + 4] : 0)) % (i < 4 ? Q1 : Q2);
  return r;
}
static E dot(const E* a, const int16_t* b, int n) {  // |b| <= 2
  E r;
  for (int t0 = 0; t0 < n; t0 += 2048) {
    V s{}; for (int t = t0; t < n && t < t0 + 2048; t++) s = vadd(s, _mm512_mullo_epi64(a[t].v, splat(b[t])));
    E part; for (int i = 0; i < 8; i++) ((u64*)&part.v)[i] = E::mod(((i64*)&s)[i], i);
    r = r + part;
  }
  return r;
}
static i64 dot(const int16_t* a, const int16_t* b, int n) { int32_t s = 0; for (int t = 0; t < n; t++) s += a[t] * b[t]; return s; }
static E operator*(const E& a, const E& b) { return dot(&a, &b, 1); }

// A pair (z, c) seen through the layout. T is an integer type for a column, and E for a fold.
template <class T, class S> struct View { Buf<T> X{TESTS}, cell{DATA}, pb{P_ALL}; Buf<S> slot{SLOTS}, c{K}, row{ROWS}; };
typedef View<int16_t, i64> Column; typedef View<E, E> Fold;
template <class A, class B> static auto main_tests(const A& a, const B& b) {  // sum of omega (X X' - J J')
  auto J = [&](int i, int count) { return a.pb[i] * b.pb[i] * count; };
  return dot(a.X.p, b.X.p, T_TYPE) + dot(a.X.p, b.X.p, T_DIR) - J(P_ONE, T_OUT - 1) - J(J_HI, 512) - J(J_DIR, 1) - J(J_OUT, 256);
}
template <class A, class B> static auto class_product(int t, const A& a, const B& b) {
  int at = t < 2 ? T_TYPE + 512 * t : 256 * (t - 2); auto d = dot(a.X.p + at, b.X.p + at, t < 2 ? 512 : 256); return t < 2 ? d * -1 : d;
}
// For tests: checks that are removed. Bits 0 to 8 are the forms, in the order below.
enum { OFF_ROWS = 1 << 9, OFF_FIELD = 1 << 10, OFF_NORM = 1 << 12 };
static int off = 0;
// Twice the symmetric bilinear forms M_0, C (4), N (2) and A (2), packed in fours.
template <class B> static std::array<E, 3> forms(const Fold& a, const B& b) {
  auto cross = [&](int i, int s) { return a.c[i] * b.slot[s] + a.slot[s] * b.c[i]; };
  E f[12], m = main_tests(a, b) * 2, u;
  for (int t = 0; t < 4; t++) {
    f[1 + t] = class_product(t, a, b) * 2;
    for (int i = 0; i < K; i++) {
      f[1 + t] = f[1 + t] - cross(i, S_G + t * K + i);
      int o = partner(t, i); if (o >= 0) { m = m - cross(i, S_G + t * K + o); if (t >= 2) m = m + a.c[i] * b.c[i] * 512; }
    }
  }
  for (int r = 0; r < 2; r++) {
    f[5 + r] = dot(a.cell.p + PORT + 256 * r, b.cell.p + PORT + 256 * r, 256) * 2;
    for (int i = 0; i < K; i++) { f[5 + r] = f[5 + r] - cross(i, S_H + r * FORMS + form_of(r, i)); E x = cross(i, S_U + r * K + i); f[7 + r] = f[7 + r] + x; u = u + x * digit(i, r); }
  }
  f[0] = m * LCM - u;
  for (int i = 0; i < 9; i++) if (off >> i & 1) f[i] = E{};
  std::array<E, 3> o; for (int t = 0; t < 3; t++) for (int i = 3; i >= 0; i--) o[t] = o[t].timesX() + f[4 * t + i];
  return o;
}

struct Shape { u64 var[2][BLOCKS], bits[6]; u128 bs[2], br[2], bh; u64 rice[14];
  void read(FILE* f) { char t[64]; auto big = [&] { u128 x = 0; if (!f || fscanf(f, "%63s", t) != 1) abort(); for (char* c = t; *c; c++) x = 10 * x + (*c - '0'); return x; };
    for (auto& r : var) for (auto& v : r) v = big();
    for (auto& v : bits) v = big();
    bs[0] = big(); bs[1] = big(); br[0] = big(); br[1] = big(); bh = big();
    for (auto& v : rice) v = big(); } };

struct Folds {
  Shape s; Mod mod; Ntt ntt; std::unique_ptr<Key> key; std::unique_ptr<Format> fmt; std::vector<Gauss> gs, gr;
  u64 R[6]; u8 code[P][3]; int8_t sign[20 * FOLDS]; std::vector<double> cosT, sinT;
  static constexpr int VEC = K + FOLDS + 1, CELLS = ALL * N; static constexpr size_t TAIL = size_t(VEC) * KEYROWS * N * 2;
  int kind(int v, int row) const { return (v < K ? 0 : v < VEC - 1 ? 2 : 4) + (row == 3); }

  Folds(const Shape& sh, const u8* seed) : s(sh), mod(Mod(Q1).init()), ntt(mod, NT) {
    Stream g(seed, 1); key.reset(new Key(mod, KEYROWS, HH, NT, g)); Longs a(N);
    for (int r = 0; r < KEYROWS; r++) for (int c = 0; c < HH; c++) { for (auto& x : a) x = g.below(Q1); set_key(r, c, a); }
    u8 ctx[32]; Sponge(24).absorb("folds, payment of 74 calls", 26).absorb(seed, 32).absorb(&s, sizeof s).finish(0x1f).squeeze(ctx, 32);
    fmt.reset(new Format(mod, TAIL + 2 * (4 * ROWS + L_SLOTS), s.bh, 256, 12, 0, 0, ctx, g));
    for (int b = 0; b < BLOCKS; b++) gs.emplace_back(s.var[0][b]), gr.emplace_back(s.var[1][b]);
    for (int i = 0; i < 6; i++) R[i] = (Q1 - 1 >> s.bits[i]) + 1;
    int v = 0; for (int i = 0; i < 20; i++) for (int j = i + 1; j < 20; j++) for (int k = j + 1; k < 20 && v < P; k++) code[v][0] = i, code[v][1] = j, code[v++][2] = k;
    Mod small(P); for (int i = 0; i < 20 * FOLDS; i++) sign[i] = small.pow(i + 1, P / 2) == 1 ? 1 : -1;
    for (int i = 0; i < P; i++) cosT.push_back(cos(2 * M_PI * i / P)), sinT.push_back(sin(2 * M_PI * i / P));
  }
  void set_key(int r, int c, const Longs& a) { Buf<V> t(NT); for (int i = 0; i < N; i++) t[i] = splat(a[i]); ntt.fwd(t.p); for (int i = 0; i < NT; i++) key->at(r, c, i) = ((u64*)&t[i])[0]; }
  // A times the first HH ring elements of "count" vectors; entry(v, element, i) for i < P. Results in the power basis.
  template <class In, class Out> void apply(const Key& ky, int count, In entry, Out out) const {
    Buf<V> x(size_t(ky.cols) * NT), y(ky.rows * NT);
    for (int v0 = 0; v0 < count; v0 += 8) {
      for (int c = 0; c < ky.cols; c++) { V* t = &x[c * NT];
        for (int i = 0; i < NT; i++) t[i] = V{};
        for (int l = 0; l < 8 && v0 + l < count; l++) for (int i = 0; i < P; i++) ((i64*)&t[i])[l] = entry(v0 + l, c, i);
        for (int i = 0; i < P; i++) t[i] = mod.lift(t[i]);
        ntt.fwd(t); }
      ky.apply(x.p, y.p);
      for (int r = 0; r < ky.rows; r++) { V* t = &y[r * NT]; ntt.inv(t);
        for (int i = 0; i < N; i++) t[i] = mod.lift(vsub(mod.fold(vadd(t[i], t[i + P]), Q1), t[N]));
        for (int l = 0; l < 8 && v0 + l < count; l++) for (int i = 0; i < N; i++) out(v0 + l, r, i, ((u64*)&t[i])[l]); }
    }
  }
  u64 round_to(u64 t, int kd) const { return (t + R[kd] / 2) / R[kd] & ((1ULL << s.bits[kd]) - 1); }
  static void put(Ints& x1, size_t at, u64 m, int b) { int h = b / 2; x1[at] = i64(m & ((1ULL << h) - 1)) - (1 << (h - 1)); x1[at + 1] = i64(m >> h) - (1 << (b - h - 1)); }
  static u64 get(const Ints& x1, size_t at, int b) { int h = b / 2; return u64(x1[at] + (1 << (h - 1))) | u64(x1[at + 1] + (1 << (b - h - 1))) << h; }
  static size_t place(int v, int row, int i) { return 2 * ((size_t(v) * KEYROWS + row) * N + i); }

  struct Challenge { int16_t c[FOLDS][K]; int16_t at[K][3 * FOLDS]; int8_t sg[K][3 * FOLDS]; };  // g_j = sum of sg X^at
  void expand(Sponge g, Challenge& ch) const {
    for (int j = 0; j < K; j++) for (int a = 0; a < FOLDS; a++) {
      uint16_t v; do { g.squeeze(&v, 2); v &= 1023; } while (v >= P);
      ch.c[a][j] = v - P / 2;
      for (int t = 0; t < 3; t++) { int i = 20 * a + code[v][t]; ch.at[j][3 * a + t] = i; ch.sg[j][3 * a + t] = sign[i]; }
    }
  }
  bool answerable(const Challenge& ch) const {  // the test before Theorem D7, on upper bounds for its terms
    double A[FOLDS][FOLDS], B[FOLDS][FOLDS], fro = 0, G = 0, log_s1 = 0;
    for (int a = 0; a < FOLDS; a++) for (int b = 0; b < FOLDS; b++) { i64 d = 0; for (int j = 0; j < K; j++) d += ch.c[a][j] * ch.c[b][j]; A[a][b] = d; if (a == b) fro += d; }
    for (int t = 0; t < 10; t++) {  // s_1^2 is at most the 2^t-th root of the Frobenius norm of (C C^T)^(2^t)
      double f = 0; for (auto& r : A) for (double x : r) f += x * x;
      f = sqrt(f); log_s1 += log(f) / (1 << t);
      for (int a = 0; a < FOLDS; a++) for (int b = 0; b < FOLDS; b++) { B[a][b] = 0; for (int c = 0; c < FOLDS; c++) B[a][b] += A[a][c] * A[c][b] / f / f; }
      memcpy(A, B, sizeof A);
    }
    double s1 = exp(log_s1) * (1 + 1e-9);
    for (int x = 0; x <= P / 2; x++) { double sum = 0;
      for (int j = 0; j < K; j++) { double re = 0, im = 0; for (int t = 0; t < 3 * FOLDS; t++) { int i = x * ch.at[j][t] % P; re += ch.sg[j][t] * cosT[i]; im += ch.sg[j][t] * sinT[i]; } sum += re * re + im * im; }
      G = std::max(G, sum * (1 + 1e-9)); }
    const double F2[BLOCKS] = {K * (DATA / 4.0 + SLOTS), 0, 0, K * L_SLOTS}, kappa[BLOCKS] = {0, 64, 64, 0, 2 / 3., 2 / 3.};
    double total = 0, mixed = 0, top = 0;
    for (int b = 0; b < BLOCKS; b++) {
      double op = s1 / s.var[0][b] + G / s.var[1][b], f = kappa[b] * USED[b] * (fro / s.var[0][b] + 3.0 * FOLDS * K / s.var[1][b]);
      total += F2[b] * op + f; mixed += kappa[b] * op * f; top = std::max(top, kappa[b] * op);
    }
    return (total + 2 * sqrt(85 * mixed) + 170 * top) * (1 + 1e-9) <= 1 / 169.;
  }

  // Joins the scalar folds into one fold over E and runs the layout on it. z[a] has CELLS entries.
  void join(const Statement& st, const std::vector<Longs>& z, const Challenge* ch, Fold& f, std::array<E, 3>& ell) const {
    auto cell = [&](int i) { i128 c[4] = {}; for (int a = FOLDS - 1; a >= 0; a--) c[a % 4] = c[a % 4] * P + z[a][i]; return E::of(c); };
    auto slot = [&](int low, int len, int top) { E x = cell(top); for (int i = len - 1; i >= 0; i--) x = x * 16 + cell(low + i); return x; };
    for (int i = 0; i < DATA; i++) f.cell[i] = cell(i);
    for (int t = 0; t < SLOTS; t++) f.slot[t] = slot(FIRST[1] * N + slot_at(t), slot_len(t), DATA + t);
    for (int j = 0; j < K; j++) { i128 c[4] = {}; if (ch) for (int a = FOLDS - 1; a >= 0; a--) c[a % 4] = c[a % 4] * P + ch->c[a][j]; f.c[j] = E::of(c); }
    for (int i = 0; i < P_ALL; i++) { f.pb[i] = E{}; for (int j = 0; j < K; j++) if (public_value(st, j, i)) f.pb[i] = f.pb[i] + f.c[j]; }
    Linear<E>(f.cell.p, f.pb.p, f.X.p, f.row.p);
    for (int u = 0; u < 3; u++) { E h[2];
      for (int fld = 0; fld < 2; fld++) for (int i = 3; i >= 0; i--) { int t = 8 * u + 4 * fld + i; h[fld] = h[fld].timesX() + slot(FIRST[2] * N + L_LEN * t, L_LEN, FIRST[3] * N + t); }
      ell[u] = {_mm512_mask_mov_epi64(h[0].v, 0xf0, h[1].v)}; }
  }
  // The last two parts of the first message, y' and v, as the verifier's equations define them.
  void tail(const Statement& st, const std::vector<Longs>& z, const Challenge* ch, Ints& x1, Fold& f) const {
    std::array<E, 3> ell; join(st, z, ch, f, ell); auto q = forms(f, f); E half; for (int i = 0; i < 8; i += 4) ((u64*)&half.v)[i] = ((i ? Q2 : Q1) + 1) / 2;
    for (int i = 0; i < 4 * ROWS; i++) put(x1, TAIL + 2 * i, off & OFF_ROWS ? 1ULL << 49 | 1 << 24 : f.row[i / 4].at(i % 4), 50);
    for (int i = 0; i < L_SLOTS; i++) put(x1, TAIL + 2 * (4 * ROWS + i), off & OFF_FIELD << i % 8 / 4 ? 0 : (q[i / 8] * half - ell[i / 8]).at(i % 8), 50);
  }

  struct Response { std::vector<Longs> z = std::vector<Longs>(FOLDS, Longs(CELLS, 0)); Longs ring = Longs(ALL * P, 0); };
  void predict(const Ints& x1, const Challenge& ch, const Response& rs, Longs& Pr) const {  // A z - sum c T, for the 15 folds
    Pr.assign((FOLDS + 1) * KEYROWS * N, 0);
    apply(*key, FOLDS + 1, [&](int v, int c, int i) { return v == FOLDS ? rs.ring[c * P + i] : i < N ? rs.z[v][c * N + i] : 0; },
          [&](int v, int r, int i, u64 y) { Pr[(v * KEYROWS + r) * N + i] = y; });
    for (int r = 0; r < KEYROWS; r++) {
      Longs acc(FOLDS * N, 0), cyc(2 * P, 0), m(N); int kd = r == 3;
      for (int j = 0; j < K; j++) {
        for (int i = 0; i < N; i++) m[i] = get(x1, place(j, r, i), s.bits[kd]);
        for (int a = 0; a < FOLDS; a++) for (int i = 0; i < N; i++) acc[a * N + i] += ch.c[a][j] * m[i];
        for (int t = 0; t < 3 * FOLDS; t++) { i64* o = &cyc[ch.at[j][t]]; if (ch.sg[j][t] > 0) for (int i = 0; i < N; i++) o[i] += m[i]; else for (int i = 0; i < N; i++) o[i] -= m[i]; }
      }
      for (int v = 0; v <= FOLDS; v++) for (int i = 0; i < N; i++) { i64& o = Pr[(v * KEYROWS + r) * N + i];
        o = mod.of(o - i128(R[kd]) * (v < FOLDS ? acc[v * N + i] : cyc[i] + cyc[i + P] - cyc[N])); }
    }
  }
  bool norms(const Ints& x1, const Response& rs, const Longs& Pr) const {
    bool ok = true;
    for (int v = 0; v <= FOLDS; v++) {
      i128 sq[2] = {};  // for the ring fold, P |z|^2
      if (v < FOLDS) for (int i = 0; i < HH * N; i++) sq[0] += i128(rs.z[v][i]) * rs.z[v][i];
      else for (int c = 0; c < HH; c++) { i128 a = 0, b = 0; for (int i = 0; i < P; i++) { i64 y = rs.ring[c * P + i]; a += i128(y) * y; b += y; } sq[0] += P * a - b * b; }
      for (int r = 0; r < KEYROWS; r++) { i128 a = 0, b = 0; int kd = kind(K + v, r);
        for (int i = 0; i < N; i++) { i64 y = mod.center(mod.of(i128(get(x1, place(K + v, r, i), s.bits[kd])) * R[kd] - Pr[(v * KEYROWS + r) * N + i])); a += i128(y) * y; b += y; }
        sq[r == 3] += v < FOLDS ? a : P * a - b * b; }
      for (int t = 0; t < 2; t++) ok &= off & OFF_NORM << (2 * (v == FOLDS) + t) || u128(sq[t]) <= (v < FOLDS ? s.bs[t] : P * s.br[t]);
    }
    return ok;
  }

  // ---- the wallet
  struct Proof { Bytes digest, body; int attempts = 0, grinds = 0; size_t part[4]; Ints x1; };
  struct Cheat { std::function<void(std::vector<Column>&)> cells, slots; std::function<void(Response&)> masks; int ell = -1; };  // for tests
  static void digits(i64 y, int len, int8_t* low, int8_t& top, Stream& g) {
    for (int i = 0; i < len; i++) { int d = y & 15; if (int(g.take(4)) < d) d -= 16; low[i] = d; y = (y - d) >> 4; }
    top = y;
  }
  Proof prove(const Statement& st, const Witness& wit, const u8* seed, const u8* fresh, const Cheat& cheat = {{}, {}, {}, -1}) const {
    std::vector<Column> col(K);
    for (int j = 0; j < K; j++) { Column& c = col[j];
      for (int i = 0; i < 512; i++) c.cell[i] = wit.m[j][i / 32] >> i % 32 & 1;
      c.cell[DIR] = wit.dir[j]; c.c[j] = 1; for (int i = 0; i < P_ALL; i++) c.pb[i] = public_value(st, j, i);
      Linear<int16_t>(c.cell.p, c.pb.p, c.X.p, nullptr, true, j % 2); }
    if (cheat.cells) { cheat.cells(col); for (auto& c : col) Linear<int16_t>(c.cell.p, c.pb.p, c.X.p, nullptr); }
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) {  // the slots, as in Lemma D1
      for (int t = 0; t < 4; t++) col[j].slot[S_G + t * K + i] = class_product(t, col[i], col[j]);
      for (int r = 0; r < 2; r++) col[j].slot[S_H + r * FORMS + form_of(r, i)] = dot(col[i].cell.p + PORT + 256 * r, col[j].cell.p + PORT + 256 * r, 256);
    }
    for (int i = 0; i < K; i++) for (int j = 0; j < i; j++) {
      i64 S = 2 * main_tests(col[i], col[j]); int r = digit(i, 0) == digit(j, 0);
      for (int t = 0; t < 4; t++) { int a = partner(t, i), b = partner(t, j); if (a >= 0) S -= col[j].slot[S_G + t * K + a]; if (b >= 0) S -= col[i].slot[S_G + t * K + b]; }
      col[j].slot[S_U + r * K + i] = LCM / (digit(i, r) - digit(j, r)) * S; col[i].slot[S_U + r * K + j] = -col[j].slot[S_U + r * K + i];
    }
    if (cheat.slots) cheat.slots(col);
    Proof pf; Sponge pre = fmt->oracle_prefix(st); std::vector<std::vector<int8_t>> W(K, std::vector<int8_t>(CELLS, 0));
    for (;;) {
      u8 kk[32]; attempt_key(kk, seed, fresh, fmt->ctx, st, wit, "folds-1", pf.attempts++); Stream g(kk, 0);
      Response y; Ints x1(fmt->l1.len); u8 salt[32]; for (auto& b : salt) b = g.take(8);
      for (int b = 0; b < BLOCKS; b++) {
        for (auto& z : y.z) for (int i = 0; i < USED[b]; i++) z[FIRST[b] * N + i] = gs[b](g);
        for (int i = FIRST[b] * P; i < FIRST[b + 1] * P; i++) y.ring[i] = gr[b](g);
      }
      if (cheat.masks) cheat.masks(y);
      Fold mask; tail(st, y.z, nullptr, x1, mask);
      for (int j = 0; j < K; j++) { int8_t* w = W[j].data();
        for (int i = 0; i < DATA; i++) w[i] = col[j].cell[i];
        for (int t = 0; t < SLOTS; t++) digits(col[j].slot[t], slot_len(t), w + FIRST[1] * N + slot_at(t), w[DATA + t], g);
        auto l = forms(mask, col[j]);
        for (int t = 0; t < L_SLOTS; t++) { i64 q = t % 8 < 4 ? Q1 : Q2, v = l[t / 8].at(t % 8) + (j == 0 && t == cheat.ell); digits(v > q / 2 ? v - q : v, L_LEN, w + FIRST[2] * N + L_LEN * t, w[FIRST[3] * N + t], g); }
        for (int i = FIRST[4] * N; i < CELLS; i++) w[i] = g.ternary(); }
      auto entry = [&](int v, int c, int i) -> i64 { return v == VEC - 1 ? y.ring[c * P + i] : i == N ? 0 : v < K ? W[v][c * N + i] : y.z[v - K][c * N + i]; };
      apply(*key, VEC, entry, [&](int v, int r, int i, u64 t) { int kd = kind(v, r);
        put(x1, place(v, r, i), round_to(mod.of(i128(t) + entry(v, HH + r, i) - entry(v, HH + r, N)), kd), s.bits[kd]); });
      Sponge h(12); if (!fmt->absorb(x1, salt, h)) continue;
      Challenge ch; Format::Digest d; u64 nonce = 0;
      for (;; nonce++) { nonce = fmt->grind(h, pre, nonce); pf.grinds++; d = fmt->digest(h, nonce); expand(fmt->answer(pre, d), ch); if (answerable(ch)) break; }
      // the shifts v, doubled and centered, and the rejection step: |z - o|^2 - |Y|^2 = 2 <Y, v> + |v|^2
      Response rs; mpq_class gap(339, 338); Ints acc(2 * P);
      for (int b = 0; b < BLOCKS; b++) {
        i128 sum[2] = {};
        for (int a = 0; a < FOLDS; a++) { int total = 0, at = FIRST[b] * N; Ints v(USED[b], 0);
          for (int j = 0; j < K; j++) { int c = ch.c[a][j]; total += c; const int8_t* w = &W[j][at]; for (int i = 0; i < USED[b]; i++) v[i] += c * w[i]; }
          for (int i = 0; i < USED[b]; i++) { i64 t = 2 * v[i] - (b == 0 && i < DATA ? total : 0), m = y.z[a][at + i]; sum[0] += i128(4 * m + t) * t; rs.z[a][at + i] = m + v[i]; } }
        for (int c = FIRST[b]; c < FIRST[b + 1]; c++) { alignas(64) int16_t v[2 * P] = {}, o[2 * P] = {}; int bits = b ? 0 : std::clamp(DATA - c * N, 0, N);
          for (int j = 0; j < K; j++) for (int t = 0; t < 3 * FOLDS; t++) { int16_t* dst = v + ch.at[j][t]; const int8_t* w = &W[j][c * N]; int sg = ch.sg[j][t];
            if (sg > 0) for (int i = 0; i < N; i++) dst[i] += w[i]; else for (int i = 0; i < N; i++) dst[i] -= w[i];
            o[ch.at[j][t]] += sg; o[ch.at[j][t] + bits] -= sg; }
          for (int i = 1; i < 2 * P; i++) o[i] += o[i - 1];
          for (int i = 0; i < P; i++) { i64 u = v[i] + v[i + P], t = 2 * u - o[i] - o[i + P], m = y.ring[c * P + i]; sum[1] += i128(4 * m + t) * t; rs.ring[c * P + i] = m + u; } }
        for (int t = 0; t < 2; t++) { mpz_class num = i64(sum[t] >> 60); num = (num << 60) + u64(sum[t] & ((1ULL << 60) - 1)); gap += mpq_class(num, mpz_class(s.var[t][b]) * 8); }
      }
      gap.canonicalize();
      if (!cheat.masks && (gap > 200 || (gap > 0 && !exp_coin_exact(gap.get_num(), gap.get_den(), 1, 1, g.next(), g)))) continue;
      Longs Pr; predict(x1, ch, rs, Pr);
      if (!norms(x1, rs, Pr) && !cheat.masks) continue;
      Writer o; for (u8 b : salt) o.put(b, 8);
      o.put(nonce & 0xffffffff, 32); o.put(nonce >> 32, 32);
      for (int j = 0; j < K; j++) for (int r = 0; r < KEYROWS; r++) for (int i = 0; i < N; i++) o.put(get(x1, place(j, r, i), s.bits[r == 3]), s.bits[r == 3]);
      pf.part[0] = o.bytes();
      for (int b = 0; b < 5; b++) for (auto& z : rs.z) for (int i = 0; i < USED[b]; i++) o.rice(z[FIRST[b] * N + i], s.rice[b]);
      pf.part[1] = o.bytes();
      for (int b = 0; b < 5; b++) for (int i = FIRST[b] * P; i < FIRST[b + 1] * P; i++) o.rice(rs.ring[i], s.rice[5 + b]);
      pf.part[2] = o.bytes();
      for (int v = 0; v <= FOLDS; v++) for (int r = 0; r < KEYROWS; r++) for (int i = 0; i < N; i++) { int kd = kind(K + v, r), b = s.bits[kd];
        i64 hint = (get(x1, place(K + v, r, i), b) - round_to(Pr[(v * KEYROWS + r) * N + i], kd)) & ((1ULL << b) - 1); o.rice(hint >> (b - 1) ? hint - (1LL << b) : hint, s.rice[8 + kd]); }
      pf.body = o.done(); pf.part[3] = pf.body.size(); pf.digest = fmt->publish(d); pf.x1 = std::move(x1);
      return pf;
    }
  }

  // ---- the verifier. The values y' and v are rebuilt from the responses, so a failed equation shows as a wrong digest.
  bool derive(const Statement& st, const Bytes& digest, Format::Digest& d, Challenge& ch) const {
    Sponge pre = fmt->oracle_prefix(st); if (!fmt->complete(pre, digest, d)) return false;
    expand(fmt->answer(pre, d), ch); return true;
  }
  int check(const Statement& st, const Format::Digest& d, const Challenge& ch, const Bytes& body) const {  // 0 accepts
    Reader in(body); u8 salt[32]; Ints x1(fmt->l1.len); Response rs; for (auto& b : salt) b = in.get(8);
    u64 nonce = in.get(32); nonce |= in.get(32) << 32;
    for (int j = 0; j < K; j++) for (int r = 0; r < KEYROWS; r++) for (int i = 0; i < N; i++) put(x1, place(j, r, i), in.get(s.bits[r == 3]), s.bits[r == 3]);
    for (int b = 0; b < 5; b++) for (auto& z : rs.z) for (int i = 0; i < USED[b]; i++) z[FIRST[b] * N + i] = in.rice(s.rice[b]);
    for (int b = 0; b < 5; b++) for (int i = FIRST[b] * P; i < FIRST[b + 1] * P; i++) rs.ring[i] = in.rice(s.rice[5 + b]);
    if (in.bad) return 1;
    Longs Pr; predict(x1, ch, rs, Pr);
    for (int v = 0; v <= FOLDS; v++) for (int r = 0; r < KEYROWS; r++) for (int i = 0; i < N; i++) { int kd = kind(K + v, r), b = s.bits[kd];
      put(x1, place(K + v, r, i), (in.rice(s.rice[8 + kd]) + round_to(Pr[(v * KEYROWS + r) * N + i], kd)) & ((1ULL << b) - 1), b); }
    if (!in.exact()) return 1;
    if (!norms(x1, rs, Pr)) return 4;
    Fold f; tail(st, rs.z, &ch, x1, f);
    Sponge h(12); if (!fmt->absorb(x1, salt, h)) return 2;
    Format::Digest own = fmt->digest(h, nonce); return memcmp(own.w, d.w, 48) ? 3 : 0;
  }
  int verify(const Statement& st, const Bytes& digest, const Bytes& body) const {
    Format::Digest d; Challenge ch; return derive(st, digest, d, ch) ? check(st, d, ch, body) : 6;
  }

  // ---- Lemma D6: plant the encryption row so that it reads ring element 0, and decrypt
  std::unique_ptr<Key> plant(Stream& g) {
    std::unique_ptr<Key> S(new Key(mod, 1, 3, NT, g)), A(new Key(mod, 1, 3, NT, g)); std::vector<Longs> sec(3, Longs(P, 0)); Buf<V> t(NT);
    auto small = [&] { return i64(__builtin_popcount(g.take(3))) - __builtin_popcount(g.take(3)); };
    for (int r = 0; r < 3; r++) { t.zero(); for (int i = 0; i < N; i++) t[i] = splat(mod.of(sec[r][i] = small())); ntt.fwd(t.p); for (int i = 0; i < NT; i++) S->at(0, r, i) = ((u64*)&t[i])[0]; }
    for (int c = 0; c < HH; c++) { Longs b(N);
      for (int r = 0; r < 3; r++) for (int i = 0; i < NT; i++) A->at(0, r, i) = key->at(r, c, i);
      apply(*A, 1, [&](int, int r, int i) { return sec[r][i]; }, [&](int, int, int i, u64 y) { b[i] = mod.of(i128(y) + small() + (c == 0 && i == 0 ? (Q1 + 1) / 2 : 0)); });
      set_key(3, c, b); }
    return S;
  }
  int decrypts(const Key& S, const Ints& x1, const Witness& w) const {  // columns whose message and direction bits come out
    std::vector<int> bad(K, 0);
    apply(S, K, [&](int j, int r, int i) { return i < N ? i64(get(x1, place(j, r, i), s.bits[0]) * R[0] % Q1) : 0; }, [&](int j, int, int i, u64 y) {
      int bit = std::abs(mod.center(mod.of(i128(get(x1, place(j, 3, i), s.bits[1])) * R[1] - y))) > i64(Q1 / 4);
      if (i <= DIR) bad[j] |= bit != (i < DIR ? w.m[j][i / 32] >> i % 32 & 1 : w.dir[j]); });
    return K - std::count(bad.begin(), bad.end(), 1);
  }
};
