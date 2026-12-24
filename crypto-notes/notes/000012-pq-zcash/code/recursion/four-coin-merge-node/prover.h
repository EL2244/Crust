// The prover: columns from two children and a payload, the four rounds, and the response.
#pragma once
#include <functional>

#include "check.h"

struct Columns {
  Row s[COLS][ROWS];
  Row& at(Place p) { return s[p.col][p.row]; }
};

// Places a child's body, the bits of its p_i, its slack bits and its copy (Section F).
inline void place_child(Columns& w, int I, const Body& o, const Opened& open) {
  for (int i = 0; i < ROWS; i++)
    for (int u = 0; u < DEG; u++) {
      i32 high = (o.z[i].c[u] + 10 + DIGIT * 4096) / DIGIT - 4096;
      w.s[col_high(I)][i].c[u] = high, w.s[col_low(I)][i].c[u] = o.z[i].c[u] - DIGIT * high;
    }
  for (int m = 0; m < CELLS; m++) w.s[LAYOUT.cell[m].col(I)][LAYOUT.cell[m].row[I]] = o.cell[m];
  Row bits[BITROWS];
  for (int i = 0; i < 4; i++) {
    bit_planes(bits, open.p[i]);
    for (int t = 0; t < BITROWS; t++) w.at(bit_place(I, i, t)) = bits[t];
  }
  i64 h[BLOCKS][DEG];
  for (int f = 0; f < BLOCKS; f++) {
    o.integers(h[f], AT_H + f);
    if (!BLOCK[f].bits)
      for (int u = 0; u < SLACK; u++)
        w.at(slack_place(I, f)).c[slack_offset(f) + u] = (BLOCK[f].bound2 - h[f][0]) >> u & 1;
  }
  K co[32];
  for (int a = 0; a < 4; a++) co[a] = open.psi1[N1 + a];
  for (int f = 0; f < BLOCKS; f++) {
    co[4 + f].c[0] = residue(h[f][0]);
    for (int i = 1; i < 4; i++) co[4 + f].c[i] = mul(residue(h[f][16 * i] - h[f][DEG - 16 * i]), (q + 1) / 2);
    if (!BLOCK[f].bits) co[4 + f] += pair(w.at(slack_place(I, f)), slack_powers(f));
  }
  Poly copy = pack(co);
  i64 x[DEG];
  for (int u = 0; u < DEG; u++) x[u] = centered(copy.c[u]);
  write_planes(&w.s[col_first(I)][COPY_ROW], PLANES, x);
}

// Values at the integers of the products of interpolation weights that make up psi_1 and psi_2.
// SIDE is n1 or n2. A row of a table is one product, at the points 0, 1, ...
template <int SIDE, int NODES, int POINTS, int CLASSES>
struct Tables {
  static constexpr int WIDTH = (POINTS + 15) / 16 * 16, PAIRS = SIDE * (SIDE + 1) / 2;
  u64 node[POINTS][NODES], g[POINTS][SIDE];
  alignas(64) u64 row[SIDE * NODES + CLASSES * PAIRS][WIDTH] = {};
  // extra(t, a) is entry a of g at the extra node t, and member(c, t) says if class c has node t.
  Tables(std::function<u64(int, int)> extra, std::function<bool(int, int)> member) {
    for (int x = 0; x < POINTS; x++) {
      K l[NODES];
      lagrange<NODES>(l, K(x));
      for (int t = 0; t < NODES; t++) node[x][t] = l[t].c[0];
      for (int a = 0; a < SIDE; a++) {
        g[x][a] = node[x][a];
        for (int t = SIDE; t < NODES; t++) g[x][a] = add(g[x][a], mul(node[x][t], extra(t, a)));
      }
      int n = 0;
      for (int a = 0; a < SIDE; a++)
        for (int b = 0; b < NODES; b++) row[n++][x] = mul(g[x][a], node[x][b]);
      for (int c = 0; c < CLASSES; c++) {
        u64 share = 0;
        for (int t = 0; t < NODES; t++) share = add(share, member(c, t) ? node[x][t] : 0);
        for (int a = 0; a < SIDE; a++)
          for (int b = a; b < SIDE; b++) row[n++][x] = mul(mul(share, a == b ? 1 : 2), mul(g[x][a], g[x][b]));
      }
    }
  }
  // out[x] = sum_i k[i] row[i][x]
  void evaluate(K* out, K* k) const {
    constexpr int count = sizeof row / sizeof row[0];
    static_assert(count <= 2048);
    for (int i = 0; i < count; i++)
      for (u64& c : k[i].c) c = to_montgomery(c);
    for (int x = 0; x < WIDTH; x += 16) {
      V lo[4][2], hi[4][2];
      for (int a = 0; a < 4; a++) lo[a][0] = lo[a][1] = hi[a][0] = hi[a][1] = vzero();
      for (int i = 0; i < count; i++)
        for (int a = 0; a < 4; a++)
          for (int u = 0; u < 2; u++) {
            V s = bcast(k[i].c[a]), t = load(row[i] + x + 8 * u);
            lo[a][u] = mlo(lo[a][u], s, t), hi[a][u] = mhi(hi[a][u], s, t);
          }
      alignas(64) u64 r[4][16];
      for (int a = 0; a < 4; a++)
        for (int u = 0; u < 2; u++) store(r[a] + 8 * u, csub(montgomery<q>(lo[a][u], hi[a][u]), bcast(q)));
      for (int u = 0; u < 16 && x + u < POINTS; u++)
        for (int a = 0; a < 4; a++) out[x + u].c[a] = r[a][u];
    }
  }
};
// For psi_1, class 0 is a block that fills its column, and classes 1 to 3 are the blocks of the
// mixed column. For psi_2, class 0 is the grid and class 1 the gadget point.
using Tables1 = Tables<N1, NODES1, PSI1, 4>;
using Tables2 = Tables<N2, NODES2, PSI2, 2>;
inline const std::unique_ptr<Tables1> TABLES1(new Tables1(
    [](int, int a) { return a == 0; },
    [](int c, int t) { return t < N1 && (c == 0 || block_of(COL_MIXED, t) == PAYLOAD + c - 1); }));
inline const std::unique_ptr<Tables2> TABLES2(
    new Tables2([](int, int a) { return a < PLANES ? 1ULL << 5 * a : 0; },
                [](int c, int t) { return (t == N2) == (c == 1); }));

// out[a] = sum_j [x[j][a], w[j]] for a < count, two at a time. At most 255 columns.
inline void pair_rows(K* out, const Poly* const* x, const Spread* const* w, int columns, int count) {
  for (int a = 0; a < count; a += 2) {
    PairSum s[2];
    for (int j = 0; j < columns; j++)
      for (int v = 0; v < VECS; v++) {
        V y0 = load(x[j][a].c + 8 * v), y1 = load(x[j][a + 1].c + 8 * v);
        for (int i = 0; i < 4; i++) {
          V t = load(w[j]->t[i].c + 8 * v);
          s[0].lo[i] = mlo(s[0].lo[i], y0, t), s[0].hi[i] = mhi(s[0].hi[i], y0, t);
          s[1].lo[i] = mlo(s[1].lo[i], y1, t), s[1].hi[i] = mhi(s[1].hi[i], y1, t);
        }
      }
    out[a] = s[0].value(), out[a + 1] = s[1].value();
  }
}

// Hooks for the tests, which change a message before it is hashed, or a digest.
struct Tamper {
  std::function<void(int round, Body&, const Instance&)> message;
  std::function<bool(int i, const Poly* p, Digest&)> digest;  // false asks for another try
  bool skip_checks = false;                                   // hand on a body even if it is not tight
};

struct Prover : HugePages {
  // In the linear part of the sum, the two digits of a response act as one line, as their
  // weights differ by the factor b. Lines 0 and 1 are the responses, lines 2 to 7 columns 4 to 9.
  static constexpr int LINES = 8, OFFSET = 2048;
  static int line_of(int col) { return col < 4 ? col / 2 : col - 2; }

  Columns w;
  Hat hat[COLS][ROWS], flipped[ROWS];
  Poly u[COLS * RANK];
  IntPoly gram[COLS][Tables1::PAIRS], h[BLOCKS], response[2][ROWS], contracted[COLS][D2 + 1];
  // Rows interleaved for the layer b: four at a time as bytes s + 128 if they fit, else two at a time.
  static constexpr int QUADS = (ROWS + 3) / 4;
  alignas(64) u8 interleaved[COLS][2 * QUADS][4 * DEG];
  bool bytes[COLS];
  alignas(64) uint16_t spread[N1][N2][VECS][4][8];  // t_i s + OFFSET, for one line
  Poly lambda[LINES][ROWS], x1[COLS][N2], line1[LINES][N2];
  Spread right[COLS][N2];
  Factor digest_weight[2][4][RANK2];
  System system;
  Poly p[RANK1], p_before_nonce[RANK1];
  int restarts, nonces;

  // Everything that does not depend on a challenge.
  void prepare() {
    commit<COLS>(u, hat[0], w.s[0]);
    for (int j = 0; j < COLS; j++) gram_matrix(j);
    for (int f = 0; f < BLOCKS; f++) norm_form(f);
    for (int j = 0; j < COLS; j++) interleave(j);
    for (int I = 0; I < 2; I++)
      for (int i = 0; i < ROWS; i++)
        for (int c = 0; c < DEG; c++)
          response[I][i].c[c] = w.s[col_low(I)][i].c[c] + DIGIT * w.s[col_high(I)][i].c[c];
  }

  // Proves the system of the header on the prepared columns, and sets the retry byte.
  bool prove(Header& header, const Instance* const* children, Instance& x, Body& o,
             const Tamper& tamper = {}) {
    nonces = 0;
    for (restarts = 0; restarts < 256; restarts++) {
      header.retry = restarts;
      if (messages(header, children, x, o, tamper) && respond(x, o, tamper)) return true;
    }
    return false;
  }

  bool messages(const Header& header, const Instance* const* children, Instance& x, Body& o,
                const Tamper& tamper) {
    auto planes = [&](int v) { return o.cell + LAYOUT.value[v].cell; };
    auto send = [&](int v, const Poly& value) { return write_masked(planes(v), value, x.mask[v]); };
    bool ok = true;
    header.state(x.tok.state);
    x.tok.height = header.height(), x.tok.size = header.size();
    x.round0();
    for (int i = 0; i < COLS * RANK; i++) ok &= send(AT_U + i, u[i]);
    for (int f = 0; f < BLOCKS; f++) write_planes(planes(AT_H + f), 5, h[f].c);
    write_nonce(*planes(AT_NONCE1), 0);
    p[0] = p[1] = Poly{};
    if (!ok || !seal(0, x, o, tamper)) return false;

    x.round1();
    shortness_test(x, o);
    if (2 * o.group_norm2(TOPS) > ST && !tamper.skip_checks) return false;
    system.weigh(header, x, children);
    tabulate_lambda();
    K psi[96];
    first_polynomial(psi);
    for (int m = 0; m < PSI1_ELEMS; m++) ok &= send(AT_PSI1 + m, pack(psi + 32 * m));
    if (!ok || !seal(1, x, o, tamper)) return false;

    x.round2();
    second_polynomial(psi, x);
    for (int m = 0; m < PSI2_ELEMS; m++) ok &= send(AT_PSI2 + m, pack(psi + 32 * m));
    if (!ok || !seal(2, x, o, tamper)) return false;

    x.round3();
    for (int j = 0; j < COLS; j++) {
      ok &= send(AT_V + j, combine(x.g2, x1[j], N2));
      ok &= send(AT_VP + j, combine(x.theta_power, contracted[j], D2));
    }
    write_nonce(*planes(AT_NONCE4), 0);
    if (tamper.message) tamper.message(3, o, x);
    if (!ok || (check_cells(o) && !tamper.skip_checks)) return false;
    hash_cells(p_before_nonce, o.cell, LAYOUT.message_begin(3), CELLS - 1);
    for (int r = 0; r < RANK1; r++) p_before_nonce[r] += p[r];
    return true;
  }

  // Tries the last nonce until the response is short enough.
  bool respond(Instance& x, Body& o, const Tamper& tamper, u32 first = 0) {
    for (u32 nonce = first; nonce < 1 << 16; nonce++, nonces++) {
      write_nonce(o.cell[CELLS - 1], nonce);
      hash_cells(p, o.cell, CELLS - 1, CELLS);
      for (int r = 0; r < RANK1; r++) p[r] += p_before_nonce[r];
      if (!digest(x.tok.d[3], p) || (tamper.digest && !tamper.digest(3, p, x.tok.d[3]))) continue;
      if (!x.tok.d[3].fits()) continue;
      x.round4();
      Hat c[COLS];
      for (int j = 0; j < COLS; j++) c[j] = ntt(x.c[j]);
      for (int i = 0; i < ROWS; i++) {
        ProductSum s;
        const Hat *a[1] = {c}, *b[1] = {&hat[0][i]};
        accumulate<1, 1, 8>(&s, a, 1, b, ROWS, COLS);
        o.z[i] = s.to_int();
      }
      if (norm2(o.z, ROWS) <= BETA_TIGHT2 || tamper.skip_checks) return true;
    }
    return false;
  }

 private:
  bool seal(int i, Instance& x, Body& o, const Tamper& tamper) {
    if (tamper.message) tamper.message(i, o, x);
    Poly more[RANK1];
    hash_cells(more, o.cell, LAYOUT.message_begin(i), LAYOUT.message_end[i]);
    for (int r = 0; r < RANK1; r++) p[r] += more[r];
    return digest(x.tok.d[i], p) && (!tamper.digest || tamper.digest(i, p, x.tok.d[i])) && x.tok.d[i].fits();
  }

  static int pair_index(int a, int b) { return a * N1 - a * (a - 1) / 2 + b - a; }
  // sum_t s_(a,t) s_(b,t)* for all slices a <= b of a column
  void gram_matrix(int j) {
    for (int i = 0; i < ROWS; i++) flipped[i] = conj(hat[j][i]);
    for (int a = 0; a < N1; a += 3)
      for (int b = a; b < N1; b += 3) {
        ProductSum s[9];
        const Hat *left[3], *rightmost[3];
        for (int i = 0; i < 3; i++) left[i] = &hat[j][N2 * (a + i)], rightmost[i] = &flipped[N2 * (b + i)];
        accumulate<3, 3, 1>(s, left, 1, rightmost, 1, N2);
        for (int i = 0; i < 9; i++)
          if (a + i / 3 <= b + i % 3) gram[j][pair_index(a + i / 3, b + i % 3)] = s[i].to_int();
      }
  }
  // For bits, sum (2x - J)(2x - J)* = 4 sum x x* - 2 (t + t*) + rows J J*, with t = (sum x) J*.
  void norm_form(int f) {
    const Block& b = BLOCK[f];
    h[f] = IntPoly{};
    for (int a = b.slice; a < b.slice + b.slices; a++)
      for (int c = 0; c < DEG; c++) h[f].c[c] += gram[b.col][pair_index(a, a)].c[c];
    if (!b.bits) return;
    IntPoly sum{};
    for (int i = N2 * b.slice; i < N2 * (b.slice + b.slices); i++)
      for (int c = 0; c < DEG; c++) sum.c[c] += w.s[b.col][i].c[c];
    ProductSum s;
    s.add(ntt(sum), conj(ntt(all_ones())));
    IntPoly t = s.to_int();
    for (int c = 0; c < DEG; c++)
      h[f].c[c] = 4 * h[f].c[c] - 2 * (t.c[c] + (c ? -t.c[DEG - c] : t.c[0])) + N2 * b.slices * (DEG - 2 * c);
  }
  // False if the values do not fit in 12 bits.
  template <class T>
  bool spread_line(const T* rows) {
    V most = vzero();
    for (int i = 0; i < ROWS; i++) {
      V s[8];  // the part of the row at each power of Y
      for (int t = 0; t < 8; t++) s[t] = load_part(rows[i], t);
      for (int a = 0; a < 4; a++)
        for (int t = 0; t < 8; t++) {
          V x = s[t];
          if (a) x = t >= a ? s[t - a] : _mm512_sub_epi32(vzero(), s[t - a + 8]);
          if (a) x = t + a < 8 ? _mm512_add_epi32(x, s[t + a]) : _mm512_sub_epi32(x, s[t + a - 8]);
          most = _mm512_max_epi32(most, _mm512_abs_epi32(x));
          __m256i y = _mm512_cvtepi32_epi16(_mm512_add_epi32(x, _mm512_set1_epi32(OFFSET)));
          _mm_store_si128((__m128i*)spread[i / N2][i % N2][2 * t][a], _mm256_castsi256_si128(y));
          _mm_store_si128((__m128i*)spread[i / N2][i % N2][2 * t + 1][a], _mm256_extracti128_si256(y, 1));
        }
    }
    return _mm512_reduce_max_epi32(most) < OFFSET;
  }
  static V load_part(const Row& x, int t) {
    return _mm512_cvtepi16_epi32(_mm256_load_si256((const __m256i*)(x.c + 16 * t)));
  }
  static V load_part(const IntPoly& x, int t) { return _mm512_load_si512(x.c + 16 * t); }

  void interleave(int j) {
    const Row* s = w.s[j];
    i16 most = 0;
    for (int i = 0; i < ROWS; i++)
      for (i16 c : s[i].c) most = std::max<i16>(most, std::abs(c));
    bytes[j] = most < 128;
    for (int i = 0; i < ROWS && !bytes[j]; i += 2)
      for (int c = 0; c < DEG; c++)
        ((i16*)interleaved[j][i / 2])[2 * c] = s[i].c[c],
                                          ((i16*)interleaved[j][i / 2])[2 * c + 1] = s[i + 1].c[c];
    for (int i = 0; i < ROWS && bytes[j]; i += 4) {
      const Row *third = s + std::min(i + 2, ROWS - 1),
                *fourth = s + std::min(i + 3, ROWS - 1);  // past the end, b is 0
      for (int t = 0; t < 8; t++) {
        V x = _mm512_add_epi32(
            _mm512_add_epi32(load_part(s[i], t), _mm512_slli_epi32(load_part(s[i + 1], t), 8)),
            _mm512_add_epi32(_mm512_slli_epi32(load_part(*third, t), 16),
                             _mm512_slli_epi32(load_part(*fourth, t), 24)));
        _mm512_store_si512(interleaved[j][i / 4] + 64 * t,
                           _mm512_add_epi32(x, _mm512_set1_epi32(0x80808080)));
      }
    }
  }

  // y = Pi(s). The layer b is applied first, to coefficients, and its output is kept for the V'_j.
  void shortness_test(const Instance& x, Body& o) {
    static u32 pairs[ROWS / 2][D2 + 1], quads[QUADS][D2 + 1];  // coefficients of b in 16 and 8 bits
    i32 sign[D2], total[D2 + 1] = {};
    memset(pairs, 0, sizeof pairs), memset(quads, 0, sizeof quads);
    for (int t = 0; t < D2; t++) sign[t] = x.b.power_sign(t);
    for (int i = 0; i < ROWS; i++) {
      i32 bit[D2 + 2];
      for (int t = 0; t < D2; t += 8)
        for (int u = 0; u < 8; u++) bit[t + u] = x.b.raw[i][t / 8] >> u & 1;
      for (int t = 0, s = x.b.sign(i); t < D2; t++) {
        i32 k = bit[t] * s * sign[t];
        total[t] += k, pairs[i / 2][t] |= (u32)(k & 0xffff) << 16 * (i % 2),
            quads[i / 4][t] |= (u32)(k & 0xff) << 8 * (i % 4);
      }
    }
    for (int j = 0; j < COLS; j++)
      for (int t = 0; t < D2; t += 3) {
        V s[3][8];
        for (int a = 0; a < 3; a++)
          for (auto& v : s[a]) v = _mm512_set1_epi32(bytes[j] ? -128 * total[t + a] : 0);
        auto run = [&](auto* k, int count, auto step) {
          for (int i = 0; i < count; i++)
            for (int v = 0; v < 8; v++) {
              V y = _mm512_load_si512(interleaved[j][i] + 64 * v);
              for (int a = 0; a < 3; a++) s[a][v] = step(s[a][v], y, _mm512_set1_epi32(k[i][t + a]));
            }
        };
        if (bytes[j])
          run(quads, QUADS, [](V s, V y, V k) { return _mm512_dpbusd_epi32(s, y, k); });
        else
          run(pairs, ROWS / 2, [](V s, V y, V k) { return _mm512_dpwssd_epi32(s, y, k); });
        for (int a = 0; a < 3; a++)
          for (int v = 0; v < 8; v++) _mm512_store_si512(contracted[j][t + a].c + 16 * v, s[a][v]);
      }
    // entry[4 j + e1][c] is coordinate c of sum_(t, e0) Z^(t + e0) co_(e1, e0), padded with zeros.
    constexpr int PAD = 224, OUT = 384;
    static i32 entry[4 * COLS][4][PAD + OUT];
    memset(entry, 0, sizeof entry);
    for (int j = 0; j < COLS; j++)
      for (int t = 0; t < D2; t++) {
        V part[8], co[2][4];  // lane i of co[b][c] is coordinate c at X^i Y^b
        for (int u = 0; u < 8; u++) part[u] = load_part(contracted[j][t], u);
        solve_coordinates(
            co[0], co[1], part, [](V u, V v) { return _mm512_add_epi32(u, v); },
            [](V u, V v) { return _mm512_sub_epi32(u, v); }, vzero());
        for (int e1 = 0; e1 < 4; e1++)
          for (int c = 0; c < 4; c++) {
            __m256i* to = (__m256i*)&entry[4 * j + e1][c][PAD + t];
            __m256i half =
                e1 % 2 ? _mm512_extracti64x4_epi64(co[e1 / 2][c], 1) : _mm512_castsi512_si256(co[e1 / 2][c]);
            _mm256_storeu_si256(to, _mm256_add_epi32(_mm256_loadu_si256(to), half));
          }
      }
    alignas(64) i32 y[4][OUT];
    static u8 terms[4 * COLS][2][D1];
    int count[4 * COLS][2] = {};
    for (int i = 0; i < 4 * COLS; i++)
      for (int t = 0; t < D1; t++)
        if (int a = x.a.coefficient(i, t)) terms[i][a < 0][count[i][a < 0]++] = t;
    for (int c = 0; c < 4; c++)
      for (int at = 0; at < OUT; at += 128) {
        V s[2][8];
        for (int minus = 0; minus < 2; minus++) {
          for (auto& v : s[minus]) v = vzero();
          for (int i = 0; i < 4 * COLS; i++)
            for (int n = 0; n < count[i][minus]; n++) {
              int from = at - terms[i][minus][n];
              if (from <= -128 || from >= D2 + 7) continue;
              for (int v = 0; v < 8; v++)
                s[minus][v] =
                    _mm512_add_epi32(s[minus][v], _mm512_loadu_si512(&entry[i][c][PAD + from + 16 * v]));
            }
        }
        for (int v = 0; v < 8; v++)
          _mm512_store_si512(&y[c][at + 16 * v], _mm512_sub_epi32(s[0][v], s[1][v]));
      }
    for (int m = 0; m < Y_ELEMS; m++) {
      i64 co[32][4], packed[DEG];
      for (int e = 0; e < 32; e++)
        for (int c = 0; c < 4; c++) co[e][c] = y[c][32 * m + e];
      pack_coordinates<i64>(packed, co, iplus, iminus);
      write_planes(o.cell + LAYOUT.value[AT_Y + m].cell, 4, packed);
    }
  }

  // Lambda_j on the grid.
  void tabulate_lambda() {
    if (system.base()) memset(lambda, 0, sizeof lambda);
    for (int i = 0; i < N2; i++)  // the last slices of cells have unused rows
      lambda[line_of(col_second(0))][ROWS - 1 - i] = lambda[line_of(col_second(1))][ROWS - 1 - i] =
          lambda[line_of(COL_MIXED)][4 * N2 + i] = Poly{};
    for (int f = 0; f < BLOCKS; f++)
      if (const Block& b = BLOCK[f]; b.bits)
        for (int i = N2 * b.slice; i < N2 * (b.slice + b.slices); i++)
          lambda[line_of(b.col)][i] = system.bit_term[f];
    if (system.base()) return;
    for (int I = 0; I < 2; I++) {
      const Slot& s = system.slot[I];
      const Instance& c = *s.child;
      // k gamma is a sum of the four coordinates of k times gamma, t1 gamma, t2 gamma, t3 gamma.
      Spread spreads[3] = {Spread(s.at_point), Spread(s.at_theta), Spread(s.symbol)};
      const Poly* terms[12];
      for (int i = 0; i < 12; i++) terms[i] = &spreads[i / 4].t[i % 4];
      for (int i = 0; i < ROWS; i++) {
        K k[3] = {c.g1[i / N2] * c.g2[i % N2], c.b_theta[i], c.reader[SYMBOLS ? CELLS + i : 0]};
        lambda[I][i] = scale_sum(k[0].c, terms, 8 + 4 * SYMBOLS);
      }
      for (int i = 0; i < PLANES; i++)
        lambda[line_of(col_first(I))][COPY_ROW + i] = s.copy_weight * (1ULL << 5 * i);
      for (int i = 0; i < 4 * RANK2; i++) {
        const K* g = s.digest[i / RANK2][i % RANK2];
        digest_weight[I][i / RANK2][i % RANK2] = Factor(lift(g[0], g[1]));
      }
      for (int u = 0; u < 2; u++) lambda[line_of(COL_BITS)][slack_place(I, 5 * u).row] += s.slack[u];
    }
    // Each weight has 8 coefficients, so the parts of these sums stay below 2^46.
    for (int t = 0; t < BITROWS; t++)
      for (int d = 0; d < 8; d++) {
        Place at = bit_place(d / 4, d % 4, t);
        const Poly* preimage = &system.slot[d / 4].preimage[d % 4][t / 40];
        lambda[line_of(at.col)][at.row] += product(KEYS->a2_hat[t], digest_weight[d / 4][d % 4], RANK2, false,
                                                   preimage, q - (1ULL << t % 40));
      }
    Spread symbol[2] = {Spread(system.slot[0].symbol), Spread(system.slot[1].symbol)};
    for (int m = 0; m < CELLS; m++) {
      const Cell& cell = LAYOUT.cell[m];
      if (m + 2 < CELLS) prefetch(KEYS->a1_hat[m + 2], sizeof KEYS->a1_hat[0]);
      for (int I = 0; I < 2; I++) {
        const Slot& s = system.slot[I];
        Poly& out = lambda[line_of(cell.col(I))][cell.row[I]];
        out = product(KEYS->a1_hat[m], s.later[LAYOUT.value[cell.value].message], RANK1, true,
                      &s.value[cell.value], 1ULL << 5 * cell.plane);
        const Poly* terms[4] = {symbol[I].t, symbol[I].t + 1, symbol[I].t + 2, symbol[I].t + 3};
        if (SYMBOLS) out += scale_sum(s.child->reader[m].c, terms, 4);
      }
    }
    Factor g(conj(system.image_weight));
    for (int i = 0; i < PAYLOAD_ROWS; i++) lambda[line_of(COL_MIXED)][i] += product(KEYS->b_hat[i], g, true);
  }

  // m[a][b] = sum over columns and t of [s_(a,t), Lambda(b,t)] on the grid.
  void linear_matrix(K (*m)[NODES1]) {
    static V sum[N1][N1][4];
    V column_sum[N1];
    for (auto& v : column_sum) v = vzero();
    memset(sum, 0, sizeof sum);
    for (int l = 0; l < LINES; l++) {
      if (!(l < 2 ? spread_line(response[l]) : spread_line(w.s[l + 2]))) {
        for (int b = 0; b < N1; b++) {
          for (int t = 0; t < N2; t++) right[0][t] = Spread(lambda[l][N2 * b + t]);
          for (int a = 0; a < N1; a++) {
            PairSum s;
            for (int t = 0; t < N2; t++)
              if (l < 2)
                s.add(response[l][N2 * a + t], right[0][t]);
              else
                s.add(w.s[l + 2][N2 * a + t], right[0][t]);
            m[a][b] += s.value();
          }
        }
        continue;
      }
      for (int i = 0; i < ROWS; i++)
        for (int v = 0; v < VECS; v++)
          column_sum[i / N2] = vadd(column_sum[i / N2], load(lambda[l][i].c + 8 * v));
      // A product of 12 and 40 bits fits in the low half, and 8 * 26 * 16 of them fit in 64 bits.
      for (int b = 0; b < N1; b += 5)
        for (int a = 0; a < N1; a++) {
          V s[5][4];
          for (int y = 0; y < 5; y++)
            for (int i = 0; i < 4; i++) s[y][i] = sum[a][b + y][i];
          const uint16_t* left = spread[a][0][0][0];
          const u64* weights = lambda[l][N2 * b].c;
          for (int n = 0; n < N2 * VECS; n++) {
            V x[4];
            for (int i = 0; i < 4; i++)
              x[i] = _mm512_cvtepu16_epi64(_mm_load_si128((const __m128i*)(left + 32 * n + 8 * i)));
            for (int y = 0; y < 5; y++) {
              V t = load(weights + y * N2 * DEG + 8 * n);
              for (int i = 0; i < 4; i++) s[y][i] = mlo(s[y][i], x[i], t);
            }
          }
          for (int y = 0; y < 5; y++)
            for (int i = 0; i < 4; i++) sum[a][b + y][i] = s[y][i];
        }
    }
    for (int b = 0; b < N1; b++) {
      u64 offset = reduce(lane_sum(column_sum[b]) * OFFSET);
      for (int a = 0; a < N1; a++)
        for (int i = 0; i < 4; i++)
          m[a][b].c[i] =
              add(m[a][b].c[i], mul(sub(reduce(lane_sum(sum[a][b][i])), offset), i ? (q + 1) / 2 : 1));
    }
  }
  Poly recomposed(int col, int row) const {
    static const u64 scale[PLANES] = {1, 1 << 5, 1 << 10, 1 << 15, 1 << 20, 1 << 25, 1 << 30, 1ULL << 35};
    const Row* planes[PLANES];
    for (int i = 0; i < PLANES; i++) planes[i] = &w.s[col][row + i];
    return scale_sum(scale, planes, PLANES);
  }

  void first_polynomial(K* psi) {
    constexpr int PAIRS = Tables1::PAIRS;
    K k[N1 * NODES1 + 4 * PAIRS], (*m)[NODES1] = (K(*)[NODES1])k, *quadratic = k + N1 * NODES1;
    linear_matrix(m);
    Spread omega[BLOCKS];
    for (int f = 0; f < BLOCKS; f++) omega[f] = Spread(system.self->omega_block[f] * (BLOCK[f].bits ? 4 : 1));
    for (int i = 0; i < PAIRS; i++) {
      PairSum s[4];
      for (int f = 0; f < BLOCKS; f++)
        s[BLOCK[f].col == COL_MIXED ? f - PAYLOAD + 1 : 0].add(gram[BLOCK[f].col][i], omega[f]);
      for (int c = 0; c < 4; c++) quadratic[c * PAIRS + i] = s[c].value();
    }
    if (system.base()) return TABLES1->evaluate(psi, k);
    // The four extra points.
    for (int a = 0; a < N1; a++) {
      IntPoly sum{};
      for (int t = 0; t < N2; t++)
        for (int c = 0; c < DEG; c++) sum.c[c] += w.s[COL_MIXED][N2 * a + t].c[c];
      K ones = pair(sum, all_ones());
      for (int e = 0; e < 4; e++) m[a][N1 + e] += ones * system.ones_tau.c[e];
    }
    for (int I = 0; I < 2; I++) {
      Spread weight[4];
      for (int e = 0; e < 4; e++) {
        K tau[32];
        for (int l = 0; l < COPIES; l++) tau[l] = K(system.slot[I].tau[l].c[e]);
        weight[e] = Spread(dual_pack(tau));
      }
      for (int a = 0; a < N1; a++) {
        Poly x = recomposed(col_first(I), N2 * a + COPY_ROW);
        for (int e = 0; e < 4; e++) {
          PairSum s;
          s.add(x, weight[e]);
          m[a][N1 + e] += s.value();
        }
      }
    }
    TABLES1->evaluate(psi, k);
    // The gadget point, where omega vanishes at the nodes from k on.
    for (int I = 0; I < 2; I++) {
      Poly v[N1];
      const Poly *vs[N1], *omegas[COLS];
      for (int a = 0; a < N1; a++) v[a] = recomposed(col_first(I), N2 * a), vs[a] = v + a;
      for (int t = 0; t < COLS; t++) omegas[t] = system.slot[I].gadget + t;
      for (int x = 0; x < PSI1; x++) {
        if (x >= COLS && x < NODES1) continue;
        Poly at = x < COLS ? v[x] : scale_sum(TABLES1->g[x], vs, N1);
        psi[x] += pair(at, at * (x < COLS ? *omegas[x] : scale_sum(TABLES1->node[x], omegas, COLS)));
      }
    }
  }

  void second_polynomial(K* psi, const Instance& x) {
    constexpr int PAIRS = Tables2::PAIRS;
    static K k[N2 * NODES2 + 2 * PAIRS];
    std::fill(k, k + sizeof k / sizeof k[0], K());
    const Poly* left[COLS];
    const Spread* weights[COLS];
    K column[N2];
    for (int j = 0; j < COLS; j++)
      for (int t = 0; t < N2; t++) x1[j][t] = combine(x.g1, &w.s[j][t], N1, N2);
    // The linear part, with Lambda at r_1.
    auto at_extra = [&](const K& t) {
      K s;
      for (int a = 0; a < 4; a++) s += x.node1[N1 + a] * t.c[a];
      return s;
    };
    for (int l = 0; l < LINES; l++)
      for (int t = 0; t < N2; t++) line1[l][t] = combine(x.node1, &lambda[l][t], N1, N2);
    if (!system.base()) {
      Poly extra = at_extra(system.ones_tau) * all_ones();
      for (int t = 0; t < N2; t++) line1[line_of(COL_MIXED)][t] += extra;
      for (int I = 0; I < 2; I++) {
        K tau[32];
        for (int l = 0; l < COPIES; l++) tau[l] = at_extra(system.slot[I].tau[l]);
        extra = dual_pack(tau);
        for (int i = 0; i < PLANES; i++)
          line1[line_of(col_first(I))][COPY_ROW + i] += extra * (1ULL << 5 * i);
      }
    }
    for (int l = 0; l < LINES; l++)
      for (int t = 0; t < N2; t++) {
        right[l][t] = Spread(line1[l][t]);
        line1[l][t] = l < 2 ? x1[col_low(l)][t] + x1[col_high(l)][t] * DIGIT : x1[l + 2][t];
      }
    for (int b = 0; b < N2; b++) {
      for (int l = 0; l < LINES; l++) left[l] = line1[l], weights[l] = &right[l][b];
      pair_rows(column, left, weights, LINES, N2);
      for (int a = 0; a < N2; a++) k[NODES2 * a + b] = column[a];
    }
    // The quadratic part, on the grid and at the gadget point.
    auto quadratic = [&](K* out, const int* cols, const Poly* omega, int count) {
      for (int j = 0; j < count; j++) {
        Factor o(omega[j]);
        for (int t = 0; t < N2; t++) right[j][t] = Spread(product(widen(x1[cols[j]][t]), o));
        left[j] = x1[cols[j]];
      }
      for (int b = 0; b < N2; b++) {
        for (int j = 0; j < count; j++) weights[j] = &right[j][b];
        pair_rows(column, left, weights, count, b + 1);
        for (int a = 0; a <= b; a++) out[a * N2 - a * (a - 1) / 2 + b - a] = column[a];
      }
    };
    Poly omega[COLS] = {};
    for (int f = 0; f < BLOCKS; f++) {
      K share;
      for (int s = 0; s < BLOCK[f].slices; s++) share += x.node1[BLOCK[f].slice + s];
      omega[BLOCK[f].col] += (share * (BLOCK[f].bits ? 4 : 1)) * x.omega_block[f];
    }
    const int all[COLS] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}, gadget[2] = {col_first(0), col_first(1)};
    quadratic(k + N2 * NODES2, all, omega, COLS);
    if (!system.base()) {
      for (int I = 0; I < 2; I++) omega[I] = combine(x.node1, system.slot[I].gadget, COLS);
      quadratic(k + N2 * NODES2 + PAIRS, gadget, omega, 2);
    }
    TABLES2->evaluate(psi, k);
  }
};
