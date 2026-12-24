// Keys, tokens, headers, instances, and the system that a header defines (Sections E to G).
#pragma once
#include <cassert>
#include <memory>

#include "oracle.h"

// ---- The key ----

// Row r of A_2 maps bit planes b to the part in Z_q[Y] of sum_t b_t conj(a2[t][r]). This is a
// uniform matrix over Z_q[Y], with 16 of its entries gathered in each element of R_q.
// B is the matrix of the sample application.
struct Key : HugePages {
  // The NTT of A, in the order in which commit() reads it: slice, group of three ranks, vector,
  // row of the slice, and the two halves for each rank.
  alignas(64) u64 a[N1][2][VECS][N2][6][8];
  Wide a1_hat[CELLS][RANK1], a2_hat[BITROWS][RANK2], b_hat[PAYLOAD_ROWS];
  Poly a1[RANK1][CELLS], a2[RANK2][BITROWS], b[PAYLOAD_ROWS];
  Key() {
    Query g(KEY, "", 0);
    std::vector<Poly> row(ROWS);
    for (int r = 0; r < RANK; r++) {
      g.polys(r, row.data(), ROWS);
      for (int i = 0; i < ROWS; i++) {
        Wide w = widen(row[i]);
        for (int v = 0; v < VECS; v++) {
          auto& to = a[i / N2][r / 3][v][i % N2];
          memcpy(to[2 * (r % 3)], w.lo.c + 8 * v, 64), memcpy(to[2 * (r % 3) + 1], w.hi.c + 8 * v, 64);
        }
      }
    }
    g.polys(RANK, a1[0], RANK1 * CELLS), g.polys(RANK + 1, a2[0], RANK2 * BITROWS),
        g.polys(RANK + 2, b, PAYLOAD_ROWS);
    for (int i = 0; i < CELLS; i++) {
      u64 mass = 0;  // sum of the sizes of all halves, which bounds sum_r conj(a1[r][i]) gamma_r
      for (int r = 0; r < RANK1; r++) {
        a1_hat[i][r] = widen(a1[r][i]);
        for (u64 x : a1[r][i].c) {
          i64 c = centered(x), hi = (c + (1 << 19)) >> 20;
          mass += std::abs(hi) + std::abs(c - hi * (1 << 20));
        }
      }
      assert(mass * ((1 << 19) + 1) < P48 / 2);
    }
    for (int t = 0; t < BITROWS; t++)
      for (int r = 0; r < RANK2; r++) a2_hat[t][r] = widen(a2[r][t]);
    for (int t = 0; t < PAYLOAD_ROWS; t++) b_hat[t] = widen(b[t]);
  }
};
inline const std::unique_ptr<Key> KEYS(new Key);

// ---- Tokens and headers ----

struct Digest {
  u64 c[RANK2][8];  // coefficients of Y^0, ..., Y^7
  bool operator==(const Digest& o) const { return !memcmp(c, o.c, sizeof c); }
  bool fits() const {  // in 360 bytes
    for (auto& row : c)
      for (u64 x : row)
        if (x >> 40) return false;
    return true;
  }
  Poly element(int r) const {
    Poly x{};
    for (int t = 0; t < 8; t++) x.c[16 * t] = c[r][t];
    return x;
  }
};
// The wt_j depend only on rho_1 and on whether the node is the base, so one bit stands for them.
struct Coefficients {
  Poly lambda[COLS], omega[COLS];
  K kappa0;
  u64 kappa_ct[4];
  u8 base;
};
struct Token {
  u8 state[32];
  Digest d[4];
  Coefficients pub;
  i32 height;
  u64 size;
  Poly symbol;
  bool cut = false;  // not part of the token; read only by the second weakened form
  void write(Writer& w, bool with_coefficients = true) const {
    w.bytes(state, 32);
    w.residues(d[0].c[0], 4 * 8 * RANK2);
    if (with_coefficients) {
      w.residues(pub.lambda[0].c, COLS * DEG);
      for (auto& x : pub.omega) w.residues(x.c, 64);
      w.residues(pub.kappa0.c, 4), w.residues(pub.kappa_ct, 4);
    }
    w.bytes(&pub.base, 1), w.bytes(&height, 4), w.bytes(&size, 8);
    if (SYMBOLS) w.residues(symbol.c, DEG);
  }
};
// The sample application: the payload s has B s = image, and its slice 0 has this many ones.
struct Input {
  Poly image;
  u32 ones;
};
enum Identifier : u8 { BASE_ID, PREIMAGE_ID };
struct Header {
  Identifier id;
  Input x;
  u8 retry;
  Token tok[2];
  i32 height() const { return id == BASE_ID ? -1 : 1 + std::max(tok[0].height, tok[1].height); }
  u64 size() const { return id == BASE_ID ? 1 : 2 + tok[0].size + tok[1].size; }
  void state(u8* out) const {
    Writer w;
    w.out.reserve(26000);
    w.bytes(&id, 1), w.bytes(&retry, 1);
    if (id != BASE_ID) {
#ifndef WEAK_NO_INPUT
      w.residues(x.image.c, DEG), w.bytes(&x.ones, 4);
#endif
      for (auto& t : tok) {
#ifdef WEAK_CUT_TOKEN
        t.write(w, !t.cut);
#else
        t.write(w);
#endif
      }
    }
    w.finish();
    Query(HEADER, w.out.data(), w.out.size()).read(0, 0, out, 32);
  }
};

// ---- Instances ----

// A token with its challenges, and what the check derives from them.
struct Instance {
  Token tok;
  Poly mask[VALUES];
  Layer<4 * COLS, D1> a;
  Layer<ROWS, D2> b;
  Poly omega_block[BLOCKS], gamma_a[2][RANK];
  K r1, r2, theta, theta_power[OUTPUTS];
  Row c[COLS];
  K reader[SYMBOLS ? ELL : 1];  // the vector a of the symbol: cells first, then the response
  K node1[NODES1], node2[NODES2], g1[N1], g2[N2];  // Lagrange bases and g_1, g_2 at r_1, r_2
  K b_theta[ROWS];
  Poly a_hat[COLS];

  Query query(int i) const {
    Writer w;
    w.bytes(tok.state, 32), w.residues(tok.d[0].c[0], i * 8 * RANK2);
    return Query(Type(RHO0 + i), w.out.data(), w.out.size());
  }
  void round0() { query(0).polys(0, mask + AT_U, COLS * RANK); }
  void round1() {
    Query g = query(1);
    a.draw(g, 0), b.draw(g, 1), g.fixed_polys(2, omega_block, BLOCKS);
    g.polys(3, gamma_a[0], 2 * RANK), g.polys(4, mask + AT_PSI1, PSI1_ELEMS);
  }
  void round2() {
    Query g = query(2);
    g.scalars(0, &r1, 1), g.polys(1, mask + AT_PSI2, PSI2_ELEMS);
    lagrange<NODES1>(node1, r1);
    for (int t = 0; t < N1; t++) g1[t] = node1[t];
    for (int t = N1; t < NODES1; t++) g1[0] += node1[t];
  }
  void round3() {
    Query g = query(3);
    g.scalars(0, &r2, 1), g.scalars(1, &theta, 1), g.polys(2, mask + AT_V, 2 * COLS);
    lagrange<NODES2>(node2, r2);
    for (int t = 0; t < N2; t++) g2[t] = t < PLANES ? node2[t] + node2[N2] * (1ULL << 5 * t) : node2[t];
    theta_power[0] = K(1), theta_power[1] = theta;
    for (int t = 2; t < OUTPUTS; t++) theta_power[t] = theta_power[t / 2] * theta_power[t - t / 2];
  }
  void round4() {
    Query g = query(4);
    for (int j = 0; j < COLS; j++) c[j] = g.fold_challenge(j);
    if (SYMBOLS) g.scalars(COLS, reader, ELL);
  }
  // The shortness test at theta, which the prover does not need for its own proof.
  void contract_test() {
    K at[4 * COLS], w[32];
    a.evaluate(at, theta_power), b.evaluate(b_theta, theta_power);
    for (int j = 0; j < COLS; j++) {
      for (int e = 0; e < 32; e++) w[e] = at[4 * j + e / 8] * theta_power[e % 8];
      a_hat[j] = dual_pack(w);
    }
  }
  void derive() { round0(), round1(), round2(), round3(), round4(), contract_test(); }
  // wt_j is this multiple of gamma_a[j / 2].
  u64 wt_factor(int j) const { return tok.pub.base || j >= 4 ? 0 : j % 2 ? DIGIT : 1; }
};

inline const Poly& all_ones() {  // J
  static Poly x;
  for (auto& c : x.c) c = 1;
  return x;
}
inline Poly slack_powers(int f) {  // w_f
  Poly x{};
  for (int u = 0; u < SLACK; u++) x.c[slack_offset(f) + u] = 1ULL << u;
  return x;
}

// ---- The clauses of a child slot, gathered by the weights of rho_1 ----

constexpr int COPIES = 4 + BLOCKS;  // coordinates of the copy in use, and clauses (F) of a slot
struct Slot {
  const Instance* child;
  // Independent weights. A uniform element of R_q weighs the 32 clauses of an equation over R_q,
  // and a pair in K the 2 clauses of an equation over Z_q[Y].
  Poly preimage[4][RANK1], at_point, at_theta, symbol;
  K digest[4][RANK2][2], test, sum1, sum2, last, copy[COPIES];
  // What they add up to.
  Poly value[VALUES];      // the weight of each ring element of the child's messages
  Poly copy_weight;        // the weight of cp
  Poly slack[2];           // the weights of the two rows of slack bits
  Poly gadget[COLS];       // gamma omega_t of clause (G)
  Factor later[4][RANK1];  // conjugate of the summed weights of p_i, ..., p_4
  K tau[COPIES];           // the powers of tau for the clauses (F)
  K kappa;

  void draw(const Query& g, u64 region) {
    g.polys(region, preimage[0], 4 * RANK1 + 2 + SYMBOLS);
    g.scalars(region + 1, digest[0][0], 4 * RANK2 * 2 + 4 + COPIES);
  }
  void gather(const Poly* gamma_a, const Poly& xi) {
    const Instance& x = *child;
    Hat c_conj[COLS];
    for (int j = 0; j < COLS; j++) c_conj[j] = conj(ntt(x.c[j]));
    // (O) and the first check of (S), on the U_j
    for (int r = 0; r < RANK; r++) {
      Wide g = widen(gamma_a[r]);
      for (int j = 0; j < COLS; j++) value[AT_U + RANK * j + r] = -product(g, c_conj[j]);
      for (int j = 0; j < 4; j++) value[AT_U + RANK * j + r] += (sum1 * x.wt_factor(j)) * x.gamma_a[j / 2][r];
    }
    // the first check of (S) and the copy, on the h_f and the slack bits
    slack[0] = slack[1] = Poly{};
    for (int f = 0; f < BLOCKS; f++) {
      value[AT_H + f] = -(sum1 * x.omega_block[f] + lift(copy[4 + f]));
      if (!BLOCK[f].bits) slack[slack_index(f) / 5] -= copy[4 + f] * slack_powers(f);
    }
    value[AT_NONCE1] = value[AT_NONCE4] = Poly{};
    // (P), on y
    Poly powers = dual_pack(x.theta_power);
    for (int m = 0; m < Y_ELEMS - 1; m++) value[AT_Y + m] = (test * x.theta_power[32 * m]) * powers;
    K w[96] = {test * x.theta_power[OUTPUTS - 1]};
    value[AT_Y + Y_ELEMS - 1] = dual_pack(w);
    // (S) and the copy, on psi_1 and psi_2
    lagrange<PSI1>(w, x.r1);
    for (int t = 0; t < PSI1; t++) w[t] = (t < N1 ? sum1 : t < NODES1 ? -copy[t - N1] : K()) - sum2 * w[t];
    for (int m = 0; m < PSI1_ELEMS; m++) value[AT_PSI1 + m] = dual_pack(w + 32 * m);
    lagrange<PSI2>(w, x.r2);
    for (int t = 0; t < PSI2; t++) w[t] = (t < NODES2 ? sum2 : K()) - last * w[t];
    for (int m = 0; m < PSI2_ELEMS; m++) value[AT_PSI2 + m] = dual_pack(w + 32 * m);
    // (G), (O) and (P), on the V_j and V'_j
    PairSum constant;
    Wide point = widen(at_point), contraction = widen(at_theta);
    for (int j = 0; j < COLS; j++) {
      gadget[j] = last * x.tok.pub.omega[j];
      Poly masked = gadget[j] * x.mask[AT_V + j];
      constant.add(x.mask[AT_V + j], Spread(masked));
      value[AT_V + j] = last * x.tok.pub.lambda[j] - masked - masked - product(point, c_conj[j]);
      value[AT_VP + j] = -(test * x.a_hat[j] + product(contraction, c_conj[j]));
    }
    std::fill(w, w + 32, K());
    std::copy(copy, copy + COPIES, w);
    copy_weight = dual_pack(w);
    for (int r = 0; r < RANK1; r++) {
      Poly sum{};
      for (int i = 3; i >= 0; i--) later[i][r] = Factor(conj(sum += preimage[i][r]));
    }
    // The right sides, with the masks moved over.
    for (int v = 0; v < VALUES; v++)
      if (LAYOUT.value[v].masked) constant.add(x.mask[v], Spread(value[v]));
    if (SYMBOLS) constant.add(xi, Spread(symbol));
    kappa = constant.value() + sum1 * x.tok.pub.kappa0;
    // [a + Y b, c + Y d] = a c + b d + t1 (a d + b c) / 2
    K half_t1, co[32];
    half_t1.c[1] = (q + 1) / 2;
    for (int i = 0; i < 4; i++)
      for (int r = 0; r < RANK2; r++) {
        unpack(co, x.tok.d[i].element(r));
        const K* g = digest[i][r];
        kappa += co[0] * g[0] + co[16] * g[1] + half_t1 * (co[0] * g[1] + co[16] * g[0]);
      }
  }
  u64 copy_target(int e) const { return e < 4 ? child->tok.pub.kappa_ct[e] : BLOCK[e - 4].bound2; }
};

// ---- The system of a header, under the challenges of a node ----

struct System {
  const Header* header;
  const Instance* self;
  Slot slot[2];
  Poly image_weight;
  K ones_tau;
  Poly bit_term[BLOCKS];  // -4 omega_f J on bit blocks
  bool base() const { return header->id == BASE_ID; }

  // Needs round 1 of the node, and the whole instances of its children.
  void weigh(const Header& h, const Instance& node, const Instance* const* children) {
    header = &h, self = &node;
    static const Hat ones = ntt(all_ones());
    for (int f = 0; f < BLOCKS; f++)
      if (BLOCK[f].bits) bit_term[f] = product(widen(node.omega_block[f]), ones) * (q - 4);
    if (base()) return;
    Query g = node.query(1);
    K tau, power(1);
    g.scalars(5, &tau, 1), g.polys(6, &image_weight, 1);
    for (int I = 0; I < 2; I++) {
      slot[I].child = children[I];
      slot[I].draw(g, 7 + 2 * I);
      slot[I].gather(node.gamma_a[I], h.tok[I].symbol);
      for (int e = 0; e < COPIES; e++) slot[I].tau[e] = power = power * tau;
    }
    ones_tau = power * tau;
  }

  void constants(Coefficients& pub) const {
    pub.base = base(), pub.kappa0 = K();
    for (int f = 0; f < BLOCKS; f++)  // - tr(omega J J*) for each row, where bit_term = -4 omega J
      if (BLOCK[f].bits) pub.kappa0 += pair(all_ones(), bit_term[f]) * mul(BLOCK[f].slices * N2, inverse(4));
    K ct;
    if (!base()) {
      pub.kappa0 += slot[0].kappa + slot[1].kappa + pair(header->x.image, image_weight);
      for (auto& s : slot)
        for (int e = 0; e < COPIES; e++) ct += s.tau[e] * s.copy_target(e);
      ct += ones_tau * header->x.ones;
    }
    memcpy(pub.kappa_ct, ct.c, sizeof ct.c);
  }

  // The public coefficients, without the tables of Lambda_j: each matrix is contracted with the
  // Lagrange weights first. Needs round 3 of the node.
  void coefficients(Coefficients& pub) const {
    const K *l1 = self->node1, *l2 = self->node2;
    constants(pub);
    K at[ROWS], grid2 = K(1) - l2[N2];
    for (int i = 0; i < ROWS; i++) at[i] = l1[i / N2] * l2[i % N2];
    for (int j = 0; j < COLS; j++) pub.lambda[j] = pub.omega[j] = Poly{};
    for (int f = 0; f < BLOCKS; f++) {
      K share;
      for (int s = 0; s < BLOCK[f].slices; s++) share += l1[BLOCK[f].slice + s];
      share = share * grid2;
      pub.omega[BLOCK[f].col] += (share * (BLOCK[f].bits ? 4 : 1)) * self->omega_block[f];
      if (BLOCK[f].bits) pub.lambda[BLOCK[f].col] += share * bit_term[f];
    }
    if (base()) return;
    contract_cells(pub, at), contract_bits(pub, at);
    auto at_extra = [&](const K& t) {  // sum_a L_(n1 + a)(r1) times coordinate a of t
      K s;
      for (int a = 0; a < 4; a++) s += l1[N1 + a] * t.c[a];
      return s;
    };
    K copy_grid, copy_extra;
    for (int i = 0; i < PLANES; i++) copy_extra += l2[COPY_ROW + i] * (1ULL << 5 * i);
    copy_grid = copy_extra * l1[0];
    for (int I = 0; I < 2; I++) {
      const Slot& s = slot[I];
      const Instance& x = *s.child;
      K k[3], u, v, w[32];
      for (int t = 0; t < N1; t++) u += l1[t] * x.g1[t];
      for (int t = 0; t < N2; t++) v += l2[t] * x.g2[t];
      k[0] = u * v;
      for (int i = 0; i < ROWS; i++) k[1] += at[i] * x.b_theta[i];
      if (SYMBOLS)
        for (int i = 0; i < ROWS; i++) k[2] += at[i] * x.reader[CELLS + i];
      pub.lambda[col_low(I)] = combine(k, &s.at_point, 2 + SYMBOLS);
      pub.lambda[col_high(I)] = pub.lambda[col_low(I)] * DIGIT;
      for (int e = 0; e < COPIES; e++) w[e] = at_extra(s.tau[e]);
      pub.lambda[col_first(I)] += copy_grid * s.copy_weight + copy_extra * dual_pack(w);
      for (int t = 0; t < COLS; t++) w[t] = l1[t] * l2[N2];
      pub.omega[col_first(I)] += combine(w, s.gadget, COLS);
    }
    pub.lambda[COL_MIXED] += conj(combine(at, KEYS->b, PAYLOAD_ROWS)) * image_weight;
    pub.lambda[COL_MIXED] += (at_extra(ones_tau) * grid2) * all_ones();
  }

 private:
  void contract_cells(Coefficients& pub, const K* at) const {
    // Parts 0, 1, 2 are the cells in the first column, the second column and the top planes.
    // The first two have the same rows in both slots.
    auto part_of = [](const Cell& c) { return c.group == FIRST ? 0 : c.group == TOPS ? 2 : 1; };
    for (int i = 0; i < 4; i++)
      for (int part = 0; part < 3; part++) {
        Wide contracted[RANK1];
        for (int I = 0; I < 2; I++) {
          K k[ROWS];
          int index[ROWS], n = 0, col = 0;
          for (int m = LAYOUT.message_begin(i); m < LAYOUT.message_end[i]; m++)
            if (const Cell& c = LAYOUT.cell[m]; part_of(c) == part)
              k[n] = at[c.row[I]], index[n++] = m, col = c.col(I);
          for (int r = 0; r < RANK1 && n; r++) {
            if (I == 0 || part == 2) {
              const Poly* a[ROWS];
              for (int u = 0; u < n; u++) a[u] = &KEYS->a1[r][index[u]];
              contracted[r] = widen(combine(k, a, n));
            }
            pub.lambda[col] += product(contracted[r], slot[I].later[i][r], true);
          }
        }
      }
    for (int I = 0; I < 2; I++) {
      K k[3][VALUES + 1];
      for (int m = 0; m < CELLS; m++) {
        const Cell& c = LAYOUT.cell[m];
        k[part_of(c)][c.value] += at[c.row[I]] * (1ULL << 5 * c.plane);
        if (SYMBOLS) k[part_of(c)][VALUES] += at[c.row[I]] * slot[I].child->reader[m];
      }
      for (int part = 0; part < 3; part++) {
        const Poly* w[VALUES + 1];
        int n = 0;
        for (int v = 0; v < VALUES + SYMBOLS; v++)
          if (k[part][v] != K())
            k[part][n] = k[part][v], w[n++] = v < VALUES ? &slot[I].value[v] : &slot[I].symbol;
        pub.lambda[part == 0   ? col_first(I)
                   : part == 1 ? col_second(I)
                               : COL_MIXED] += combine(k[part], w, n);
      }
    }
  }
  void contract_bits(Coefficients& pub, const K* at) const {
    // Terms 0 to 2 are whole slices of A_2, contracted with the weights at r_2, and terms 3 and 4
    // are its last two columns.
    constexpr int TERMS = 5 * RANK2;
    Poly term[TERMS];
    K k[2][2][TERMS], planes[2][8 * RANK1];
    const Poly* preimage[8 * RANK1];
    for (int r = 0; r < RANK2; r++) {
      for (int s = 0; s < 3; s++) term[5 * r + s] = combine(self->node2, KEYS->a2[r] + N2 * s, N2);
      for (int u = 0; u < 2; u++) term[5 * r + 3 + u] = KEYS->a2[r][3 * N2 + u];
    }
    for (int I = 0; I < 2; I++) {
      for (int i = 0; i < 4; i++) {
        for (int s = 0; s < 5; s++) {
          Place p = bit_place(I, i, s < 3 ? N2 * s : 3 * N2 + s - 3);
          K w = s < 3 ? self->node1[p.row / N2] : at[p.row];
          for (int r = 0; r < RANK2; r++)
            for (int b = 0; b < 2; b++) k[p.col - COL_MIXED][b][5 * r + s] += w * slot[I].digest[i][r][b];
        }
        for (int t = 0; t < BITROWS; t++) {
          Place p = bit_place(I, i, t);
          planes[p.col - COL_MIXED][8 * I + 2 * i + t / 40] -= at[p.row] * (1ULL << t % 40);
        }
        for (int r = 0; r < RANK1; r++) preimage[8 * I + 2 * i + r] = &slot[I].preimage[i][r];
      }
      for (int u = 0; u < 2; u++) pub.lambda[COL_BITS] += at[slack_place(I, 5 * u).row] * slot[I].slack[u];
    }
    for (int j = 0; j < 2; j++)
      pub.lambda[COL_MIXED + j] += combine(k[j][0], term, TERMS) + shift(combine(k[j][1], term, TERMS), 16) +
                                   combine(planes[j], preimage, 8 * RANK1);
  }
};
