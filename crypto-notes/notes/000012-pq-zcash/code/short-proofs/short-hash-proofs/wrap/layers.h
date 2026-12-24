// layers.h: the six layers of Lemma C1. A call has three forward segments, from In, w1 and w2, and two backward
// ones, from w1 and w2. All vectors come in lanes of 64 positions.
//   gates of layer d     forward segment s: 25 s + l, its state after d rounds
//                        backward segment t, odd d: 75 + 55 t + 11 y + k, for row y the bits b_0..b_4 and the products
//                        b0b1, b0b2, b0b4, b1b2, b1b3, b2b3; even d: 75 + 25 t + l, the inverse of chi
//   operands of layer d  forward: 25 s + l, the input of chi; backward, odd d: 75 + 25 t + l, the bits b; even d:
//                        75 + 30 t + 6 y + k, the forms s, r_0..r_4 with chi^-1(b)_i = s r_i + o_i
#pragma once
#include <array>
#include "keccak.h"

namespace wrap {
struct InverseChi { // forms in the eleven wires of a row, as masks
  int s = 1 << 1 | 1 << 5 | 1 << 3 | 1 << 10 | 1 << 4;
  int r[5] = {1 << 1 | 1 << 3 | 1 << 9, 1 << 6, 1 << 3, 1 << 2 | 1 << 8, 1 << 0}, o[5];
  static constexpr int pair[6][2] = {{0, 1}, {0, 2}, {0, 4}, {1, 2}, {1, 3}, {2, 3}};
  InverseChi() { // o_i from the truth table
    int wires[32], inverse[32];
    for (int b = 0; b < 32; b++) {
      int a = 0;
      for (int i = 0; i < 5; i++) a |= ((b >> i ^ (~b >> (i + 1) % 5 & b >> (i + 2) % 5)) & 1) << i;
      inverse[a] = b, wires[b] = b;
      for (int k = 0; k < 6; k++) wires[b] |= (b >> pair[k][0] & b >> pair[k][1] & 1) << (5 + k);
    }
    for (int i = 0; i < 5; i++)
      for (o[i] = 0;; o[i]++) {
        if (o[i] == 2048) abort();
        int b = 0;
        auto at = [&](int m) { return __builtin_parity(m & wires[b]); };
        while (b < 32 && (at(s) & at(r[i]) ^ at(o[i])) == (inverse[b] >> i & 1)) b++;
        if (b == 32) break;
      }
  }
};
inline const InverseChi &inverse_chi() {
  static InverseChi t;
  return t;
}
static inline int forward_round(int s, int d) { return 9 * s + d - 1; }
static inline int backward_round(int t, int d) { return 9 * t + 8 - (d - 1) / 2; }

struct Gates { // <U, gates> = sum over left factors a of (operand left[a]) * sum U[gate] (operand), + linear terms
  struct Right {
    int operand, gate;
  };
  int operands, gates;
  vector<int> left;
  vector<vector<Right>> right;
  explicit Gates(int odd) : operands(odd ? 125 : 135), gates(odd ? 185 : 125) {
    auto add = [&](int a, vector<Right> r) { left.push_back(a), right.push_back(r); };
    for (int y = 0; y < 75; y += 5) { // gate i has the product b_{i+1} b_{i+2}
      add(y, {{y + 4, y + 3}, {y + 1, y + 4}});
      add(y + 2, {{y + 1, y}, {y + 3, y + 1}});
      add(y + 4, {{y + 3, y + 2}});
    }
    for (int y = 0; y < 10; y++)
      if (int b = 75 + 5 * y, u = 75 + 11 * y + 5; odd) {
        add(b, {{b + 1, u}, {b + 2, u + 1}, {b + 4, u + 2}});
        add(b + 1, {{b + 2, u + 3}, {b + 3, u + 4}});
        add(b + 2, {{b + 3, u + 5}});
      } else {
        int s = 75 + 6 * y;
        add(s, {{s + 1, b}, {s + 2, b + 1}, {s + 3, b + 2}, {s + 4, b + 3}, {s + 5, b + 4}});
      }
  }
};
inline const Gates &gates_of(int d) {
  static Gates g[2] = {Gates(0), Gates(1)};
  return g[d & 1];
}

// All wires of one call, from row = (In, w1, w2): op[d] and gate[d] for d = 1..6. Gates leave out the round constant
// of their own layer. For an absent call, constants is false.
struct Trace {
  u64 op[7][135], gate[7][185];
  void run(const u64 *row, bool constants) {
    auto &ic = inverse_chi();
    for (int s = 0; s < 3; s++) {
      u64 a[25];
      memcpy(a, row + 25 * s, 200);
      for (int d = 1; d <= 6; d++) {
        linear(a, op[d] + 25 * s), chi(op[d] + 25 * s, a), memcpy(gate[d] + 25 * s, a, 200);
        if (constants) a[0] ^= RC[forward_round(s, d)];
      }
    }
    for (int t = 0; t < 2; t++)
      for (int d = 1; d <= 6; d += 2) {
        u64 *b = op[d] + 75 + 25 * t;
        if (d == 1)
          memcpy(b, row + 25 * (t + 1), 200);
        else
          linear_inv(gate[d - 1] + 75 + 25 * t, b);
        if (constants) b[0] ^= RC[backward_round(t, d)];
        for (int y = 0; y < 5; y++) {
          u64 *w = gate[d] + 75 + 55 * t + 11 * y, *f = op[d + 1] + 75 + 30 * t + 6 * y;
          memcpy(w, b + 5 * y, 40);
          for (int k = 0; k < 6; k++) w[5 + k] = w[ic.pair[k][0]] & w[ic.pair[k][1]];
          auto form = [&](int m) {
            u64 v = 0;
            for (int k = 0; k < 11; k++) v ^= w[k] & -u64(m >> k & 1);
            return v;
          };
          f[0] = form(ic.s);
          for (int i = 0; i < 5; i++)
            f[1 + i] = form(ic.r[i]), gate[d + 1][75 + 25 * t + 5 * y + i] = (f[0] & f[1 + i]) ^ form(ic.o[i]);
        }
      }
  }
};

// The linear parts of layer d on vectors over T. below holds the gates of layer d - 1, or (In, w1, w2) for d = 1.
// push: operands(below) and the gates' linear terms lin(below), without round constants.
template <class T, class S> void push_layer(int d, const T *below, T *op, T *lin, S share) {
  auto &ic = inverse_chi();
  for (int s = 0; s < 3; s++) {
    T *b = op + 1600 * s;
    linear_generic(below + 1600 * s, b, false, false, share);
    for (int i = 0; i < 1600; i++) lin[1600 * s + i] = b[i] ^ b[i / 320 * 320 + (i + 128) % 320];
  }
  for (int t = 0; t < 2; t++)
    if (d & 1) {
      T *b = op + 4800 + 1600 * t;
      if (d == 1)
        std::copy(below + 1600 * (t + 1), below + 1600 * (t + 2), b);
      else
        linear_generic(below + 4800 + 1600 * t, b, true, false, share);
      for (int i = 0; i < 3520; i++) lin[4800 + 3520 * t + i] = i % 704 < 320 ? b[i / 704 * 320 + i % 704] : T();
    } else
      for (int y = 5 * t; y < 5 * t + 5; y++)
        for (int z = 0; z < 64; z++) {
          auto form = [&](int m) {
            T v = T();
            for (int k = 0; k < 11; k++)
              if (m >> k & 1) v = v ^ below[4800 + 704 * y + 64 * k + z];
            return v;
          };
          share(op[4800 + 384 * y + z] = form(ic.s));
          for (int i = 0; i < 5; i++)
            share(op[4800 + 384 * y + 64 * (i + 1) + z] = form(ic.r[i])), lin[4800 + 320 * y + 64 * i + z] = form(ic.o[i]);
        }
}
// pull: the transpose. op holds weights on operands (and is changed), U those on the gates.
template <class T, class S> void pull_layer(int d, T *op, const T *U, T *below, S share) {
  auto &ic = inverse_chi();
  for (int s = 0; s < 3; s++) {
    for (int l = 25 * s; l < 25 * s + 25; l++) add_lane(op + 64 * l, U + 64 * l), add_lane(op + 64 * l, U + 64 * (l / 5 * 5 + (l + 3) % 5));
    linear_generic(op + 1600 * s, below + 1600 * s, false, true, share);
  }
  for (int t = 0; t < 2; t++)
    if (d & 1) {
      T *b = op + 4800 + 1600 * t;
      for (int l = 0; l < 25; l++) add_lane(b + 64 * l, U + 4800 + 3520 * t + l / 5 * 704 + l % 5 * 64);
      for (int i = 0; i < 1600; i++) share(b[i]);
      if (d > 1) linear_generic(b, below + 4800 + 1600 * t, true, true, share);
      for (int l = 0; l < 25 && d == 1; l++) add_lane(below + 1600 * (t + 1) + 64 * l, b + 64 * l);
    } else
      for (int y = 5 * t; y < 5 * t + 5; y++) {
        T *f = op + 4800 + 384 * y, *o = below + 4800 + 704 * y;
        for (int i = 0; i < 384; i++) share(f[i]);
        std::fill(o, o + 704, T());
        for (int k = 0; k < 11; k++) {
          if (ic.s >> k & 1) add_lane(o + 64 * k, f);
          for (int i = 0; i < 5; i++) {
            if (ic.r[i] >> k & 1) add_lane(o + 64 * k, f + 64 * (i + 1));
            if (ic.o[i] >> k & 1) add_lane(o + 64 * k, U + 4800 + 320 * y + 64 * i);
          }
        }
        for (int i = 0; i < 704; i++) share(o[i]);
      }
}
} // namespace wrap
