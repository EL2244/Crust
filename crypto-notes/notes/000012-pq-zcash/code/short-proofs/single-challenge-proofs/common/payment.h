// The demonstration statement: the 74 BLAKE3 calls of a payment with two spends and two outputs.
// Call j hashes a 64-byte message (lo, hi) with BLAKE3 and reads output block "type", which separates the uses.
//   a spend:   nf = H(nk, rho) public;  pk = H(nk, 0);  in = H(pk, rho);  cm = H(in, value);
//              32 path steps H(cur, sibling) or H(sibling, cur), the last of which gives the public root
//   an output: cm' = H(lo, hi) public
#pragma once
#include <array>
#include "keccak.h"
constexpr int CALLS = 74, DEPTH = 32, SPEND = DEPTH + 4, PUBS = 6;
enum Role { NF, PK, IN, CM, PATH, OUT };
static inline Role role(int j) { return j >= 2 * SPEND ? OUT : j % SPEND < 4 ? Role(j % SPEND) : PATH; }
static inline int pub_index(int j) {  // which public value call j must output, or -1
  return role(j) == OUT ? 4 + j - 2 * SPEND : role(j) == NF ? 2 * (j / SPEND) : j % SPEND == SPEND - 1 ? 2 * (j / SPEND) + 1 : -1;
}
static inline bool chained(int j) { return role(j) != OUT && role(j) != NF && pub_index(j) < 0; }  // output feeds call j + 1

typedef std::array<u32, 8> Word8;
struct Statement { Word8 pub[PUBS]; };
struct Witness { u32 m[CALLS][16]; u8 dir[CALLS]; };  // dir = 1: the running value is the right half

constexpr u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};

// One compression over any word type. X supplies constants, sums, and exclusive ors with a right rotation.
template <class X, class W> static void compress(X& x, const W* m, const W& counter, W* out) {
  constexpr int G[8][4] = {{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15}, {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}};
  constexpr int PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
  W v[16]; int s[16], t[16];
  for (int i = 0; i < 12; i++) v[i] = x.constant(IV[i % 8]);
  v[12] = counter; v[13] = x.constant(0); v[14] = x.constant(64); v[15] = x.constant(11);
  for (int i = 0; i < 16; i++) s[i] = i;
  for (int r = 0; r < 7; r++) {
    for (int g = 0; g < 8; g++) {
      W &a = v[G[g][0]], &b = v[G[g][1]], &c = v[G[g][2]], &d = v[G[g][3]];
      for (int h = 0; h < 2; h++) {
        a = x.add3(a, b, m[s[2 * g + h]]); d = x.xor_rot(d, a, h ? 8 : 16);
        c = x.add2(c, d); b = x.xor_rot(b, c, h ? 7 : 12);
      }
    }
    for (int i = 0; i < 16; i++) t[i] = s[PERM[i]];
    memcpy(s, t, sizeof s);
  }
  for (int i = 0; i < 8; i++) out[i] = x.last(v[i], v[i + 8], i);
}

struct Plain {
  u32 constant(u32 c) { return c; }
  u32 add3(u32 a, u32 b, u32 c) { return a + b + c; }
  u32 add2(u32 a, u32 b) { return a + b; }
  u32 xor_rot(u32 a, u32 b, int n) { a ^= b; return a >> n | a << (32 - n); }
  u32 last(u32 a, u32 b, int) { return a ^ b; }
};
static Word8 hash_call(const u32* m, int j) { Plain p; Word8 o; compress(p, m, u32(role(j)), o.data()); return o; }

static void sample_payment(Stream& g, Statement& st, Witness& w) {
  Word8 cur{};
  for (int j = 0; j < CALLS; j++) {
    u32* m = w.m[j];
    for (int i = 0; i < 16; i++) m[i] = g.take(32);
    w.dir[j] = role(j) == PATH ? g.take(1) : 0;
    if (role(j) == PK) memcpy(m, w.m[j - 1], 32), memset(m + 8, 0, 32);
    if (role(j) == IN) memcpy(m + 8, w.m[j - 2] + 8, 32);
    if (j && chained(j - 1)) memcpy(m + 8 * w.dir[j], cur.data(), 32);
    cur = hash_call(m, j);
    if (pub_index(j) >= 0) st.pub[pub_index(j)] = cur;
  }
}
