// BLAKE3 compressions as bit lanes of four columns: call u uses rows 32u to 32u+31.
#pragma once
#include "base.h"
const int NCALLS = 32, CARRY_LANES = 11, MSG_LANE = 11;
const u32 B3_IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
const int B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
const int B3_G[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                        {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
static inline u32 ror32(u32 x, int n) {
  n &= 31;
  return n ? x >> n | x << (32 - n) : x;
}

struct HashLayout {
  // sum of sign * word(lane) + 2^32 * carries = constant (for even and for odd calls)
  struct Equation {
    vector<std::pair<int, int>> lanes;
    int carry, ncarry;
    u32 even, odd;
  };
  // lane a is tested as bits; if b >= 0, lane c is the XOR of a and b
  struct Test {
    int a, b, c;
    bool first_b;
  };
  vector<Equation> eqs;
  vector<Test> tests;
  int offset[512], lanes = 0, out_lane = 0;
};
static HashLayout HL_;

// With cols = null this records the layout; otherwise it writes the trace of call u.
static void hash_trace(i16* const* cols, int u, const u32* cv, const u32* msg, u32 flags, u32* out) {
  bool plan = !cols;
  int next = CARRY_LANES, carry = 0, lane[16], mlane[16], off[16] = {0};
  u32 v[16], m[16];
  auto put = [&](u32 w, int at, int read_at) {
    if (plan) HL_.offset[next] = read_at & 31;
    else {
      w = ror32(w, 32 - (at & 31));
      i16* p = cols[next / D] + 32 * u * D + next % D;
      for (int i = 0; i < 32; i++) p[i * D] = w >> i & 1;
    }
    return next++;
  };
  auto test = [&](int a, int b = -1, int c = -1) {
    if (plan) HL_.tests.push_back({a, b, c, false});
  };
  memcpy(v, cv, 32), memcpy(v + 8, B3_IV, 16), memcpy(m, msg, 64);
  v[12] = v[13] = 0, v[14] = 64, v[15] = flags;
  for (int i = 0; i < CARRY_LANES; i++) test(i);
  for (int i = 0; i < 16; i++) test(mlane[i] = put(m[i], 0, 0));
  for (int i = 0; i < 16; i++) {
    if (i / 4 == 2) {
      lane[i] = -1;
      continue;
    }  // these four words are constants
    test(lane[i] = put(v[i], 0, 0));
    if (plan)
      HL_.eqs.push_back({{{lane[i], 1}},
                         0,
                         0,
                         i < 8     ? B3_IV[i]
                         : i == 14 ? 64u
                                   : i == 15,
                         i < 8     ? 0u
                         : i == 14 ? 64u
                         : i == 15 ? 10u
                                   : 0u});
  }
  auto step = [&](int a, int b, int mi, int d, int n) {
    u64 s = (u64)v[a] + v[b] + (mi < 0 ? 0 : m[mi]);
    int nc = mi < 0 ? 1 : 2, x = put(s, off[d], off[d]);
    if (plan) {
      vector<std::pair<int, int>> t = {{x, 1}, {lane[b], -1}};
      if (mi >= 0) t.push_back({mlane[mi], -1});
      if (lane[a] >= 0) t.push_back({lane[a], -1});
      u32 k = lane[a] < 0 ? B3_IV[a - 8] : 0;
      HL_.eqs.push_back({t, carry, nc, k, k});
    } else
      for (int j = 0; j < nc; j++)
        cols[0][(32 * u + (carry + j) % 32) * D + (carry + j) / 32] = s >> (32 + j) & 1;
    carry += nc, v[a] = s, lane[a] = x, off[a] = off[d];
    int y = put(v[d] ^ v[a], off[d], off[d] + n);
    test(x, lane[d], y);
    v[d] = ror32(v[d] ^ v[a], n), lane[d] = y, off[d] += n;
  };
  for (int r = 0; r < 7; r++) {
    for (int g = 0; g < 8; g++) {
      const int* I = B3_G[g];
      step(I[0], I[1], 2 * g, I[3], 16), step(I[2], I[3], -1, I[1], 12);
      step(I[0], I[1], 2 * g + 1, I[3], 8), step(I[2], I[3], -1, I[1], 7);
    }
    u32 t[16];
    int tl[16];
    for (int i = 0; i < 16; i++) t[i] = m[B3_PERM[i]], tl[i] = mlane[B3_PERM[i]];
    memcpy(m, t, 64), memcpy(mlane, tl, 64);
  }
  int out_lane = next;
  for (int i = 0; i < 8; i++) test(put(out[i] = v[i] ^ v[i + 8], off[i], off[i]));
  for (int i = 0; i < 8; i++) {
    int x = put(v[i + 8], off[i], off[i]);
    if (plan) HL_.eqs.push_back({{{x, 1}, {lane[i + 8], -1}}, 0, 0, 0, 0});
    test(x, lane[i], out_lane + i);
    if (i > 3) test(lane[i + 8]);
  }
  if (plan) {
    HL_.lanes = next, HL_.out_lane = out_lane;
    vector<char> seen(512);
    for (auto& t : HL_.tests) seen[t.a] = 1;
    for (auto& t : HL_.tests)
      if (t.b >= 0) t.first_b = !seen[t.b], seen[t.b] = 1;
    for (int i = 0; i < next; i++) assert(seen[i]);
  }
}
static void hash_pair(i16* const* cols, int u, const u32* e) {  // the two calls of h(e)
  u32 a[8], b[8];
  hash_trace(cols, u, B3_IV, e, 1, a);
  hash_trace(cols, u + 1, a, e + 16, 10, b);
}
static void setup_hash_lanes() {
  u32 z[16] = {0}, o[8];
  hash_trace(0, 0, B3_IV, z, 1, o);
}
