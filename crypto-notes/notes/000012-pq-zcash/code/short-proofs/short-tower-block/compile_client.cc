// Compiles the clients' program: the batch verifier, one BLAKE3 call for each cell, and the slots for live bits,
// index bits and pads.
//   compile-client batch.kf tag-block out [lg anchors [hint units, slot bits]]    the batch verifier of that format
//   compile-client toy:CALLS,HINTS,LB tag-block out [lg anchors]    no batch proof: 2^LB free items, then filler rows
// With BOUND=1 in the environment, each cell also gets a bound on its index.
#define tabdg top_header
#include "builder.h"
#include "node_verifier.h"
#include "leaf_batch_verifier.h"
#ifdef LANE // the batch verifier with the signature lane
#include "../../keys/either-order-signing/lane/constraints.h"
typedef sig::LaneVerifier Verifier;
#else
typedef Vk Verifier;
#endif
extern "C" {
#include "blake3.h"
#include "top.h"
static int lg_anchors;
void top_header(const Pg *, Pg **, u32 *o) { o[0] = lg_anchors, o[1] = 0, o[2] = 1; } // anchors; two lanes
}

// a chain of calls on the items, and products of its outputs, up to the given numbers of units
static LV toy(long calls, long hints, int lb) {
  LV S;
  R(i, 2 << lb) S.push_back(in());
  long n = 1024 * calls - (1 << lb - 1);
  L w[6] = {1, 2, 3, 4, 5, 6}, y = 1;
  LV last;
  R(i, n) {
    w[2] = S[i % S.size()];
    auto o = call(KD_K | 1 << 16 | i % 8 << 8, w);
    w[0] = o[0], w[1] = o[1], w[3] = o[2];
    last.push_back(cm(o[3]));
  }
  long used = 0, own = (1 << lb - 7) + (1 << lb - 4) + PAD_INPUTS + PAD_TRIPLES + 1;
  for (u32 l : LOC) used += l == FREE;
  for (long i = 0; used + own < 8192 * hints - 64; i++, used++)
    y = dot({{y + 1, last[i % n]}, {frob(last[(3 * i + 1) % n], 1 + i % 5), last[(7 * i + 2) % n]}});
  return S;
}

int main(int c, char **v) {
  dsl_init();
  vf_init();
#ifndef HOOKS
  DEL = -1;
#endif
  static Fm f;
  lg_anchors = c > 4 ? atoi(v[4]) : 13;
  if (c > 6) HMIN = atoi(v[5]), SPMIN = atoi(v[6]);
  LV S;
  long calls, hints;
  int lb;
  if (sscanf(v[1], "toy:%ld,%ld,%d", &calls, &hints, &lb) == 3)
    S = toy(calls, hints, lb);
  else {
    fm_load(&f, v[1]);
    Verifier a(f, f.sh);
    a.run();
    S = a.S;
    memcpy(CFD, f.fd, 32);
  }
  long items = S.size() / 2, cells = items / 2;
  if (items & items - 1 || items < 128 || lg_anchors < 1 || lg_anchors > 15) abort();

  sec = "cells";
  u32 tag[16], key[16];
  FILE *g = fopen(v[2], "rb");
  if (!g || fread(tag, 1, 64, g) != 64) abort();
  b3c(B3IV, tag, 0, 64, B3S, key);
  LV bits, cell, index;
  R(i, items / 128) bits.push_back(in());
  R(i, cells) { // the item of V is the hash of a listed part and an anchor
    L w[6] = {L(*(__m128i_u *)key), L(*(__m128i_u *)(key + 4)), in(), in(), in(), in()};
    auto o = call(0, w, 0, 64, B3E | B3R);
    R(j, 2) CK(40, o[j] + S[4 * i + j]);
    cell.insert(cell.end(), w + 2, w + 6);
  }
  R(i, cells / 8) index.push_back(in());
  LV bound; // for each cell, 16 bits of its bound and 16 borrows
  if (const char *b = getenv("BOUND"); b && *b) R(i, cells / 4) bound.push_back(in());
  auto bound_bit = [&](long cell, int k) { return bit(bound[cell / 4], cell % 4 * 32 + k); };
  XF.resize(16 * items);
  R(i, items) {
    u32 live = fid(bit(bits[i / 128], i % 128));
    R(e, 4)
      if (i % 2 == 0) SP_.push_back({live, fid(cell[2 * i + e])});
      else SP_.push_back(e < 2 ? make_pair(live, fid(S[2 * i + e])) : make_pair(0u, 0u));
    if (i % 2) continue;
    R(t, lg_anchors) XF[16 * i + t] = fid(bit(index[i / 16], i / 2 % 8 * 16 + lg_anchors - 1 - t));
    XF[16 * i + 15] = live;
    if (bound.empty()) continue;
    L twice;
    R(k, lg_anchors) twice += sc(bound_bit(i / 2, k), 2 << k);
    XF[16 * i + 16] = fid(twice);
  }

  sec = "pads"; // inputs: the factors of the triples, the single pads, and the factors of the free product
  LV pad;
  R(i, PAD_INPUTS) pad.push_back(in());
  R(j, PAD_TRIPLES)
    XP_.insert(XP_.end(), {fid(pad[2 * j]), fid(pad[2 * j + 1]), fid(pad[2 * j] * pad[2 * j + 1])});
  for (int i = 2 * PAD_TRIPLES; i < PAD_INPUTS - 2; i++) XP_.push_back(fid(pad[i]));
  pad[PAD_INPUTS - 2] * pad[PAD_INPUTS - 1];
  RR_ = RW.size() - 1;
  sec = "bounds"; // index <= bound: subtraction with borrows, which start and end at 0
  R(j, bound.empty() ? 0 : cells) {
    auto borrow = [&](int k) { return k && k < lg_anchors ? bound_bit(j, 16 + k) : L(); };
    R(k, lg_anchors) {
      L a = bit(index[j / 8], j % 8 * 16 + k);
      CK(41, PV{{bound_bit(j, k) + a, borrow(k) + a}}, borrow(k) + borrow(k + 1));
    }
  }
  finish(v[3], 9, 2);
}
