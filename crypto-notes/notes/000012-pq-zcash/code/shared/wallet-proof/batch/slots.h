// Running the slot program on eight records at a time. This fills in the lanes and the factors of the products,
// and tells which records the program refuses.
#pragma once
#include <immintrin.h>
#include <string>
#include "schedule.h"
extern "C" {
#include "params.h"
}
#include "field8.h"
#include "keccak8.h"

#define PREFETCH(p) _mm_prefetch((char *)(p), _MM_HINT_T0), _mm_prefetch((char *)(p) + 64, _MM_HINT_T0)
enum { AHEAD = 10 }; // prefetch distance in operand lists

// A constant prepared for Karatsuba products
struct Constant {
  u64 low, high, mixed, unused;
};
AI Constant prepared(F a) { return {(u64)a[0], (u64)a[1], (u64)(a[0] ^ a[1]), 0}; }
AI void add_scaled(Ac *c, E a, const Constant *k) {
  V y = _mm512_broadcast_i32x4(*(F *)k), z = _mm512_set1_epi64(k->mixed), x = vx(a.l, a.h);
  c->l0 = vx(c->l0, CL(a.l, y, 0));
  c->l1 = vx(c->l1, CL(a.l, y, 1));
  c->h0 = vx(c->h0, CL(a.h, y, 0x10));
  c->h1 = vx(c->h1, CL(a.h, y, 0x11));
  c->m0 = vx(c->m0, CL(x, z, 0));
  c->m1 = vx(c->m1, CL(x, z, 1));
}
AI void add_scaled2(Ac *c, E a, E b, const Constant *k) {
  V y = _mm512_broadcast_i32x4(*(F *)k), z = _mm512_set1_epi64(k->mixed), x = vx(a.l, a.h);
  V u = _mm512_broadcast_i32x4(*(F *)(k + 1)), v = _mm512_set1_epi64(k[1].mixed), w = vx(b.l, b.h);
  c->l0 = vx3(c->l0, CL(a.l, y, 0), CL(b.l, u, 0));
  c->l1 = vx3(c->l1, CL(a.l, y, 1), CL(b.l, u, 1));
  c->h0 = vx3(c->h0, CL(a.h, y, 0x10), CL(b.h, u, 0x10));
  c->h1 = vx3(c->h1, CL(a.h, y, 0x11), CL(b.h, u, 0x11));
  c->m0 = vx3(c->m0, CL(x, z, 0), CL(w, v, 0));
  c->m1 = vx3(c->m1, CL(x, z, 1), CL(w, v, 1));
}
AI void add_products2(Ac *c, E a, E b, E d, E e) {
  V x = vx(a.l, a.h), y = vx(b.l, b.h), z = vx(d.l, d.h), w = vx(e.l, e.h);
  c->l0 = vx3(c->l0, CL(a.l, b.l, 0), CL(d.l, e.l, 0));
  c->l1 = vx3(c->l1, CL(a.l, b.l, 0x11), CL(d.l, e.l, 0x11));
  c->h0 = vx3(c->h0, CL(a.h, b.h, 0), CL(d.h, e.h, 0));
  c->h1 = vx3(c->h1, CL(a.h, b.h, 0x11), CL(d.h, e.h, 0x11));
  c->m0 = vx3(c->m0, CL(x, y, 0), CL(z, w, 0));
  c->m1 = vx3(c->m1, CL(x, y, 0x11), CL(z, w, 0x11));
}

// A linear map on 128 bits, as 8-by-8 bit matrices for the input bytes that it reads
struct Map {
  V matrix[32];
  int count;
  u8 byte[16];
};
static V BYTE_OF[8];
AI E apply(E a, const Map *m) {
  V l = ZE, h = ZE;
  for (int i = 0; i < m->count; i++) {
    int b = m->byte[i];
    V x = _mm512_permutexvar_epi8(BYTE_OF[b & 7], b & 8 ? a.h : a.l);
    l = vx(l, AF(x, m->matrix[2 * i]));
    h = vx(h, AF(x, m->matrix[2 * i + 1]));
  }
  return (E){PB(l), PB(h)};
}

// Where the factors of a stage are stored: its factors first, then the other wires in its products
struct Operands {
  vector<u32> wire;  // the stored wires
  vector<u32> other; // place of each product's other factor
  long offset;       // of this stage within a group's operands
};

// One step of phase 2. The operands of the sums lie in three lists, in the order of the steps.
struct Step {
  u8 kind;
  bool zero;  // a constraint
  u16 stores; // number of places among the operands
  u32 slot;   // where the value is kept while later wires need it
  u32 k;      // the map of a view or hint, the constant of a sum, the number of a public word
  u32 n[4];   // the lanes of a view or hint; the numbers of plain, scaled and product terms of a sum
  u32 wire;
};

// For tests: flip one bit of a lane, as it is written or after the run
struct Fault {
  long lane = -1;
  int copy, bit, late;
};

struct Slots {
  Prog G;
  Schedule S;
  long lanes;            // vectors of In (and of Out) in a group of eight copies
  Operands op[MAX_STAGES + 1];
  long operands = 0;     // stored wires in a group
  Map *map;
  F *constant;
  u8 *records;
  V *in, *out;
  E *stored = 0;         // operands of all groups; none if the records are only checked
  Fault fault;

  void load(const char *program, int tiles);
  int run(long group, const long *record);
  int check_lanes(long group, u8 *items);

private:
  vector<Step> steps;
  size_t step_count;
  vector<u32> places, slot_of, X;
  vector<LT> L;
  vector<PT> P;
  Constant *scalar;
  u32 slots;
  static inline thread_local E *value; // scratch of one thread
  static inline thread_local F inverse[8][128];
  static inline thread_local u32 basis;
  void plan_operands(vector<vector<u32>> &at);
  void plan_steps(const vector<vector<u32>> &at);
  int hashes(V *I, V *O, V of, bool flip);
  int wires(V *I, V *O, V of, E *D, bool flip, bool given = false);
  int solve(const Wire &w, E &r);
  int hint(const Wire &w, V *I, V *O, E &r, bool flip);
};

AI V &lane(V *I, V *O, u32 l) { return (l & 1 ? O : I)[l >> 1]; }
AI V lane_or_zero(V *I, V *O, u32 l) { return l == NOL ? ZE : lane(I, O, l); }

inline void Slots::plan_operands(vector<vector<u32>> &at) {
  for (int l = 1; l <= S.stages; l++) {
    vector<u32> place(G.w.size(), NOL);
    Operands &o = op[l];
    for (u32 i : S.stage[l].factor) place[i] = o.wire.size(), o.wire.push_back(i);
    for (u32 i : S.stage[l].other) {
      if (place[i] == NOL) place[i] = o.wire.size(), o.wire.push_back(i);
      o.other.push_back(place[i]);
    }
    o.other.resize(o.other.size() + 40);
    o.offset = operands;
    for (u32 i = 0; i < o.wire.size(); i++) at[o.wire[i]].push_back(operands + i);
    operands += o.wire.size();
  }
}

// Wires that a constraint or a hint needs, with a slot that is reused after the last reader
inline void Slots::plan_steps(const vector<vector<u32>> &at) {
  size_t n = G.w.size();
  vector<char> needed(n), zero(n);
  vector<long> last(n, -1);
  auto reads = [&](u32 i, auto f) { each_operand(G, G.w[i], f), each_hint_source(G, G.w[i], f); };
  for (u32 a : G.az) needed[a] = zero[a] = 1;
  for (size_t i = n; i--;)
    if (needed[i] |= G.w[i].t == HINT) reads(i, [&](u32 x) { needed[x] = 1, last[x] = std::max(last[x], (long)i); });
  vector<u32> spare;
  slots = 1;
  slot_of.assign(n, 0);
  for (u32 i = 0; i < n; i++) {
    if (!needed[i]) continue;
    reads(i, [&](u32 x) {
      if (x >= i) puts("a wire reads a later wire"), exit(1);
      if (last[x] == i) last[x] = -2, spare.push_back(slot_of[x]);
    });
    if (last[i] >= 0) {
      if (spare.empty()) spare.push_back(slots++);
      slot_of[i] = spare.back();
      spare.pop_back();
    }
    const Wire &w = G.w[i];
    Step s = {w.t, !!zero[i], (u16)at[i].size(), slot_of[i], w.t == VIEW || w.t == HINT ? w.map : w.k};
    if (w.t == SUM)
      s.n[0] = w.nx, s.n[1] = w.nl, s.n[2] = w.np;
    else
      memcpy(s.n, w.ln, 16);
    s.wire = i;
    steps.push_back(s);
    places.insert(places.end(), at[i].begin(), at[i].end());
  }
  for (const Step &s : steps) {
    const Wire &w = G.w[s.wire];
    if (w.t != SUM) continue;
    for (u32 j = 0; j < w.nx; j++) X.push_back(slot_of[G.X[w.x0 + j]]);
    for (u32 j = 0; j < w.nl; j++) L.push_back({slot_of[G.L[w.l0 + j].w], G.L[w.l0 + j].c});
    for (u32 j = 0; j < w.np; j++) P.push_back({slot_of[G.P[w.p0 + j].u], slot_of[G.P[w.p0 + j].v]});
  }
  X.resize(X.size() + 64), L.resize(L.size() + 64), P.resize(P.size() + 64);
  step_count = steps.size();
  steps.resize(step_count + 64, Step{SUM});
}

inline void Slots::load(const char *program, int tiles) {
  G.file(program, 0);
  S = read_schedule((std::string(program) + ".cov").c_str());
  lanes = 1600L * tiles;
  auto inside = [&](u32 l) {
    if (l != NOL && (l >= 2 * lanes || (l & 1 && l / 50 >= G.ncall))) puts("a lane is out of range"), exit(1);
  };
  for (auto &f : G.fx)
    for (u32 l : f.ln) inside(l);
  for (auto &w : G.w)
    if (w.t == VIEW || w.t == HINT)
      for (u32 l : w.ln) inside(l);
  u8 b[64];
  for (int i = 0; i < 64; i++) b[i] = i % 8 * 8 + i / 8;
  PM = VL(b);
  for (int j = 0; j < 8; j++) {
    for (int i = 0; i < 64; i++) b[i] = i % 8 * 8 + j;
    BYTE_OF[j] = VL(b);
  }
  int maps = G.mp.size() / 128;
  map = (Map *)big(sizeof(Map) * (maps + 1));
  for (int m = 0; m < maps; m++)
    for (int y = 0; y < 16; y++) {
      K any = 0, *column = &G.mp[128 * m + 8 * y];
      for (int i = 0; i < 8; i++) any |= column[i];
      if (!any) continue;
      int a = map[m].count++;
      map[m].byte[a] = y;
      for (int q = 0; q < 16; q++) ((u64 *)(map[m].matrix + 2 * a))[q] = mbyte((F *)column, q);
    }
  constant = (F *)G.kc.data();
  scalar = (Constant *)big(32 * G.kc.size());
  for (u32 i = 0; i < G.kc.size(); i++) scalar[i] = prepared(constant[i]);
  vector<vector<u32>> at(G.w.size());
  plan_operands(at);
  plan_steps(at);
}

// Phase 1: the lanes of the calls. Returns the mask of refused records.
inline int Slots::hashes(V *I, V *O, V of, bool flip) {
  int bad = 0;
  for (const HOp &o : G.h) switch (o.t) {
    case 0: {
      V x = _mm512_i64gather_epi64(of, records + o.a, 1);
      int bytes = o.c & 15;
      if (bytes < 8) x &= _mm512_set1_epi64((1ULL << 8 * bytes) - 1);
      lane(I, O, o.d) = vx(x, lane_or_zero(I, O, o.b));
    } break;
    case 1:
      lane(I, O, o.d) = vx3(_mm512_set1_epi64(o.c), lane_or_zero(I, O, o.a), lane_or_zero(I, O, o.b));
      break;
    case 2: {
      if (flip && fault.lane / 50 == o.d) ((u64 *)&lane(I, O, fault.lane))[fault.copy & 7] ^= 1ULL << fault.bit;
      V s[25];
      memcpy(s, I + 25 * o.d, 1600);
      kq8(s);
      memcpy(O + 25 * o.d, s, 1600);
    } break;
    case 3: {
      __mmask8 k = _mm512_test_epi64_mask(lane(I, O, o.a), _mm512_set1_epi64(1ULL << o.c));
      V *p = I + o.d / 2, *q = I + o.b / 2;
      for (int i = 0; i < 4; i++) {
        V a = p[i], b = q[i];
        p[i] = _mm512_mask_blend_epi64(k, a, b);
        q[i] = _mm512_mask_blend_epi64(k, b, a);
      }
    } break;
    case 5:
      lane(I, O, o.d) = _mm512_set1_epi64(o.c) ^
                        (_mm512_srli_epi64(lane(I, O, o.a), o.b & 63) & _mm512_set1_epi64((1 << (o.b >> 8)) - 1));
      break;
    default:
      bad |= _mm512_cmpneq_epi64_mask(lane(I, O, o.a), _mm512_i64gather_epi64(of, records + o.b, 1));
    }
  return bad;
}

// Hint 2: the coordinates of r in the basis (image j % 16 of the map emap) * (wire j / 16 of eight listed wires)
inline int Slots::solve(const Wire &w, E &r) {
  int singular = 0;
  if (basis != w.x0) {
    basis = w.x0;
    for (int i = 0; i < 8; i++) {
      F column[128];
      for (int j = 0; j < 128; j++)
        column[j] = fm(uf(G.mp[128 * G.emap + j % 16]), eg(value + slot_of[G.X[w.x0 + j / 16]], i));
      if (!lm_inv(column, inverse[i])) singular |= 1 << i;
    }
  }
  for (int i = 0; i < 8; i++) {
    u64 word[2] = {((u64 *)&r.l)[i], ((u64 *)&r.h)[i]};
    V a = ZE;
    for (int j = 0; j < 128; j += 4) {
      u32 bits = word[j / 64] >> j % 64 & 15;
      a = _mm512_mask_xor_epi64(a, _pdep_u32(bits, 0x55) * 3, a, VL(inverse[i] + j));
    }
    ep(&r, i, vh(a));
  }
  return singular;
}

// A hint writes two lanes: the map k of its source (0), of its inverse (1) or of its coordinates (2).
inline int Slots::hint(const Wire &w, V *I, V *O, E &r, bool flip) {
  int bad = 0;
  r = value[slot_of[w.src]];
  if (w.op == 1) {
    __mmask8 z = _mm512_testn_epi64_mask(r.l | r.h, r.l | r.h);
    r.l = _mm512_mask_blend_epi64(z, r.l, _mm512_set1_epi64(1));
    r = einv(r);
    r.l = _mm512_maskz_mov_epi64(~z, r.l);
  }
  if (w.op == 2) bad = solve(w, r);
  if (w.k) r = apply(r, map + w.k);
  if (flip && (fault.lane == w.ln[0] || fault.lane == w.ln[2]))
    ((u64 *)&r)[(fault.lane == w.ln[2]) * 8 + (fault.copy & 7)] ^= 1ULL << fault.bit;
  lane(I, O, w.ln[0]) = r.l;
  lane(I, O, w.ln[2]) = r.h;
  if (w.map) r = apply(r, map + w.map);
  return bad;
}

// Phase 2: the wires. Returns the mask of records with a false constraint. Hints are set, or read if they are given.
inline int Slots::wires(V *I, V *O, V of, E *D, bool flip, bool given) {
  if (!value) value = (E *)big(128L * slots);
  E *W = value;
  V nonzero = ZE;
  int bad = 0;
  const u32 *place = places.data();
  basis = NOL;
  const u32 *x = X.data();
  const LT *l = L.data();
  const PT *p = P.data();
  for (const Step *at = steps.data(), *end = at + step_count; at < end; at++) {
    const Step &s = *at;
    _mm_prefetch((char *)(at + 48), _MM_HINT_T0);
    if (at[12].kind == VIEW)
      for (u32 q : at[12].n)
        if (q != NOL) _mm_prefetch((char *)&lane(I, O, q), _MM_HINT_T0);
    E r;
    switch (given && s.kind == HINT ? VIEW : s.kind) {
    case VIEW:
      r = (E){vx(lane_or_zero(I, O, s.n[0]), lane_or_zero(I, O, s.n[1])),
              vx(lane_or_zero(I, O, s.n[2]), lane_or_zero(I, O, s.n[3]))};
      if (s.k) r = apply(r, map + s.k);
      break;
    case SUM: {
      r = eb(constant[s.k]);
      for (u32 i = s.n[0]; i--; x++) PREFETCH(W + x[AHEAD]), r = ex(r, W[*x]);
      if (!(s.n[1] | s.n[2])) break;
      Ac a = A0;
      for (u32 i = s.n[1]; i--; l++) PREFETCH(W + l[AHEAD].w), add_scaled(&a, W[l->w], scalar + l->c);
      if (s.n[2] & 1) {
        PREFETCH(W + p[AHEAD].u), PREFETCH(W + p[AHEAD].v);
        mac(&a, W[p->u], W[p->v]);
        p++;
      }
      for (u32 i = s.n[2] / 2; i--; p += 2) {
        PREFETCH(W + p[AHEAD].u), PREFETCH(W + p[AHEAD].v);
        PREFETCH(W + p[AHEAD + 1].u), PREFETCH(W + p[AHEAD + 1].v);
        add_products2(&a, W[p->u], W[p->v], W[p[1].u], W[p[1].v]);
      }
      r = ex(r, red(a));
    } break;
    case PUBLIC:
      r = (E){_mm512_i64gather_epi64(of, records + 8 * s.k, 1), ZE};
      break;
    default: {
      E h;
      bad |= hint(G.w[s.wire], I, O, h, flip);
      r = h;
    }
    }
    W[s.slot] = r;
    if (D)
      for (u32 i = s.stores; i--; place++) _mm512_stream_si512(&D[*place].l, r.l), _mm512_stream_si512(&D[*place].h, r.h);
    if (s.zero) nonzero = _mm512_ternarylogic_epi64(nonzero, r.l, r.h, 0xfe);
  }
  _mm_sfence();
  for (const Fx &f : G.fx) {
    V l = vx3(lane_or_zero(I, O, f.ln[0]), lane_or_zero(I, O, f.ln[1]), lane_or_zero(I, O, f.ln[4]));
    V h = vx3(lane_or_zero(I, O, f.ln[2]), lane_or_zero(I, O, f.ln[3]), lane_or_zero(I, O, f.ln[5]));
    nonzero |= vx(l, _mm512_set1_epi64(f.c)) | vx(h, _mm512_set1_epi64(f.c >> 64));
  }
  return bad | _mm512_test_epi64_mask(nonzero, nonzero);
}

// Runs the program on the eight records at the given offsets, as group number g. Returns the mask of refused records.
inline int Slots::run(long g, const long *record) {
  V *I = in + g * lanes, *O = out + g * lanes, of = VL(record);
  bool flip = fault.lane >= 0 && !fault.late && fault.copy / 8 == g;
  int bad = hashes(I, O, of, flip);
  return bad | wires(I, O, of, stored ? stored + g * operands : 0, flip);
}

// The long check: the program's constraints on given In lanes. Returns the mask of copies that fail.
inline int Slots::check_lanes(long g, u8 *items) {
  V *I = in + g * lanes, *O = out + g * lanes;
  long at[8];
  for (int i = 0; i < 8; i++) at[i] = items - records + (8 * g + i) * 8 * G.npub;
  for (u32 s = 0; s < G.ncall; s++) memcpy(O + 25 * s, I + 25 * s, 1600), kq8(O + 25 * s);
  return wires(I, O, VL(at), 0, false, true);
}
