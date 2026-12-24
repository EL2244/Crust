// The batch prover: admission, then steps 1 to 3, the layers (step 4) and the opening (step 5).
#pragma once
#include <setjmp.h>
#include <functional>
#include "slots.h"

// What step 1 hands on. A caller may replace the draw, and add weight * sum_b bit_weight[b] * (bit b of a lane) to
// the claim for listed lanes (number 50 slot + 2 lane + 1 for Out); claim is then the value of that sum.
struct FirstDraw {
  F point[16], theta[24], claim;
  vector<std::pair<u32, F>> lanes;
  F bit_weight[64];
};

enum Phase { ADMIT, COMMIT, WEIGHTS, PRODUCTS, ROUNDS, TOTALS, BIT_WEIGHTS, FOLD, LAYERS, OPEN, PHASES };
static const char *PHASE_NAME[] = {"admission", "commitment", "weights", "products",   "eq rounds",
                                   "totals",    "bit weights", "folding", "layers",     "opening"};

static jmp_buf stopped;
extern "C" void batch_stop(void) { longjmp(stopped, 1); }

static u8 *late_next, *late_end;
extern "C" void *late_memory(size_t n) {
  n = (n + 4095) & -4096L;
  if (late_next + n > late_end) return big(n);
  return (late_next += n) - n;
}

struct Batch : Slots {
  Shape shape;
  int LN, copies;
  int groups, skip;    // 2^skip repetitions of the first groups of eight copies fill the batch
  vector<long> record; // offset of each copy's record
  bool admission = true;
  long refused, taken; // records refused, and records read from the queue
  u8 *file;            // the items, then the proof
  size_t size;
  u64 nanoseconds[PHASES];
  std::function<void(Batch &, Tr &, FirstDraw &)> first_draw;
  int constraint_bits;

  bool list_absorbed = true; // a seal's transcript already starts from its list, and absorbs the words 0, 1 instead

  void open(const char *format, bool prover);
  void prepare(const char *program, bool prover); // once the shape is set
  long admit(long queue);
  bool prove(const u64 *salt);
  size_t item_bytes() { return 8L * G.npub * copies; }

private:
  Tr T;
  F v, r[16];
  F *weight;             // o(w) for every wire
  F *theta;              // weight of every constraint
  F *lane_weight;        // weights of whole lanes under the identity map
  F *folded[2], *U[2];   // In and Out folded over the copies, and the weights of their bits
  F *total, *rest;       // for each copy, the value of the claim, and of its terms other than the products to open
  F *A, *B, *a_weight, *b_weight, *before;
  F power[64];
  E *sums;
  Constant *scale;
  FirstDraw draw;
  u64 clock;
  void lap(Phase p) {
    u64 t = nanos();
    nanoseconds[p] += t - clock;
    clock = t;
  }
  void weigh_constraints();
  F expand(int l);
  F eq_round(int k, int pairs, int within, F *square);
  void eq_rounds(int l);
  bool stage(int l);
  void last_expansion();
  void bit_weights();
};

inline void Batch::open(const char *format, bool prover) {
  f_init();
  format_open(format, prover, &shape);
  std::string dir(format);
  dir.resize(dir.rfind('/') + 1);
  prepare((*shape.program == '/' ? shape.program : dir + shape.program).c_str(), prover);
}

inline void Batch::prepare(const char *program, bool prover) {
  load(program, shape.tiles);
  LN = shape.g + 3;
  copies = 1 << LN;
  groups = prover ? copies / 8 : 1;
  constraint_bits = bits_for(G.az.size() + G.fx.size());
  record.resize(8 * groups);
  in = (V *)big(64 * lanes * groups);
  out = (V *)big(64 * lanes * groups);
  if (!prover) return;
  long factors = 0, terms = 0;
  for (int l = 1; l <= S.stages; l++) {
    factors = std::max(factors, (long)S.stage[l].factor.size());
    terms = std::max({terms, (long)S.stage[l].other.size(), (long)op[l].wire.size()});
  }
  file = (u8 *)big(item_bytes() + (8 << 20));
  stored = (E *)big(128L * operands * groups + 8192);
  late_next = (u8 *)stored;
  late_end = late_next + 128L * operands * groups;
  sb_init(LN);
  sums = (E *)big(128 * factors * groups + 4096);
  scale = (Constant *)big(32 * terms + 64);
  before = (F *)big(16 * terms);
  weight = (F *)big(16 * G.w.size());
  theta = (F *)big(16L << constraint_bits);
  lane_weight = (F *)big(32 * lanes);
  total = (F *)big(16 * copies);
  rest = (F *)big(16 * copies);
  for (F **p : {&A, &B, &a_weight, &b_weight}) *p = (F *)big(16 * factors + 1024);
  for (int k = 0; k < 2; k++) folded[k] = (F *)late_memory(1024 * lanes), U[k] = (F *)late_memory(1024 * lanes + 4096);
  for (int i = 0; i < 64; i++) power[i] = uf((u128)1 << i);
  first_draw = [](Batch &b, Tr &t, FirstDraw &d) {
    F c[40];
    tr_xof(&t, 5, c, b.LN + b.constraint_bits);
    memcpy(d.point, c, 16 * b.LN);
    memcpy(d.theta, c + b.LN, 16 * b.constraint_bits);
    d.claim = F0;
  };
}

// Fills the copies from a queue of records, eight fresh ones a pass. If one is refused, the others wait and run
// again in a full group, so a valid record costs at most two passes. Spare copies repeat a valid record up to a
// power of two of groups, and these groups then repeat.
// Returns the number of records admitted.
inline long Batch::admit(long queue) {
  long live = 0, any = -1, waiting[16];
  int waits = 0;
  clock = nanos();
  refused = taken = 0;
  groups = copies / 8;
  // All full groups at once; the passes below start at the first group with a refused record.
  int full = std::min((long)groups, queue / 8), g = full;
  for (long i = 0; i < 8 * full; i++) record[i] = G.rec * i;
#pragma omp parallel for schedule(dynamic) reduction(min : g)
  for (int j = 0; j < full; j++)
    if (run(j, &record[8 * j]) && admission) g = std::min(g, j);
  live = taken = 8 * g;
  if (g) any = 0;
  while (g < groups) {
    if (taken >= queue && !waits && g > 1 && !(g & (g - 1))) {
      groups = g;
      break;
    }
    long *at = &record[8 * g];
    int fresh = 0;
    bool again = waits >= 8 || taken >= queue || live == copies;
    if (again) {
      if (any < 0) return 0;
      for (int i = 0; i < 8; i++) at[i] = waits ? waiting[--waits] : any;
    } else
      for (int i = 0; i < 8; i++)
        if (taken < queue)
          at[i] = (long)G.rec * taken++, fresh |= 1 << i;
        else
          at[i] = at[0];
    int bad = run(g, at);
    if (!admission) bad = 0;
    for (int i = 0; i < 8; i++) {
      if (!(fresh >> i & 1)) continue;
      if (live == copies)
        fresh ^= 1 << i, taken--;
      else if (bad >> i & 1)
        refused++;
      else
        live++;
    }
    if (again || (!bad && fresh == 255))
      any = at[0], g++;
    else
      for (int i = 0; i < 8; i++)
        if ((~bad & fresh) >> i & 1) any = waiting[waits++] = at[i];
  }
  for (int i = 8 * groups; i < copies; i++) record[i] = record[i - 8 * groups];
  skip = LN - 3 - bits_for(groups);
  lap(ADMIT);
  return live;
}

// Step 1
inline void Batch::weigh_constraints() {
  u64 list[4] = {0, 0, 1, 0};
  if (list_absorbed) g_dig((F *)file, item_bytes() / 16, 1, (u8 *)list);
  tr_pub(&T, list, 32);
  for (u64 i = 0; i < 128; i++) {
    u64 word[2] = {i + 2, 0};
    tr_pub(&T, word, 16);
  }
  draw.lanes.clear();
  first_draw(*this, T, draw);
  memcpy(r, draw.point, sizeof r);
  v = draw.claim;
  theta[0] = F1;
  for (long i = 1; i < (long)(G.az.size() + G.fx.size()); i++) {
    int b = 31 - __builtin_clz(i);
    theta[i] = fm(theta[i ^ 1 << b], draw.theta[b]);
  }
  memset(weight, 0, 16 * G.w.size());
  for (u32 i = 0; i < G.az.size(); i++) weight[G.az[i]] ^= theta[i];
  memset(total, 0, 16 * copies);
  if (draw.lanes.empty()) return;
  E nibble[16][2]; // the sums of bit weights over each nibble of a lane
  for (int i = 0; i < 256; i++) {
    F s = F0;
    for (int b = 0; b < 4; b++)
      if (i >> b & 1) s ^= draw.bit_weight[i / 16 * 4 + b];
    ep(&nibble[i / 16][i / 8 % 2], i % 8, s);
  }
  for (long g = 0; g < groups; g++) {
    Ac sum = A0;
    for (auto [l, x] : draw.lanes) {
      V w = lane(in + g * lanes, out + g * lanes, l);
      E s = E0;
      U_ for (int c = 0; c < 16; c++) {
        V i = _mm512_srli_epi64(w, 4 * c);
        s = ex(s, (E){_mm512_permutex2var_epi64(nibble[c][0].l, i, nibble[c][1].l), _mm512_permutex2var_epi64(nibble[c][0].h, i, nibble[c][1].h)});
      }
      mac(&sum, s, eb(x));
    }
    E s = red(sum);
    for (int i = 0; i < 8; i++) total[8 * g + i] = eg(&s, i);
  }
}

// Expands the sums of stage l. Their constants move into v.
inline F Batch::expand(int l) {
  F c = F0;
  for (u32 i : S.stage[l].expand) {
    const Wire &w = G.w[i];
    F o = weight[i];
    if (w.k) c ^= fm(o, constant[w.k]);
    for (u32 j = 0; j < w.nx; j++) weight[G.X[w.x0 + j]] ^= o;
    for (u32 j = 0; j < w.nl; j++) weight[G.L[w.l0 + j].w] ^= fm(o, constant[G.L[w.l0 + j].c]);
  }
  v ^= c;
  return c;
}

// One eq round on coordinate k of the point. It folds pairs of groups, or within a group the copies "within" apart.
// square holds the leading coefficients. The message is (m0, m1), for q0 + m0 X + m1 X^2.
inline F Batch::eq_round(int k, int pairs, int within, F *square) {
  static F e[2048], y[8];
  F m[2] = {F0, F0}, slope = F0;
  int width = within ? within : 8;
  eqt(r + skip, within ? 0 : k - skip, e);
  eqt(r + (within ? k + 1 : LN - 3), within ? LN - 1 - k : 3, y);
  for (int j = 0; j < pairs; j++)
    for (int i = 0; i < width; i++) {
      F w = fm(e[j], y[i]), *t = total + 16 * j + i;
      slope ^= fm(w, t[0] ^ t[width]);
      m[1] ^= fm(w, square[8 * j + i]);
    }
  m[0] = slope ^ m[1];
  tr_send(&T, m, 2);
  F x = tr_ch(&T, 1);
  v ^= fm(r[k], m[0] ^ m[1]) ^ fm(x, m[0] ^ fm(x, m[1]));
  for (int j = 0; j < pairs; j++)
    for (int i = 0; i < width; i++) {
      F *t = total + 16 * j + i, z = square[8 * j + i];
      total[8 * j + i] = t[0] ^ fm(x, t[0] ^ t[width] ^ z ^ fm(x, z));
    }
  return r[k] = x;
}

AI void unpack(F *o, Ac a) {
  E x = red(a);
  for (int i = 0; i < 8; i++) o[i] = eg(&x, i);
}
AI E fold(E x, E a, E b) { return ex(a, em(x, ex(a, b))); }
AI E partner(E a, V s) { return (E){_mm512_permutexvar_epi64(s, a.l), _mm512_permutexvar_epi64(s, a.h)}; }

// The eq rounds of stage l. They leave the folded factors in A, and in B the weighted sums of their other factors.
inline void Batch::eq_rounds(int l) {
  const Stage &s = S.stage[l];
  long n = s.factor.size();
  static F square[2048];
  const u32 *other = op[l].other.data(), *first = s.first.data();
  for (size_t i = 0; i < s.other.size(); i++) scale[i] = prepared(weight[s.sum[i]]);
#pragma omp parallel for schedule(dynamic)
  for (int g = 0; g < groups; g += 2) {
    E *W = stored + g * operands + op[l].offset, *X = W + operands, *b = sums + g * n;
    static thread_local Ac d[3];
    d[0] = d[1] = d[2] = A0;
    for (long e = 0; e < n; e++) {
      Ac a = A0, c = A0;
      PREFETCH(W + e + 8), PREFETCH(X + e + 8);
      for (u32 j = first[e]; j < first[e + 1]; j++) {
        PREFETCH(W + other[j + 24]), PREFETCH(X + other[j + 24]);
        add_scaled(&a, W[other[j]], scale + j);
        add_scaled(&c, X[other[j]], scale + j);
      }
      E p = red(a), q = red(c);
      _mm512_stream_si512(&b[e].l, p.l), _mm512_stream_si512(&b[e].h, p.h);
      _mm512_stream_si512(&b[e + n].l, q.l), _mm512_stream_si512(&b[e + n].h, q.h);
      if (l > 1) mac(d, W[e], p), mac(d + 1, X[e], q);
      mac(d + 2, ex(W[e], X[e]), ex(p, q));
    }
    unpack(square + 4 * g, d[2]);
    if (l > 1) {
      unpack(rest + 8 * g, d[0]);
      unpack(rest + 8 * g + 8, d[1]);
      for (int i = 0; i < 16; i++) rest[8 * g + i] ^= total[8 * g + i];
    }
    _mm_sfence();
  }
  lap(PRODUCTS);
  // After folding f groups into one, folded group j keeps its factors at place 2 j f and its sums just after them.
  for (int k = LN - 4, pairs = groups / 2, f = 1; k >= skip; k--, pairs /= 2, f *= 2) {
    E x = eb(eq_round(k, pairs, 0, square));
#pragma omp parallel for
    for (int j = 0; j < pairs; j += 2) {
      Ac a = A0;
      E *p = sums + 2L * j * f * n, *q = p + 2 * f * n;
      long o = f * n;
      if (f == 1) {
        E *W = stored + 2L * j * operands + op[l].offset;
        for (long e = 0; e < n; e++) {
          E *w = W + e, u0 = fold(x, w[0], w[operands]), b0 = fold(x, p[e], p[e + n]);
          E u1 = fold(x, w[2 * operands], w[3 * operands]), b1 = fold(x, q[e], q[e + n]);
          p[e] = u0, p[e + n] = b0, q[e] = u1, q[e + n] = b1;
          mac(&a, ex(u0, u1), ex(b0, b1));
        }
      } else if (pairs > 1)
        for (long e = 0; e < n; e++) {
          E u0 = fold(x, p[e], p[e + o]), b0 = fold(x, p[e + n], p[e + n + o]);
          E u1 = fold(x, q[e], q[e + o]), b1 = fold(x, q[e + n], q[e + n + o]);
          p[e] = u0, p[e + n] = b0, q[e] = u1, q[e + n] = b1;
          mac(&a, ex(u0, u1), ex(b0, b1));
        }
      else
        for (long e = 0; e < 2 * n; e++) p[e] = fold(x, p[e], p[e + o]);
      unpack(square + 4 * j, a);
    }
  }
  for (int k = skip; k--;) { // nothing depends on these coordinates
    F zero[2] = {};
    tr_send(&T, zero, 2);
    r[k] = tr_ch(&T, 1);
  }
  for (int k = LN - 3, within = 4; within; k++, within /= 2) {
    V swap = vx(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(within));
    Ac a = A0;
    for (long e = 0; e < n; e++)
      mac(&a, ex(sums[e], partner(sums[e], swap)), ex(sums[e + n], partner(sums[e + n], swap)));
    unpack(square, a);
    E x = eb(eq_round(k, 1, within, square));
    for (long e = 0; e < 2 * n; e++) sums[e] = fold(x, sums[e], partner(sums[e], swap));
  }
  for (long e = 0; e < n; e++) A[e] = eg(sums + e, 0), B[e] = eg(sums + e + n, 0);
  lap(ROUNDS);
}

// One stage of step 2. Returns false if a cross challenge is zero.
inline bool Batch::stage(int l) {
  const Stage &s = S.stage[l];
  F c = expand(l), m[2], y[32], product = F1;
  int n = s.factor.size(), length[32], k = 0;
  for (int i = 0; i < copies; i++) total[i] ^= c;
  lap(WEIGHTS);
  eq_rounds(l);
  for (int e = n; e > 1; e = (e + 1) / 2, k++) {
    int h = (e + 1) / 2;
    length[k] = e;
    memset(A + e, 0, 128);
    memset(B + e, 0, 128);
    m[0] = fdot(A, B + h, (h + 3) & ~3);
    m[1] = fdot(A + h, B, (h + 3) & ~3);
    tr_send(&T, m, 2);
    F x = y[k] = tr_ch(&T, 1);
    v = m[0] ^ fm(x, v ^ fm(x, m[1]));
    product = fm(product, x);
    for (int i = 0; i < h; i++) A[i] ^= fm(x, A[h + i]), B[i] = B[h + i] ^ fm(x, B[i]);
  }
  tr_send(&T, A, 1);
  F x = tr_ch(&T, 1);
  if (fz(product)) return false;
  product = finv(product);
  v = fm(product, v ^ fm(x, A[0]));
  a_weight[0] = fm(x, product);
  b_weight[0] = fm(A[0], product);
  while (k--)
    for (int i = 0, h = (length[k] + 1) / 2; i < h; i++) {
      a_weight[h + i] = fm(a_weight[i], y[k]);
      b_weight[h + i] = b_weight[i];
      b_weight[i] = fm(b_weight[i], y[k]);
    }
  const vector<u32> &wire = op[l].wire;
  int operands_here = wire.size();
  for (int i = 0; i < operands_here; i++) before[i] = weight[wire[i]];
  for (int e = 0; e < n; e++) {
    weight[s.factor[e]] ^= a_weight[e];
    for (u32 j = s.first[e]; j < s.first[e + 1]; j++) weight[s.other[j]] ^= fm(b_weight[e], weight[s.sum[j]]);
  }
  lap(WEIGHTS);
  if (l == 1) return true;
  // The new value of the claim in each copy: the other terms, and the factors under their added weights
  for (int i = 0; i < operands_here; i++) scale[i] = prepared(before[i] ^ weight[wire[i]]);
  scale[operands_here] = prepared(F0);
#pragma omp parallel for
  for (int g = 0; g < groups; g++) {
    E *W = stored + g * operands + op[l].offset;
    Ac a = A0;
    for (int i = 0; i < operands_here; i += 2) {
      PREFETCH(W + i + 16), PREFETCH(W + i + 17);
      add_scaled2(&a, W[i], W[i + 1], scale + i);
    }
    unpack(total + 8 * g, a);
    for (int i = 0; i < 8; i++) total[8 * g + i] ^= rest[8 * g + i];
  }
  lap(TOTALS);
  return true;
}

// Step 3, first part: constants and statement wires move into v, and plain views become weights on lanes.
inline void Batch::last_expansion() {
  expand(0);
  const F x64 = _mm_set_epi64x(1, 0);
  memset(lane_weight, 0, 32 * lanes);
  auto add = [&](u32 l, F o, bool high) {
    if (l != NOL) lane_weight[l] ^= high ? fm(o, x64) : o;
  };
  F *q = theta + G.az.size();
  for (u32 i = 0; i < G.fx.size(); i++) {
    for (int j = 0; j < 6; j++) add(G.fx[i].ln[j], q[i], j < 4 ? j / 2 : j & 1);
    v ^= fm(q[i], uf(G.fx[i].c));
  }
  vector<K> word(G.npub), e(copies);
  for (u32 i : S.wires) {
    const Wire &w = G.w[i];
    if (w.t == PUBLIC) word[w.k] ^= fu(weight[i]);
    if (w.t != PUBLIC && w.t != SUM && !w.map)
      for (int j = 0; j < 4; j++) add(w.ln[j], weight[i], j / 2);
  }
  eqt(r, LN, (F *)e.data());
  for (int i = 0; i < copies; i++) {
    F s = F0;
    for (u32 k = 0; k < G.npub; k++) s ^= fm(uf(word[k]), uf(((u64 *)file)[(long)i * G.npub + k]));
    v ^= fm(uf(e[i]), s);
  }
}

AI void add_multiple(F *o, F a, const F *b, int n) {
  V x = _mm512_broadcast_i32x4(a);
  for (int i = 0; i < n; i += 4) VS(o + i, vx(vm(x, VL(b + i)), VL(o + i)));
}

// Step 3, second part: weights on the bits of In and Out
inline void Batch::bit_weights() {
  for (int k = 0; k < 2; k++)
#pragma omp parallel for
    for (long l = 0; l < (k ? 1600L * shape.live : lanes); l++) {
      F *o = U[k] + 64 * l;
      V x = _mm512_broadcast_i32x4(lane_weight[2 * l + k]);
      for (int i = 0; i < 64; i += 4) {
        V y = VL(power + i), h = CL(x, y, 1);
        VS(o + i, vx3(CL(x, y, 0), _mm512_bslli_epi128(h, 8), CL(h, _mm512_set1_epi64(0x87), 1)));
      }
    }
  for (u32 i : S.wires) {
    const Wire &w = G.w[i];
    if (w.t == SUM || w.t == PUBLIC || !w.map) continue;
    for (int a = 0; a < map[w.map].count; a++) {
      int b = map[w.map].byte[a];
      for (int j = 0; j < 2; j++)
        if (u32 l = w.ln[b / 8 * 2 + j]; l != NOL)
          add_multiple(U[l & 1] + 64L * (l >> 1) + b % 8 * 8, weight[i], (F *)&G.mp[128 * w.map + 8 * b], 8);
    }
  }
  for (auto [l, x] : draw.lanes) add_multiple(U[l & 1] + 64L * (l >> 1), x, draw.bit_weight, 64);
}

// One try on the admitted records; a further try must admit them again. The salt, one word for each copy in the first groups, goes into a lane that the program does not
// read. Returns false if the prover had to stop.
inline bool Batch::prove(const u64 *salt) {
  clock = nanos();
#pragma omp parallel for
  for (long g = 0; g < groups; g++) {
    V *I = in + g * lanes, *O = out + g * lanes;
    I[lanes - 1] = VL(salt + 8 * g);
    for (long s = G.ncall; s < 64 * shape.live; s++) memcpy(O + 25 * s, I + 25 * s, 1600), kq8(O + 25 * s);
  }
  if (fault.lane >= 0 && fault.late) {
    V *I = in + fault.copy / 8 * lanes, *O = out + fault.copy / 8 * lanes;
    long s = fault.lane / 50 * 25;
    ((u64 *)(I + fault.lane / 2))[fault.copy & 7] ^= 1ULL << fault.bit;
    if (s < 1600L * shape.live) memcpy(O + s, I + s, 1600), kq8(O + s);
  }
  for (int i = 0; i < copies; i++) memcpy(file + 8L * G.npub * i, records + record[i], 8 * G.npub);
  lap(ADMIT);
  tr_init(&T, file + item_bytes(), 8 << 20, 0);
  bool done = false;
  if (!setjmp(stopped)) {
    sb_repeat(LN, skip);
    batch_commit(&T, in, groups);
    lap(COMMIT);
    weigh_constraints();
    for (int l = S.stages; l; l--)
      if (!stage(l)) batch_stop();
    last_expansion();
    bit_weights();
    lap(BIT_WEIGHTS);
    Wt w1, w2;
    sb_fold(in, out, r, folded[0], folded[1]);
    lap(FOLD);
    sb_prove(&T, in, r, folded[0], folded[1], U[0], U[1], v, &w1, &w2);
    lap(LAYERS);
    batch_open(&T, &w1, &w2);
    lap(OPEN);
    size = item_bytes() + T.n;
    done = true;
  }
  tr_free(&T);
  return done;
}
