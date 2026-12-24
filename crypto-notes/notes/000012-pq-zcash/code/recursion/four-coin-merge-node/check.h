// Bodies, digests, the check of Section E, and the verifier of Section G.
#pragma once
#include <map>

#include "system.h"

struct Body {
  Row cell[CELLS];
  IntPoly z[ROWS];
  const Row* planes(int v) const { return cell + LAYOUT.value[v].cell; }
  // A ring element of the messages, modulo q and with its mask removed.
  Poly value(int v, const Instance& x) const {
    static const u64 scale[PLANES] = {1, 1 << 5, 1 << 10, 1 << 15, 1 << 20, 1 << 25, 1 << 30, 1ULL << 35};
    const Row* p[PLANES];
    for (int i = 0; i < LAYOUT.value[v].planes; i++) p[i] = planes(v) + i;
    Poly r = scale_sum(scale, p, LAYOUT.value[v].planes);
    return LAYOUT.value[v].masked ? r - x.mask[v] : r;
  }
  // An h_f or a part of y, over the integers.
  void integers(i64* out, int v) const {
    for (int u = 0; u < DEG; u++) {
      out[u] = 0;
      for (int i = LAYOUT.value[v].planes - 1; i >= 0; i--) out[u] = BASE * out[u] + planes(v)[i].c[u];
    }
  }
  u64 group_norm2(Group g) const {
    u64 s = 0;
    for (int m = 0; m < CELLS; m++)
      if (LAYOUT.cell[m].group == g) s += norm2(cell + m, 1);
    return s;
  }
};

// Balanced digits in [-16, 15], with the rest in the last plane.
template <class T>
inline void write_planes(Row* out, int planes, const T* x) {
  i64 rest[DEG];
  std::copy(x, x + DEG, rest);
  for (int i = 0; i < planes - 1; i++)
    for (int u = 0; u < DEG; u++) out[i].c[u] = ((rest[u] + 16) & 31) - 16, rest[u] = (rest[u] + 16) >> 5;
  for (int u = 0; u < DEG; u++) out[planes - 1].c[u] = rest[u];
}
// The digits of x + mask. False if a residue lies outside the window of 32^8.
constexpr u64 WINDOW = 16 * (((1ULL << 40) - 1) / 31);
inline bool write_masked(Row* out, const Poly& x, const Poly& mask) {
  Poly t = x + mask;
  u64 high = 0;
  for (u64& c : t.c) c = c + WINDOW >= q ? c + WINDOW - q : c + WINDOW, high |= c >> 40;
  for (int i = 0; i < PLANES; i++)
    for (int u = 0; u < DEG; u++) out[i].c[u] = (i16)(t.c[u] >> 5 * i & 31) - 16;
  return !high;
}
inline void write_nonce(Row& out, u32 nonce) {
  out = Row{};
  for (int i = 0; i < 4; i++) out.c[i] = nonce >> 4 * i & 15;
}

// A_1 applied to the cells first, ..., last - 1.
inline void hash_cells(Poly* out, const Row* cell, int first, int last) {
  MixedSum sum[RANK1];
  Hat hat[8];
  for (int m = first; m < last; m += 8) {
    int n = std::min(8, last - m);
    for (int u = 0; u < n; u++) {
      if (m + u + 8 < last) prefetch(KEYS->a1_hat[m + u + 8], sizeof KEYS->a1_hat[0]);
      hat[u] = ntt(cell[m + u]);
    }
    const Hat* key = &KEYS->a1_hat[m][0].lo;
    const Hat *a[4] = {key, key + 1, key + 2, key + 3}, *b[1] = {hat};
    accumulate<4, 1, 2>(sum[0].s, a, 4, b, 1, n);
  }
  for (int r = 0; r < RANK1; r++) out[r] = sum[r].value();
}
inline void bit_planes(Row* bits, const Poly* p) {
  for (int t = 0; t < BITROWS; t++)
    for (int u = 0; u < DEG; u++) bits[t].c[u] = p[t / 40].c[u] >> t % 40 & 1;
}
// Coefficient u is the inner product of the bits with Y^u a2. The parts of both at Y^s and Y^t
// meet in the sum for t - s.
inline Digest hash_bits(const Row* bits) {
  Digest d;
  for (int r = 0; r < RANK2; r++) {
    V sum[15] = {};
    for (int i = 0; i < 2 * BITROWS; i++) {
      V b[8];
      for (int t = 0; t < 8; t++) b[t] = load_signed(bits[i / 2], 2 * t + i % 2);
#pragma GCC unroll 8
      for (int s = 0; s < 8; s++) {
        V a = load(KEYS->a2[r][i / 2].c + 16 * s + 8 * (i % 2));
#pragma GCC unroll 8
        for (int t = 0; t < 8; t++) sum[t - s + 7] = mlo(sum[t - s + 7], a, b[t]);
      }
    }
    for (int u = 0; u < 8; u++)
      d.c[r][u] = sub(reduce(lane_sum(sum[u + 7])), u ? reduce(lane_sum(sum[u - 1])) : 0);
  }
  return d;
}
// A_2 bits(p), if the bits are defined.
inline bool digest(Digest& d, const Poly* p) {
  for (int r = 0; r < RANK1; r++)
    for (u64 x : p[r].c)
      if (x >> 40) return false;
  Row bits[BITROWS];
  bit_planes(bits, p);
  d = hash_bits(bits);
  return true;
}
// A applied to COUNT vectors of ROWS elements. Their NTT is kept.
template <int COUNT, class T>
inline void commit(Poly* out, Hat* hat, const T* rows) {
  constexpr int STEP = COUNT % 2 ? 1 : 2;
  std::vector<MixedSum> sum(RANK * COUNT);
  for (int s = 0; s < N1; s++) {
    for (int j = 0; j < COUNT; j++)
      for (int i = ROWS * j + N2 * s; i < ROWS * j + N2 * (s + 1); i++) hat[i] = ntt(rows[i]);
    for (int group = 0; group < 2; group++)
      for (int j = 0; j < COUNT; j += STEP)
        for (int v = 0; v < VECS; v++) {
          auto part = [&](int y, int k) -> ProductSum& {
            return sum[RANK * (j + y) + 3 * group + k / 2].s[k % 2];
          };
          V lo[STEP][6], hi[STEP][6];
          for (int y = 0; y < STEP; y++)
            for (int k = 0; k < 6; k++) lo[y][k] = part(y, k).lo[v], hi[y][k] = part(y, k).hi[v];
          for (int t = 0; t < N2; t++)
            for (int y = 0; y < STEP; y++) {
              V x = load(hat[ROWS * (j + y) + N2 * s + t].c + 8 * v);
              for (int k = 0; k < 6; k++) {
                V a = load(KEYS->a[s][group][v][t][k]);
                lo[y][k] = mlo(lo[y][k], a, x), hi[y][k] = mhi(hi[y][k], a, x);
              }
            }
          for (int y = 0; y < STEP; y++)
            for (int k = 0; k < 6; k++) part(y, k).lo[v] = lo[y][k], part(y, k).hi[v] = hi[y][k];
        }
  }
  for (int i = 0; i < RANK * COUNT; i++) out[i] = sum[i].value();
}
inline Poly symbol_of(const Body& o, const Instance& x) {
  return combine(x.reader, o.cell, CELLS) + combine(x.reader + CELLS, o.z, ROWS);
}

enum Failure : u32 {
  DIGESTS = 1,
  NORMS = 2,
  TEST = 4,
  SUM1 = 8,
  SUM_CT = 16,
  SUM2 = 32,
  SUM_LAST = 64,
  OPEN_A = 128,
  OPEN_POINT = 256,
  OPEN_THETA = 512,
  LOOSE = 1024,
  CAPS = 2048,
  FORMAT = 4096
};

// The conditions of (N) and of tightness on the cells alone.
inline u32 check_cells(const Body& o) {
  u32 bad = 0;
  u64 first = o.group_norm2(FIRST), second = o.group_norm2(SECOND), low = o.group_norm2(LOW),
      tops = o.group_norm2(TOPS);
  if (first + second + low + tops > SC2) return NORMS;
  if (first > FIRST_CAP || second > SECOND_CAP || 2 * tops > ST) bad |= LOOSE;
  for (int m = 0; m < CELLS; m++)
    if (LAYOUT.cell[m].group == LOW)
      for (i16 c : o.cell[m].c)
        if (std::abs(c) > (int)LOW_CAP) bad |= LOOSE;
  i64 x[DEG], co[32][4];
  for (int f = 0; f < BLOCKS; f++) {
    o.integers(x, AT_H + f);
    u128 norm = 0;
    for (i64 c : x) norm += (u128)((__int128)c * c);
    if (norm > (u128)H_BOUND * H_BOUND) bad |= NORMS;
    if (BLOCK[f].bits ? x[0] != (i64)BLOCK[f].bound2 : x[0] > (i64)BLOCK[f].bound2) bad |= NORMS;
    if (x[0] < 0) bad |= LOOSE;
  }
  for (int m = 0; m < Y_ELEMS; m++) {
    o.integers(x, AT_Y + m);
    unpack_coordinates<i64>(co, x, iplus, iminus);
    for (auto& e : co)
      for (i64 c : e)
        if ((u64)std::abs(c) > ETA) bad |= NORMS;
  }
  return bad;
}

// What a parent reuses from the check of a child.
struct Opened {
  Poly p[4][RANK1];
  K psi1[32 * PSI1_ELEMS];
};

// 0 if the body is tight, LOOSE if it is only valid, and otherwise the checks that fail.
inline u32 check_body(const Body& o, const Instance& x, Opened& open) {
  u32 bad = check_cells(o);
  u64 z2 = 0;
  for (auto& row : o.z)
    for (i64 c : row.c) z2 += std::abs(c) >> 16 ? BETA2 + 1 : c * c;
  if (z2 > BETA2) bad |= NORMS;
  if (z2 > BETA_TIGHT2) bad |= LOOSE;
  if (bad & NORMS) return bad;  // the products below are exact on short bodies only
  for (int i = 0; i < 4; i++) {
    hash_cells(open.p[i], o.cell, LAYOUT.message_begin(i), LAYOUT.message_end[i]);
    for (int r = 0; r < RANK1 && i; r++) open.p[i][r] += open.p[i - 1][r];
    Digest d;
    if (!digest(d, open.p[i]) || !(d == x.tok.d[i])) bad |= DIGESTS;
  }
  static thread_local std::vector<Poly> value(VALUES);
  for (int v = 0; v < VALUES; v++) value[v] = o.value(v, x);
  K y[32 * Y_ELEMS], psi2[32 * PSI2_ELEMS], *psi1 = open.psi1, w[PSI2];
  for (int m = 0; m < Y_ELEMS; m++) unpack(y + 32 * m, value[AT_Y + m]);
  for (int m = 0; m < PSI1_ELEMS; m++) unpack(psi1 + 32 * m, value[AT_PSI1 + m]);
  for (int m = 0; m < PSI2_ELEMS; m++) unpack(psi2 + 32 * m, value[AT_PSI2 + m]);
  const Coefficients& pub = x.tok.pub;
  // (P)
  K left, right;
  for (int t = 0; t < OUTPUTS; t++) left += y[t] * x.theta_power[t];
  for (int j = 0; j < COLS; j++) right += pair(value[AT_VP + j], x.a_hat[j]);
  if (left != right) bad |= TEST;
  // (S)
  left = K(), right = pub.kappa0;
  for (int t = 0; t < N1; t++) left += psi1[t];
  for (int f = 0; f < BLOCKS; f++) right += pair(value[AT_H + f], x.omega_block[f]);
  for (int j = 0; j < 4; j++)
    for (int r = 0; r < RANK; r++)
      right -= pair(value[AT_U + RANK * j + r], x.gamma_a[j / 2][r]) * x.wt_factor(j);
  if (left != right) bad |= SUM1;
  for (int a = 0; a < 4; a++)
    if (psi1[N1 + a].c[0] != pub.kappa_ct[a]) bad |= SUM_CT;
  left = right = K();
  lagrange<PSI1>(w, x.r1);
  for (int t = 0; t < NODES2; t++) left += psi2[t];
  for (int t = 0; t < PSI1; t++) right += w[t] * psi1[t];
  if (left != right) bad |= SUM2;
  left = right = K();
  lagrange<PSI2>(w, x.r2);
  for (int t = 0; t < PSI2; t++) left += w[t] * psi2[t];
  for (int j = 0; j < COLS; j++)
    right += pair(value[AT_V + j], pub.lambda[j] + pub.omega[j] * value[AT_V + j]);
  if (left != right) bad |= SUM_LAST;
  // (O)
  static thread_local std::vector<Hat> hat(ROWS);
  Poly az[RANK];
  commit<1>(az, hat.data(), o.z);
  Hat c[COLS];
  for (int j = 0; j < COLS; j++) c[j] = ntt(x.c[j]);
  auto folded = [&](int first, int stride) {
    MixedSum s;
    for (int j = 0; j < COLS; j++) s.add(widen(value[first + stride * j]), c[j]);
    return s.value();
  };
  for (int r = 0; r < RANK; r++)
    if (az[r] != folded(AT_U + r, RANK)) bad |= OPEN_A;
  K g[ROWS];
  for (int i = 0; i < ROWS; i++) g[i] = x.g1[i / N2] * x.g2[i % N2];
  if (combine(g, o.z, ROWS) != folded(AT_V, 1)) bad |= OPEN_POINT;
  if (combine(x.b_theta, o.z, ROWS) != folded(AT_VP, 1)) bad |= OPEN_THETA;
  return bad;
}

// The instance of a node, from its header, its digests and the instances of its children.
inline void validate_node(Instance& out, const Header& h, const Digest* d, const Instance* const* children) {
  h.state(out.tok.state);
  std::copy(d, d + 4, out.tok.d);
  out.tok.height = h.height(), out.tok.size = h.size(), out.tok.symbol = Poly{}, out.tok.cut = false;
  out.derive();
  static thread_local std::unique_ptr<System> system(new System);
  system->weigh(h, out, children);
  system->coefficients(out.tok.pub);
}

// ---- Trees ----

// A header as it travels. The computed fields of an expanded slot are left out, the token of a
// cut is sent in full, and the base token is named.
struct Record {
  enum Kind : u8 { BASE_SLOT, EXPANDED, CUT };
  Input x;
  u8 retry;
  struct {
    Kind kind;
    u32 index;                     // of an earlier record, if expanded
    Digest d[4];                   // if expanded
    Poly symbol;                   // if expanded, with symbols
    std::shared_ptr<Token> token;  // if cut
  } slot[2];

  // The oracle sees 41 bits of a residue and half of each omega_j, so nothing else may vary.
  bool well_formed() const {
    auto reduced = [](const u64* x, int n) { return std::all_of(x, x + n, [](u64 c) { return c < q; }); };
    bool ok = reduced(x.image.c, DEG);
    for (auto& s : slot) {
      if (s.kind == EXPANDED && SYMBOLS) ok &= reduced(s.symbol.c, DEG);
      if (s.kind > CUT || (s.kind == CUT && !s.token)) return false;
      if (s.kind != CUT) continue;
      const Token& t = *s.token;
      ok &= reduced(t.pub.lambda[0].c, COLS * DEG) && reduced(t.pub.omega[0].c, COLS * DEG) &&
            reduced(t.pub.kappa0.c, 4) && reduced(t.pub.kappa_ct, 4) && t.pub.base <= 1 &&
            (!SYMBOLS || reduced(t.symbol.c, DEG));
      for (auto& w : t.pub.omega) ok &= w == fixed_poly(w.c);
      for (auto& d : t.d) ok &= d.fits();
      ok &= t.height >= -1 && t.height <= HEIGHT_CAP && t.size >= 1 && t.size <= SIZE_CAP;
    }
    return ok;
  }
};
// A mergeable proof. The last record is the header of the top node.
struct Proof {
  std::vector<Record> records;
  Digest d[4];
  Body body;
};

const Instance& base_instance();

// Works from the bottom up. Instances are kept by record and digests, so that a repeated subtree
// is validated once.
struct Verifier {
  using Name = std::pair<u32, std::string>;
  std::map<Name, std::shared_ptr<Instance>> known;
  int validated = 0;
  u32 failure = FORMAT;  // why a node was refused

  // The header of a record, and the instances of its two tokens.
  bool expand(const Proof& p, u32 index, Header& h, std::shared_ptr<Instance>* child, int depth = 0) {
    const Record& rec = p.records[index];
    if (depth > HEIGHT_CAP) return failure = CAPS, false;  // the top is at least this high
    if (!rec.well_formed()) return false;
    h.id = PREIMAGE_ID, h.x = rec.x, h.retry = rec.retry;
    for (int I = 0; I < 2; I++) {
      auto& s = rec.slot[I];
      if (s.kind == Record::EXPANDED) {
        if (s.index >= index || !(child[I] = node(p, s.index, s.d, depth + 1))) return false;
        if (child[I]->tok.size > SIZE_CAP) return failure = CAPS, false;  // sizes must not wrap
      } else if (s.kind == Record::CUT) {
        child[I] = std::make_shared<Instance>();
        child[I]->tok = *s.token, child[I]->tok.cut = true;
        child[I]->derive();
      } else {
        child[I] = std::shared_ptr<Instance>(std::shared_ptr<Instance>(), (Instance*)&base_instance());
      }
      h.tok[I] = child[I]->tok;
      if (SYMBOLS && s.kind == Record::EXPANDED) h.tok[I].symbol = s.symbol;
    }
    return true;
  }
  std::shared_ptr<Instance> node(const Proof& p, u32 index, const Digest* d, int depth = 0) {
    for (int i = 0; i < 4; i++)
      if (!d[i].fits()) return nullptr;
    Name name(index, std::string((const char*)d, 4 * sizeof(Digest)));
    if (auto it = known.find(name); it != known.end()) return it->second;
    auto h = std::make_unique<Header>();
    std::shared_ptr<Instance> child[2], out = std::make_shared<Instance>();
    if (!expand(p, index, *h, child, depth)) return nullptr;
    const Instance* c[2] = {child[0].get(), child[1].get()};
    validate_node(*out, *h, d, c);
    validated++;
    return known[name] = out;
  }
};

// 0 if the proof is accepted. The instance of the top node and the opened values are returned
// for a merge.
inline u32 verify(const Proof& p, std::shared_ptr<Instance>& top, Opened& open) {
  Verifier v;
  if (p.records.empty() || !(top = v.node(p, p.records.size() - 1, p.d))) return v.failure;
  u32 bad = check_body(p.body, *top, open);
  if (top->tok.height > HEIGHT_CAP || top->tok.size > SIZE_CAP) bad |= CAPS;
  return bad;
}
inline u32 verify(const Proof& p) {
  std::shared_ptr<Instance> top;
  auto open = std::make_unique<Opened>();
  return verify(p, top, *open);
}
