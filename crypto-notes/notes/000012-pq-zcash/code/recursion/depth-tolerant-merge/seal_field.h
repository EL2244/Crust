// Tools of the final proof: GF(2^128), its Reed-Solomon code, Merkle trees and the transcript.
#pragma once
#include "base.h"
extern "C" void blake3_hash_many(const uint8_t* const* inputs, size_t num_inputs, size_t blocks,
                                 const uint32_t key[8], uint64_t counter, bool increment_counter,
                                 uint8_t flags, uint8_t flags_start, uint8_t flags_end, uint8_t* out);

// ---- The field F_2[w] / (w^128 + w^7 + w^2 + w + 1), singly and four elements to a vector.
struct alignas(16) G {
  __m128i v;
  G() : v(_mm_setzero_si128()) {}
  G(__m128i x) : v(x) {}
  explicit G(u64 lo, u64 hi = 0) : v(_mm_set_epi64x(hi, lo)) {}
  G operator+(G o) const { return _mm_xor_si128(v, o.v); }
  G operator*(G o) const {
    __m128i lo = _mm_clmulepi64_si128(v, o.v, 0), hi = _mm_clmulepi64_si128(v, o.v, 0x11);
    __m128i mid = _mm_xor_si128(_mm_clmulepi64_si128(v, o.v, 1), _mm_clmulepi64_si128(v, o.v, 0x10));
    lo = _mm_xor_si128(lo, _mm_slli_si128(mid, 8)), hi = _mm_xor_si128(hi, _mm_srli_si128(mid, 8));
    const __m128i p = _mm_set_epi64x(0, 0x87);
    __m128i t = _mm_clmulepi64_si128(hi, p, 1);
    hi = _mm_xor_si128(hi, _mm_srli_si128(t, 8)), lo = _mm_xor_si128(lo, _mm_slli_si128(t, 8));
    return _mm_xor_si128(lo, _mm_clmulepi64_si128(hi, p, 0));
  }
  G& operator+=(G o) { return *this = *this + o; }
  G& operator*=(G o) { return *this = *this * o; }
  bool zero() const { return _mm_testz_si128(v, v); }
  bool operator==(G o) const { return (*this + o).zero(); }
  u64 half(int h) const { return h ? _mm_extract_epi64(v, 1) : _mm_extract_epi64(v, 0); }
};
typedef vector<G> GV;
typedef __m512i G4;
const G G1(1);
static G g_monomial(int k) { return k < 64 ? G(1ULL << k) : G(0, 1ULL << (k - 64)); }
static G g_pow(G a, U e) {
  G r = G1;
  for (; e; e >>= 1, a *= a)
    if (e & 1) r *= a;
  return r;
}
static G g_inv(G a) { return g_pow(a, ~(U)1); }
static inline G4 g4_load(const G* p) { return _mm512_loadu_si512(p); }
static inline void g4_store(G* p, G4 x) { _mm512_storeu_si512(p, x); }
static inline G4 g4_all(G a) { return _mm512_broadcast_i32x4(a.v); }
static inline G4 g4_add(G4 a, G4 b) { return _mm512_xor_si512(a, b); }
struct G4Sum {  // a sum of products, reduced once at the end
  G4 lo = _mm512_setzero_si512(), mid = lo, hi = lo;
  inline void mac(G4 a, G4 b) {
    lo = g4_add(lo, _mm512_clmulepi64_epi128(a, b, 0));
    hi = g4_add(hi, _mm512_clmulepi64_epi128(a, b, 0x11));
    mid = _mm512_ternarylogic_epi64(mid, _mm512_clmulepi64_epi128(a, b, 1),
                                    _mm512_clmulepi64_epi128(a, b, 0x10), 0x96);
  }
  inline G4 reduce() const {
    const G4 p = _mm512_set1_epi64(0x87);
    G4 l = g4_add(lo, _mm512_bslli_epi128(mid, 8)), h = g4_add(hi, _mm512_bsrli_epi128(mid, 8));
    G4 t = _mm512_clmulepi64_epi128(h, p, 1);
    h = g4_add(h, _mm512_bsrli_epi128(t, 8));
    return _mm512_ternarylogic_epi64(l, _mm512_bslli_epi128(t, 8), _mm512_clmulepi64_epi128(h, p, 0), 0x96);
  }
  G total() const {
    G x[4];
    g4_store(x, reduce());
    return x[0] + x[1] + x[2] + x[3];
  }
};
static inline G4 g4_mul(G4 a, G4 b) {
  G4Sum s;
  s.mac(a, b);
  return s.reduce();
}
static G g_dot(const G* a, const G* b, size_t n) {
  G4Sum s;
  size_t i = 0;
  for (; i + 4 <= n; i += 4) s.mac(g4_load(a + i), g4_load(b + i));
  G t = s.total();
  for (; i < n; i++) t += a[i] * b[i];
  return t;
}
// out[i] = a[i] + z * (a[i] + b[i])
static void g_fold(const G* a, const G* b, G z, G* out, size_t n) {
  size_t i = 0;
  for (; i + 4 <= n; i += 4) {
    G4 x = g4_load(a + i);
    g4_store(out + i, g4_add(x, g4_mul(g4_all(z), g4_add(x, g4_load(b + i)))));
  }
  for (; i < n; i++) out[i] = a[i] + z * (a[i] + b[i]);
}
// eq(r, x) for all x below 2^n; r[j] goes with bit j of x
static GV g_eq(const G* r, int n) {
  GV e((size_t)1 << n);
  e[0] = G1;
  for (int j = 0; j < n; j++)
    for (size_t i = 0; i < (size_t)1 << j; i++)
      e[i + ((size_t)1 << j)] = e[i] * r[j], e[i] += e[i + ((size_t)1 << j)];
  return e;
}
struct LinearMap {  // an F_2-linear map of the field, by tables on bytes
  G t[16][256];
  explicit LinearMap(const G* image) {  // image[k] of w^k
    for (int b = 0; b < 16; b++)
      for (int k = 0; k < 8; k++)
        for (int i = 0; i < 1 << k; i++) t[b][(1 << k) + i] = t[b][i] + image[8 * b + k];
  }
  G operator()(G a) const {
    const u8* x = (const u8*)&a;
    G r;
    for (int b = 0; b < 16; b++) r += t[b][x[b]];
    return r;
  }
};

// ---- The code. Position p is the point sum of beta_j over the bits j of p, for a Cantor basis:
// beta_0 = 1 and beta_j^2 + beta_j = beta_{j-1}. Basis polynomial i has at position p the value
// prod of point(p >> j) over the bits j of i, and degree i.
static G cantor_low[1 << 12], cantor_high[1 << 12];
static inline G code_point(u64 p) { return cantor_low[p & 4095] + cantor_high[p >> 12]; }
static void setup_code() {
  if (!cantor_low[1].zero()) return;
  // Gaussian elimination on x -> x^2 + x, keeping preimages
  G img[128], pre[128], beta[24];
  int pivot[128], rank = 0;
  auto bit = [](G a, int k) { return a.half(k / 64) >> k % 64 & 1; };
  for (int k = 1; k < 128; k++) {
    G x = g_monomial(k), y = x * x + x;
    for (int j = 0; j < rank; j++)
      if (bit(y, pivot[j])) y += img[j], x += pre[j];
    int p = 0;
    while (!bit(y, p)) p++;
    img[rank] = y, pre[rank] = x, pivot[rank++] = p;
  }
  beta[0] = G1;
  for (int i = 1; i < 24; i++) {
    G y = beta[i - 1], x;
    for (int j = 0; j < rank; j++)
      if (bit(y, pivot[j])) y += img[j], x += pre[j];
    assert(y.zero());
    beta[i] = x;
  }
  for (int d = 1; d < 4096; d++) {
    cantor_low[d] = cantor_low[d & (d - 1)] + beta[__builtin_ctz(d)];
    cantor_high[d] = cantor_high[d & (d - 1)] + beta[12 + __builtin_ctz(d)];
  }
}
// the row of the generator matrix at position p: Enc f [p] = <row, f>
static GV code_row(u64 p, int mu) {
  GV e((size_t)1 << mu);
  e[0] = G1;
  for (int j = 0; j < mu; j++) {
    G s = code_point(p >> j);
    for (size_t i = 0; i < (size_t)1 << j; i++) e[i + ((size_t)1 << j)] = e[i] * s;
  }
  return e;
}
// In place, coefficients to values at positions base..base+2^mu; a[i * groups + g] holds 4 columns.
static void code_fft(G4* a, int mu, int groups, u64 base) {
  for (int k = mu - 1; k >= 0; k--)
    for (size_t s = 0; s < (size_t)1 << mu; s += (size_t)2 << k) {
      G4 t = g4_all(code_point((base + s) >> k));
      G4 *x = a + s * groups, *y = x + ((size_t)groups << k);
      for (size_t i = 0; i < (size_t)groups << k; i++) {
        x[i] = g4_add(x[i], g4_mul(t, y[i]));
        y[i] = g4_add(y[i], x[i]);
      }
    }
}

// ---- Keyed BLAKE3, one key for each use.
struct HashKey {
  alignas(32) u8 k[32];
  explicit HashKey(int domain) { Oracle(domain).add("key", 3).get(k, 32); }
  void hash(const void* in, size_t n, u8* out, size_t len) const {
    blake3_hasher h;
    blake3_hasher_init_keyed(&h, k);
    blake3_hasher_update(&h, in, n);
    blake3_hasher_finalize(&h, out, len);
  }
  // the first 32 bytes of hash() on n inputs of up to 16 blocks, which lie one after another
  void many(const u8* in, size_t n, size_t blocks, u8* out) const {
    const u8* p[256];
    for (size_t i = 0; i < n; i += 256) {
      size_t c = std::min<size_t>(256, n - i);
      for (size_t j = 0; j < c; j++) p[j] = in + (i + j) * blocks * 64;
      blake3_hash_many(p, c, blocks, (const uint32_t*)k, 0, false, 16, 1, 2 | 8, out + 32 * i);
    }
  }
};
static const HashKey KEY_SEAL(D_SEAL), KEY_LEAF(D_TREE_LEAF), KEY_NODE(D_TREE_NODE);
const int TV = 27;  // bytes in a tree value
typedef array<u8, TV> TreeValue;
static TreeValue tree_node(const TreeValue& a, const TreeValue& b) {
  u8 in[64] = {0};
  memcpy(in, a.data(), TV), memcpy(in + 32, b.data(), TV);
  TreeValue o;
  KEY_NODE.hash(in, 64, o.data(), TV);
  return o;
}
static TreeValue tree_leaf(const G* values, int columns) {  // padded with zeros to four columns
  GV in((columns + 3) / 4 * 4);
  std::copy(values, values + columns, in.begin());
  TreeValue o;
  KEY_LEAF.hash(in.data(), 16 * in.size(), o.data(), TV);
  return o;
}
// An oracle: columns of length 2^mu, encoded on 2^depth positions.
struct Tree {
  int mu, depth, columns;
  const G* msg;              // column c is msg[c << mu ...]
  vector<vector<u8>> level;  // values in slots of 32 bytes, the last five of them zero
  bool spoiled;              // tests: the first column is wrong at odd positions
  Tree(const G* m, int cols, int mu_, int depth_, bool spoil = false)
      : mu(mu_), depth(depth_), columns(cols), msg(m), spoiled(spoil) {
    int groups = (cols + 3) / 4;
    size_t k = (size_t)1 << mu;
    G4* src = (G4*)aligned_alloc(64, 128 * k * groups);
    G4* buf = src + k * groups;
    memset((void*)src, 0, 64 * k * groups);
    for (int c = 0; c < cols; c++)
      for (size_t i = 0; i < k; i++) ((G*)src)[i * groups * 4 + c] = msg[c * k + i];
    level.resize(depth + 1);
    level[0].resize((size_t)32 << depth);
    for (size_t base = 0; base < (size_t)1 << depth; base += k) {
      memcpy((void*)buf, src, 64 * k * groups);
      code_fft(buf, mu, groups, base);
      for (size_t i = 1; i < k && spoiled; i += 2) *(G*)(buf + i * groups) += G1;
      KEY_LEAF.many((u8*)buf, k, groups, &level[0][32 * base]);
    }
    free(src);
    for (int l = 0; l <= depth; l++) {
      size_t n = (size_t)1 << (depth - l);
      for (size_t i = 0; i < n; i++) memset(&level[l][32 * i + TV], 0, 32 - TV);
      if (l == depth) break;
      level[l + 1].resize(16 * n);
      KEY_NODE.many(level[l].data(), n / 2, 1, level[l + 1].data());
    }
  }
  TreeValue value(int l, size_t i) const {
    TreeValue o;
    memcpy(o.data(), &level[l][32 * i], TV);
    return o;
  }
  GV leaf(u64 p) const {
    GV row = code_row(p, mu), o(columns);
    for (int c = 0; c < columns; c++) o[c] = g_dot(row.data(), msg + ((size_t)c << mu), row.size());
    if (spoiled && p % 2) o[0] += G1;
    return o;
  }
};

// ---- The transcript, for prover and verifier alike. Messages wait in a buffer, and one call
// adds them to the state. A second call, with the nonce, answers 32 work bits, the next state
// and the challenges.
struct Transcript {
  bool prover;
  const char* refused = 0;  // the first check that failed
  vector<u8> bytes, pending;
  size_t pos = 0;
  u8 state[32] = {0};
  blake3_hasher out;
  u64 seek = 0;
  std::map<std::string, size_t> sizes;  // bytes by step, for the reports
  const char* step = "";
  int idle = -1;                                    // tests: see SealCheat
  vector<std::pair<size_t, array<u8, 32>>> arrows;  // tests: bytes read so far, and the state
  vector<std::pair<size_t, size_t>> openings;       // tests: where the openings lie in the proof
  vector<int> work_bits;                            // tests: the work bits of the arrows that have some
  vector<vector<u64>> drawn;                        // tests: the positions in each tree
  void refuse(const char* name) {
    if (!refused) refused = name;
  }
  explicit Transcript(bool p) : prover(p) {}
  void absorb(const void* p, size_t n) { pending.insert(pending.end(), (u8*)p, (u8*)p + n); }
  void raw(void* p, size_t n) {  // to or from the proof, outside the chain of states
    sizes[step] += n;
    if (prover) bytes.insert(bytes.end(), (u8*)p, (u8*)p + n);
    else if (n > bytes.size() - pos) refuse("length"), memset(p, 0, n);
    else memcpy(p, &bytes[pos], n), pos += n;
  }
  void msg(void* p, size_t n) { raw(p, n), absorb(p, n); }
  void msg(G* x, size_t n = 1) { msg((void*)x, 16 * n); }
  void msg(K* x, size_t n = 1) {
    for (size_t i = 0; i < 3 * n; i++) {
      u64& v = x[i / 3].a[i % 3];
      if (!prover) v = 0;
      msg((void*)&v, 6);
      if (v >= q) refuse("field value"), v = 0;
    }
  }
  void arrow(int work = 0) {
    vector<u8> in(33);
    memcpy(&in[1], state, 32);
    in.insert(in.end(), pending.begin(), pending.end());
    pending.clear();
    KEY_SEAL.hash(in.data(), in.size(), state, 32);
    u8 call[64] = {1};
    memcpy(call + 1, state, 32);
    u32 nonce = 0, mask = (1u << work) - 1;
    if (work && prover && idle--) nonce = grind(call, mask);
    if (work) raw(&nonce, 4), work_bits.push_back(work);
    memcpy(call + 33, &nonce, 4);
    blake3_hasher_init_keyed(&out, KEY_SEAL.k);
    blake3_hasher_update(&out, call, 64);
    u8 head[64];
    blake3_hasher_finalize(&out, head, 64);
    u32 w;
    memcpy(&w, head, 4);
    if (w & mask) refuse("work");
    memcpy(state, head + 32, 32);
    seek = 64;
    arrows.push_back({pos, {}}), memcpy(arrows.back().second.data(), state, 32);
  }
  static u32 grind(const u8* call, u32 mask) {
    static u8 in[256][64], o[256][32];
    for (auto& x : in) memcpy(x, call, 64);
    for (u32 n = 0;; n += 256) {
      for (u32 j = 0; j < 256; j++) {
        u32 v = n + j;
        memcpy(in[j] + 33, &v, 4);
      }
      KEY_SEAL.many(in[0], 256, 1, o[0]);
      for (u32 j = 0; j < 256; j++)
        if (!(*(u32*)o[j] & mask)) return n + j;
    }
  }
  void draw(void* p, size_t n) { blake3_hasher_finalize_seek(&out, seek, (u8*)p, n), seek += n; }
  G binary() {
    G x;
    draw(&x, 16);
    return x;
  }
  GV binary(int n) {
    GV x(n);
    draw(x.data(), 16 * n);
    return x;
  }
  K ext() {
    K x;
    for (auto& v : x.a) do {
        v = 0;
        draw(&v, 6);
      } while (v >= q);
    return x;
  }
  u64 position(int depth) {
    u32 v;
    draw(&v, 4);
    return v & ((1u << depth) - 1);
  }
  // Sends or checks the leaves at the positions, with the tree values that their paths need.
  vector<GV> open(const Tree* t, const TreeValue& root, const vector<u64>& at, int columns, int depth) {
    size_t from = pos;
    drawn.push_back(at);
    std::map<u64, GV> leaves;
    std::map<u64, TreeValue> known;
    for (u64 p : at) leaves[p];
    for (auto& [p, v] : leaves) {
      v = prover ? t->leaf(p) : GV(columns);
      raw(v.data(), 16 * columns);
      known[p] = tree_leaf(v.data(), columns);
    }
    for (int l = 0; l < depth; l++) {
      std::map<u64, TreeValue> up;
      for (auto& [p, v] : known) {
        if (up.count(p / 2)) continue;
        TreeValue s;
        auto it = known.find(p ^ 1);
        if (it != known.end()) s = it->second;
        else {
          if (prover) s = t->value(l, p ^ 1);
          raw(s.data(), TV);
        }
        up[p / 2] = p & 1 ? tree_node(s, v) : tree_node(v, s);
      }
      known.swap(up);
    }
    if (known[0] != root) refuse("root");
    openings.push_back({from, pos});
    vector<GV> o;
    for (u64 p : at) o.push_back(leaves[p]);
    return o;
  }
};
