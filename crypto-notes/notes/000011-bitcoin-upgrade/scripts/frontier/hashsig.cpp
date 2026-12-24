// Stateless hash-based signatures on SHA-256, with 16-byte nodes and run-time parameters.
//
//   g++ -O3 -mavx2 -mbmi2 hashsig.cpp -o hashsig          eight SHA-256 lanes
//   g++ -O3 -fno-tree-vectorize hashsig.cpp -o hashsig    portable, one lane
//   ./hashsig bench|test|vector|count h d w l sum k t m
//
// h, d   hypertree height and layers; layer heights differ by at most one
// w, l   length and number of the Winternitz chains
// sum    0 for SLH-DSA's checksum, or else the digit sum of WOTS+C, in Kudinov and Nick's format
//        (ePrint 2025/2203, section 5)
// k, t   secrets revealed by the few-time signature, and its total number of leaves
// m      0 for FORS, or else the authentication nodes allowed in Abri and Katz's PORS+FP
//        (ePrint 2025/2069)
//
// SLH-DSA-SHA2-128s is "63 7 16 35 0 14 57344 0". Keys are fixed test keys.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
typedef uint32_t u32;
typedef uint64_t u64;
typedef array<u32, 4> Node;
typedef vector<u32> Words;  // signatures are held as big-endian 32-bit words
#define INLINE static inline __attribute__((always_inline))

#ifdef __AVX2__
const int LANES = 8;
typedef u32 V __attribute__((vector_size(32)));
const V IOTA = {0, 1, 2, 3, 4, 5, 6, 7};
#define LANE(v, i) (v)[i]
#else
const int LANES = 1;
typedef u32 V;
const V IOTA = 0;
#define LANE(v, i) (v)
#endif

// ---- Timing. A signature outlasts the quiet spells of a shared machine, so each phase of signing
// is charged at the rate of its fastest stretch of 1,024 compression calls. ----

double now() { return chrono::duration<double, milli>(chrono::steady_clock::now().time_since_epoch()).count(); }
enum { OTHER, PORS_SEARCH, WOTS_SEARCH, FTS_LEAVES, FTS_NODES, HYPERTREE, PHASES };
struct { double calls, ms, best = 1e30; } spent[PHASES];
u64 calls, wots_trials, pors_trials;
int phase;
__attribute__((noinline)) void enter(int next) {
  static double last = now();
  double ms = now() - last;
  auto &s = spent[phase];
  if (calls == 1024) s.best = min(s.best, ms / 1024);
  s.calls += calls, s.ms += ms, last += ms, calls = 0, phase = next;
}
double charge(int p) { return min(spent[p].ms, spent[p].calls * spent[p].best); }

// ---- SHA-256, on one word (T = u32) or a vector of words (T = V) ----

const u32 IV[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
const u32 RC[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

template <class T> INLINE T ror(T x, int n) { return x >> n | x << (32 - n); }
template <class T> INLINE void rounds(T *s, T *x) {
  if (++calls == 1024) enter(phase);
  T a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7];
#pragma GCC unroll 64
  for (int i = 0; i < 64; i++) {
    if (i >= 16) {
      T p = x[(i + 1) & 15], q = x[(i + 14) & 15];
      x[i & 15] += (ror(p, 7) ^ ror(p, 18) ^ p >> 3) + x[(i + 9) & 15] + (ror(q, 17) ^ ror(q, 19) ^ q >> 10);
    }
    T u = h + RC[i] + x[i & 15] + (g ^ (e & (f ^ g))) + (ror(e, 6) ^ ror(e, 11) ^ ror(e, 25));
    T v = (ror(a, 2) ^ ror(a, 13) ^ ror(a, 22)) + (b ^ ((a ^ b) & (b ^ c)));
    h = g, g = f, f = e, e = d + u, d = c, c = b, b = a, a = u + v;
  }
  s[0] += a, s[1] += b, s[2] += c, s[3] += d, s[4] += e, s[5] += f, s[6] += g, s[7] += h;
}
template <class T> __attribute__((noinline)) void compress(T *s, const T *block) {
  T x[16];
  copy_n(block, 16, x);
  rounds(s, x);
}
// Hash n words, continuing from a state that has absorbed "done" blocks.
template <class T> void sha256(T *out, const T *in, int n, const u32 *state = IV, int done = 0) {
  T x[48];
  int padded = (n + 18) / 16 * 16;
  for (int i = 0; i < padded; i++) x[i] = i < n ? in[i] : T{};
  x[n] += 0x80000000, x[padded - 1] += 512 * done + 32 * n;
  for (int i = 0; i < 8; i++) out[i] = T{} + state[i];
  for (int i = 0; i < padded; i += 16) compress(out, x + i);
}

// ---- The tweakable hash of FIPS 205, section 11.2.1 ----

int H, D, W, L, SUM, K, M, LOGW;
u32 T_LEAVES, seeded[8];
const int MAXL = 72, MAXK = 40;
#ifndef ACVP  // acvp.cpp sets the keys
const
#endif
Node sk_seed = {1, 2, 3, 4}, sk_prf = {5, 6, 7, 8}, pk_seed = {9, 10, 11, 12};
Node pk_root;
enum { CHAIN, WOTS_PK, TREE, FTS_TREE, FORS_ROOTS, WOTS_PRF, FTS_PRF, WOTS_DIGEST };
struct Place { u32 layer; u64 tree; };

// The message is n words. N is n if that is known at compile time and fits one block, or else 0.
template <int N, class T>
__attribute__((noinline)) void thash(T *out, Place p, u32 type, T a, T b, T c, const T *m, int n = N) {
  if (N) n = N;
  T x[N ? 16 : 4 * MAXL + 32], s[8];
  int padded = (n + 23) / 16 * 16;
  x[0] = T{} + u32(p.layer << 24 | p.tree >> 40), x[1] = T{} + u32(p.tree >> 8);
  x[2] = u32(p.tree << 24 | type << 16) | a >> 16;
  x[3] = a << 16 | b >> 16, x[4] = b << 16 | c >> 16, x[5] = c << 16 | m[0] >> 16;
  for (int i = 1; i < n; i++) x[5 + i] = m[i - 1] << 16 | m[i] >> 16;
  x[5 + n] = m[n - 1] << 16 | 0x8000;
  for (int i = 6 + n; i < padded; i++) x[i] = T{};
  x[padded - 1] += 8 * (86 + 4 * n);
  for (int i = 0; i < 8; i++) s[i] = T{} + seeded[i];
  if (N) rounds(s, x);
  else for (int i = 0; i < padded; i += 16) compress(s, x + i);
  for (int i = 0; i < 4; i++) out[i] = s[i];
}
template <class T> void secret(T *out, Place p, u32 type, T a, T b, T c) {
  for (int i = 0; i < 4; i++) out[i] = T{} + sk_seed[i];
  thash<4>(out, p, type, a, b, c, out);
}
INLINE void put(V *v, int j, const Node &x) { for (int i = 0; i < 4; i++) LANE(v[i], j) = x[i]; }
INLINE Node get(const V *v, int j) { return {LANE(v[0], j), LANE(v[1], j), LANE(v[2], j), LANE(v[3], j)}; }
INLINE Node take(const u32 *&s) { s += 4; return {s[-4], s[-3], s[-2], s[-1]}; }
void append(Words &s, const Node &x) { s.insert(s.end(), x.begin(), x.end()); }
int lg(u32 x) { return 31 - __builtin_clz(x); }
INLINE u32 bits(const u32 *x, int at, int n) {  // n <= 32; reads one word beyond the last bit
  return n ? (u64(x[at / 32]) << 32 | x[at / 32 + 1]) << at % 32 >> (64 - n) : 0;
}

// Hash n independent groups of ARITY nodes, the i-th with tree index index(i).
template <int ARITY, class F>
void hash_many(Node *out, const Node *in, int n, Place p, u32 type, u32 key, u32 height, F index) {
  for (int i = 0; i < n; i += LANES) {
    if (i == n - 1) {
      thash<4 * ARITY, u32>(out[i].data(), p, type, key, height, index(i), (const u32 *)(in + ARITY * i));
      break;
    }
    V x[4 * ARITY] = {}, c = {};
    int used = min(LANES, n - i);
    for (int j = 0; j < used; j++) {
      for (int a = 0; a < ARITY; a++) put(x + 4 * a, j, in[ARITY * (i + j) + a]);
      LANE(c, j) = index(i + j);
    }
    thash<4 * ARITY>(x, p, type, V{} + key, V{} + height, c, x);
    for (int j = 0; j < used; j++) out[i + j] = get(x, j);
  }
}

// ---- One-time signatures and the hypertree ----

// Advance chain i from step from[i] to step to[i]. The chains are laid end to end and cut into
// equal spans, one per lane (McNaughton's rule), so the cost is max(longest chain, total / lanes).
void chains(Node *x, int *from, const int *to, Place p, u32 key, int span = 0) {
  int end[MAXL + 1], total = 0, job[LANES] = {}, left[LANES] = {};
  for (int i = 0; i < L; i++) end[i] = total += to[i] - from[i], span = max(span, to[i] - from[i]);
  span = max(span, (total + LANES - 1) / LANES);
  V v[4] = {}, chain = {}, step = {};
  for (int time = 0, run; time < span; time += run) {
    run = span - time;
    for (int j = 0; j < LANES; j++) {
      int at = j * span + time, &i = job[j];
      if (!left[j] && at < total) {
        while (end[i] <= at) i++;
        left[j] = min(end[i] - at, span - time);
        put(v, j, x[i]), LANE(chain, j) = i, LANE(step, j) = from[i], from[i] += left[j];
      }
      if (left[j]) run = min(run, left[j]);
    }
    for (int i = 0; i < run; i++, step += 1) thash<4>(v, p, CHAIN, V{} + key, chain, step, v);
    for (int j = 0; j < LANES; j++) if (left[j] && !(left[j] -= run)) x[job[j]] = get(v, j);
  }
}
// Split into digits. WOTS+C accepts only if the unused bits are zero and the digits add up to SUM.
INLINE bool encode(int *digit, const Node &x) {
  int n = SUM ? L : 128 / LOGW, total = 0;
  if (x[3] & ((1u << (128 - n * LOGW)) - 1)) return false;
  u32 y[5] = {x[0], x[1], x[2], x[3], 0};
  for (int i = 0; i < n; i++) total += digit[i] = bits(y, i * LOGW, LOGW);
  for (int i = L - 1, c = n * (W - 1) - total; i >= n; i--, c >>= LOGW) digit[i] = c & (W - 1);
  return !SUM || total == SUM;
}
template <class T> void wots_digest(T *out, const Node &x, T counter, Place p, u32 key) {
  T m[8] = {T{} + x[0], T{} + x[1], T{} + x[2], T{} + x[3], counter};
  thash<8>(out, p, WOTS_DIGEST, T{} + key, T{}, T{}, m);
}

void wots_sign(Words &sig, const Node &msg, Place p, u32 key) {
  int digit[MAXL], zero[MAXL] = {};
  enter(WOTS_SEARCH);
  bool found = !SUM && encode(digit, msg);
  for (u32 c = 0; !found; c += LANES, wots_trials += LANES) {
    V v[4];
    wots_digest(v, msg, IOTA + c, p, key);
    for (int j = 0; j < LANES && !found; j++) if ((found = encode(digit, get(v, j)))) sig.push_back(c + j);
  }
  enter(HYPERTREE);
  Node x[MAXL];
  for (int i = 0; i < L; i++) secret<u32>(x[i].data(), p, WOTS_PRF, key, i, 0);
  chains(x, zero, digit, p, key);
  for (int i = 0; i < L; i++) append(sig, x[i]);
}
// Build a balanced tree over x, whose first leaf has index base, and append one leaf's path.
Node merkle(Words &sig, Node *x, int height, u32 base, u32 leaf, Place p, u32 type, u32 key) {
  for (int z = 1; z <= height; z++, leaf >>= 1) {
    append(sig, x[leaf ^ 1]);
    hash_many<2>(x, x, 1 << (height - z), p, type, key, z, [&](int i) { return (base >> z) + i; });
  }
  return x[0];
}
int layer_height(int layer) { return (H + D - 1 - layer) / D; }
Node xmss(Words &sig, Place p, u32 leaf) {
  int height = layer_height(p.layer);
  vector<Node> x((1 << height) + LANES);
  for (u32 i = 0; i < 1u << height; i += LANES) {
    V v[4 * MAXL], key = IOTA + i;
    for (int c = 0; c < L; c++) {
      secret(v + 4 * c, p, WOTS_PRF, key, V{} + c, V{});
      for (int s = 0; s < W - 1; s++) thash<4>(v + 4 * c, p, CHAIN, key, V{} + c, V{} + s, v + 4 * c);
    }
    thash<0>(v, p, WOTS_PK, key, V{}, V{}, v, 4 * L);
    for (int j = 0; j < LANES; j++) x[i + j] = get(v, j);
  }
  return merkle(sig, x.data(), height, 0, leaf, p, TREE, 0);
}

// ---- Message hashing ----

struct Choice { u64 tree; u32 key, leaf[MAXK]; };
u64 low(u64 x, int n) { return n >= 64 ? x : x & ((u64(1) << n) - 1); }

Choice fors_choice(const u32 *r, const u32 *msg) {  // H_msg of FIPS 205
  int a = lg(T_LEAVES / K), h0 = layer_height(0);
  int at = (K * a + 7) / 8, tree_bytes = (H - h0 + 7) / 8, key_bytes = (h0 + 7) / 8;
  u32 x[20], y[33] = {};
  for (int i = 0; i < 4; i++) x[i] = r[i], x[4 + i] = pk_seed[i], x[8 + i] = pk_root[i];
#ifdef ACVP  // the message has any length, and is given as this hash
  copy_n(msg, 8, x + 8);
#else
  copy_n(msg, 8, x + 12);
  sha256(x + 8, x, 20);
#endif
  for (int i = 0; 32 * i < at + tree_bytes + key_bytes; i++) x[16] = i, sha256(y + 8 * i, x, 17);
  Choice c = {};
  for (int i = 0; i < K; i++) c.leaf[i] = (i << a) + bits(y, i * a, a);
  for (int i = 0; i < tree_bytes; i++) c.tree = c.tree << 8 | bits(y, 8 * at++, 8);
  c.tree = low(c.tree, H - h0), c.key = low(bits(y, 8 * at, 8 * key_bytes), h0);
  return c;
}
template <class T> void pors_hash(T *y, const T *r, const u32 *msg) {  // k + 3 words from a 32-byte randomizer
  T x[24];
  for (int i = 0; i < 8; i++) x[i] = r[i], x[16 + i] = T{} + msg[i];
  for (int i = 0; i < 4; i++) x[8 + i] = T{} + pk_seed[i], x[12 + i] = T{} + pk_root[i];
  sha256(x, x, 24);
  for (int i = 0; i < K + 3; i += 8) x[8] = T{} + i, sha256(y + i, x, 9);
}
// The PORS tree is a heap: node i has children 2i and 2i + 1, and the leaves are t to 2t - 1.
// Accept k distinct uniform leaves that need at most M authentication nodes.
bool pors_choice(Choice &c, const u32 *y) {
  u32 path[MAXK], sorted[MAXK], reject = -T_LEAVES % T_LEAVES;
  int inner = 0;
  for (int i = 0; i < K; i++) {
    u64 x = u64(y[i]) * T_LEAVES;
    if (u32(x) < reject) return false;
    c.leaf[i] = T_LEAVES + (x >> 32);
    path[i] = c.leaf[i] << __builtin_clz(c.leaf[i]), inner += lg(c.leaf[i]);
  }
  u64 ranks = 0;
  for (int i = 0; i < K; i++) {
    int rank = 0;
    for (int j = 0; j < K; j++) rank += path[j] < path[i];
    sorted[rank] = path[i], ranks |= u64(1) << rank;
  }
  if (ranks + 1 != u64(1) << K) return false;
  for (int i = 1; i < K; i++) inner -= __builtin_clz(sorted[i] ^ sorted[i - 1]);
  if (inner - K + 1 > M) return false;
  sort(c.leaf, c.leaf + K);
  c.tree = low(u64(y[K]) << 32 | y[K + 1], H - layer_height(0)), c.key = low(y[K + 2], layer_height(0));
  return true;
}
// Compute the PORS root from the chosen leaves, calling sibling(i) for each missing node i.
template <class F> Node pors_root(const Choice &c, Node *x, F sibling) {
  u32 id[MAXK];
  copy_n(c.leaf, K, id);
  for (int depth = lg(id[K - 1]), n = K; depth > 0; depth--) {
    int first = lower_bound(id, id + n, 1u << depth) - id, pairs = 0;
    Node in[2 * MAXK];
    for (int i = first; i < n; i++, pairs++) {
      u32 me = id[i];
      in[2 * pairs + me % 2] = x[i];
      in[2 * pairs + 1 - me % 2] = i + 1 < n && id[i + 1] == (me ^ 1) ? x[++i] : sibling(me ^ 1);
      id[first + pairs] = me / 2;
    }
    hash_many<2>(x + first, in, pairs, {0, c.tree}, FTS_TREE, c.key, 1, [&](int i) { return id[first + i]; });
    n = first + pairs;
    rotate(id, id + first, id + n), rotate(x, x + first, x + n);  // parents precede shallow leaves
  }
  return x[0];
}

// ---- Signing and verification ----

size_t sig_words() { return (M ? 8 + 4 * M : 4 + 4 * K * lg(T_LEAVES / K)) + 4 * (K + H + D * L) + (SUM ? D : 0); }
void up(Place &p, u32 &key) {
  int height = layer_height(++p.layer);
  key = low(p.tree, height), p.tree >>= height;
}
template <class T> void randomizer(T *r, const u32 *msg, T counter) {
  T x[13];
  for (int i = 0; i < 12; i++) x[i] = T{} + (i < 4 ? sk_prf[i] : msg[i - 4]);
  x[12] = counter;
  sha256(r, x, 13, seeded, 1);  // prefixed with the public seed, so that a guess tests only one key
}

Words sign(const u32 *msg) {
  Words sig;
  Choice c = {};
  enter(PORS_SEARCH);
  if (!M) {
    u32 r[8];
#ifdef ACVP  // the randomizer is given after the message
    copy_n(msg + 8, 4, r);
#else
    randomizer(r, msg, 0u);
#endif
    sig.assign(r, r + 4), c = fors_choice(r, msg);
  }
  for (u32 counter = 0; sig.empty(); counter += LANES, pors_trials += LANES) {
    V r[8], v[MAXK + 8];
    randomizer(r, msg, IOTA + counter), pors_hash(v, r, msg);
    for (int j = 0; j < LANES && sig.empty(); j++) {
      u32 y[MAXK + 3];
      for (int i = 0; i < K + 3; i++) y[i] = LANE(v[i], j);
      if (pors_choice(c, y)) for (int i = 0; i < 8; i++) sig.push_back(LANE(r[i], j));
    }
  }

  enter(FTS_LEAVES);
  Place p = {0, c.tree};
  u32 key = c.key, base = M ? T_LEAVES : 0;
  static vector<Node> x(base + T_LEAVES + LANES);
  for (u32 i = base; i < base + T_LEAVES; i += LANES) {
    V v[4];
    secret(v, p, FTS_PRF, V{} + key, V{}, IOTA + i);
    thash<4>(v, p, FTS_TREE, V{} + key, V{}, IOTA + i, v);
    for (int j = 0; j < LANES; j++) x[i + j] = get(v, j);
  }
  enter(FTS_NODES);
  Node root, y[MAXK];
  for (int i = 0, a = lg(T_LEAVES / K); i < K; i++) {
    secret<u32>(y[i].data(), p, FTS_PRF, key, 0, c.leaf[i]);
    append(sig, y[i]);
    y[i] = M ? x[c.leaf[i]] : merkle(sig, &x[i << a], a, i << a, low(c.leaf[i], a), p, FTS_TREE, key);
  }
  if (M) {
    for (u32 end = T_LEAVES, i; end > 1; end = i) {
      i = (end + 1) / 2;
      hash_many<2>(&x[i], &x[2 * i], end - i, p, FTS_TREE, key, 1, [&](int j) { return i + j; });
    }
    pors_root(c, y, [&](u32 i) { return append(sig, x[i]), x[i]; });
    assert(sig.size() <= size_t(8 + 4 * (K + M)));
    sig.resize(8 + 4 * (K + M)), root = x[1];
  } else thash<0, u32>(root.data(), p, FORS_ROOTS, key, 0, 0, (u32 *)y, 4 * K);

  for (; int(p.layer) < D; up(p, key)) wots_sign(sig, root, p, key), root = xmss(sig, p, key);
  enter(OTHER);
  return sig;
}

// "slowest" is for timing: every one-time signature then takes its largest possible number of steps.
bool verify(const u32 *msg, const Words &sig, bool slowest = false) {
#ifdef TYPICAL
  slowest = false;
#endif
  if (sig.size() != sig_words()) return false;
  const u32 *s = sig.data();
  Choice c;
  if (M) {
    u32 y[MAXK + 8];
    pors_hash(y, s, msg), s += 8;
    if (!pors_choice(c, y)) return false;
  } else c = fors_choice(s, msg), s += 4;

  Place p = {0, c.tree};
  u32 key = c.key;
  int a = M ? 0 : lg(T_LEAVES / K);
  Node root, x[MAXL], in[2 * MAXK];
  const u32 *path[MAXK];
  for (int i = 0; i < K; i++) x[i] = take(s), path[i] = s, s += 4 * a;
  hash_many<1>(x, x, K, p, FTS_TREE, key, 0, [&](int i) { return c.leaf[i]; });
  if (M) {
    const u32 *end = s + 4 * M;
    root = pors_root(c, x, [&](u32) { return take(s); });
    while (s < end) if (*s++) return false;
  } else {
    for (int z = 0; z < a; z++) {
      for (int i = 0; i < K; i++) {
        int side = c.leaf[i] >> z & 1;
        in[2 * i + side] = x[i], in[2 * i + !side] = take(path[i]);
      }
      hash_many<2>(x, in, K, p, FTS_TREE, key, z + 1, [&](int i) { return c.leaf[i] >> (z + 1); });
    }
    thash<0, u32>(root.data(), p, FORS_ROOTS, key, 0, 0, (u32 *)x, 4 * K);
  }

  for (; int(p.layer) < D; up(p, key)) {
    int digit[MAXL], top[MAXL];
    if (SUM) wots_digest(root.data(), root, *s++, p, key);
    else if (slowest) root = {};
    if (!encode(digit, root)) return false;
    for (int i = 0; i < L; i++) x[i] = take(s), top[i] = W - 1;
    chains(x, digit, top, p, key, slowest ? W - 1 : 0);
    thash<0, u32>(root.data(), p, WOTS_PK, key, 0, 0, (u32 *)x, 4 * L);
    for (int z = 0; z < layer_height(p.layer); z++) {
      int side = key >> z & 1;
      in[side] = root, in[!side] = take(s);
      thash<8, u32>(root.data(), p, TREE, 0, z + 1, key >> (z + 1), (u32 *)in);
    }
  }
  return root == pk_root;
}

template <class F> double best_ms(double duration, F f) {
  double best = 1e30, end = now() + duration;
  do { double start = now(); f(); best = min(best, now() - start); } while (now() < end);
  return best;
}

int main(int argc, char **argv) {
  if (argc != 10) return puts("usage: hashsig bench|test|vector|count h d w l sum k t m"), 1;
  string mode = argv[1];
  H = atoi(argv[2]), D = atoi(argv[3]), W = atoi(argv[4]), L = atoi(argv[5]), SUM = atoi(argv[6]);
  K = atoi(argv[7]), T_LEAVES = atoi(argv[8]), M = atoi(argv[9]), LOGW = lg(W);
  assert(L <= MAXL && K <= MAXK && H - layer_height(0) <= 64);
  u32 block[16] = {pk_seed[0], pk_seed[1], pk_seed[2], pk_seed[3]}, msg[8] = {};
  copy_n(IV, 8, seeded), compress(seeded, block);
  Words unused;
  pk_root = xmss(unused, {u32(D - 1), 0}, 0);

  if (mode == "vector") {  // public key and signature on 32 zero bytes
    for (Node x : {pk_seed, pk_root}) for (u32 y : x) printf("%08x", y);
    for (u32 y : sign(msg)) printf("%08x", y);
  } else if (mode == "count") {  // compression calls: signing but for its searches, per trial of each, and verifying
    enter(OTHER);
    for (auto &s : spent) s.calls = 0;
    Words sig = sign(msg);
    printf("%.0f %.3f %.3f", spent[FTS_LEAVES].calls + spent[FTS_NODES].calls + spent[HYPERTREE].calls,
           SUM ? spent[WOTS_SEARCH].calls * LANES / wots_trials : 0, M ? spent[PORS_SEARCH].calls * LANES / pors_trials : 0);
    spent[OTHER].calls = 0;
    assert(verify(msg, sig)), enter(OTHER), spent[OTHER].calls = 0;
    verify(msg, sig, true), enter(OTHER);
    printf(" %.0f", spent[OTHER].calls);
  } else if (mode == "test") {  // one bit flipped in each byte of the signature, a changed message, and broken rules
    Words sig = sign(msg);  // phases are charged apart, each at a rate found after 1,024 calls
    assert(spent[FTS_NODES].calls && (spent[FTS_LEAVES].best < 1e30) == (spent[FTS_LEAVES].calls >= 1024));
    for (size_t i = 0; i < 4 * sig.size(); i++) {
      Words bad = sig;
      bad[i / 4] ^= 1u << (i % 4 * 8 + rand() % 8);
      assert(!verify(msg, bad));
    }
    assert(verify(msg, sig));
    sig.push_back(0), assert(!verify(msg, sig)), sig.resize(sig.size() - 2), sig.shrink_to_fit(), assert(!verify(msg, sig));
    sig = sign(msg), msg[7]++;
    assert(!verify(msg, sig));
    for (int at = 0; at < 1024; at++) for (int n = 0, want = 0; n <= 32; n++) {  // bit fields
      assert(bits(sig.data(), at, n) == u32(want));
      want = u32(want) << 1 | (sig[(at + n) / 32] >> (31 - (at + n) % 32) & 1);
    }
    for (int n = 1; n <= 20; n++) {  // many hashes at once, in buffers of the exact size
      vector<Node> in(2 * n, pk_root), out(n);
      hash_many<2>(out.data(), in.data(), n, {1, 2}, TREE, 3, 4, [](int i) { return i; });
      for (int i = 0; i < n; i++) thash<8, u32>(in[0].data(), {1, 2}, TREE, 3, 4, i, in[0].data()), assert(in[0] == out[i]), in[0] = pk_root;
    }
    if (SUM) {  // the rules that no changed byte reaches: the digit sum, and the hash's unused bits
      SUM++, sig = sign(msg), assert(verify(msg, sig)), SUM--, assert(!verify(msg, sig));
      int digit[MAXL];
      Node x;
      for (u32 c = 0; wots_digest(x.data(), pk_seed, c, {0, 0}, 0), !encode(digit, x); c++) {}
      if (L * LOGW < 128) x[3] ^= 1, assert(!encode(digit, x));
    }
    if (M) {  // and too many authentication nodes, a repeated leaf, and unused nodes that are not zero
      Choice c;
      u32 y[MAXK + 3] = {};
      for (int i = 0; i < K; i++) y[i] = ~0u / K * i + 12345678;
      assert(!pors_choice(c, y));
      M += 1000, assert(pors_choice(c, y)), y[1] = y[0], assert(!pors_choice(c, y)), M -= 1000;
      for (int n = 1, allowed = M; n <= 200; n++, M = allowed) {  // the bounds on nodes and on uniform leaves
        for (int i = 0; i < K; i++) y[i] = ~0u / K * i + rand() % (~0u / K);
        if (n % 2) for (int i = 1; i < K - 1; i++) y[i] /= 2;  // in some trees, only the last leaf is on the lowest level
        y[0] = ((u64(n) << 32) + T_LEAVES - 1) / T_LEAVES;
        if (n == 200) y[0] = -u32((u64(1) << 32) / T_LEAVES);
        bool uniform = true;
        for (int i = 0; i < K; i++) uniform &= u32(y[i] * T_LEAVES) >= (u64(1) << 32) % T_LEAVES;
        for (int i = 0; i < K; i++) for (int j = 0; j < i; j++) uniform &= (u64(y[i]) * T_LEAVES ^ u64(y[j]) * T_LEAVES) >> 32 != 0;
        M = 1000, assert(pors_choice(c, y) == uniform);
        if (!uniform) continue;
        Node x[MAXK] = {};
        M = 0, pors_root(c, x, [&](u32) { return M++, Node{}; });
        assert(pors_choice(c, y)), M--, assert(!pors_choice(c, y));
      }
      int last = 7 + 4 * (K + M);
      do msg[7]++, sig = sign(msg); while (sig[last]);
      assert(verify(msg, sig)), sig[last] = 1, assert(!verify(msg, sig));
    }
  } else {  // the searches are reported per trial, so that the caller can use their exact expectation
    Words sig;
    int n = 0;
    msg[1] = u64(1e6 * now());
    double total = -now(), whole = best_ms(200, [&] { msg[0] = n++, sig = sign(msg); });
    total += now();
    assert(verify(msg, sig));
    printf("bytes=%zu verify=%g whole=%g total=%g fixed=%g wots_try=%g pors_try=%g runs=%d wots_trials=%lu pors_trials=%lu",
           4 * sig.size(), best_ms(200, [&] { verify(msg, sig, true); }), whole, total,
           (charge(FTS_LEAVES) + charge(FTS_NODES) + charge(HYPERTREE)) / n, SUM ? charge(WOTS_SEARCH) / wots_trials : 0,
           M ? charge(PORS_SEARCH) / pors_trials : 0, n, wots_trials, pors_trials);
  }
  puts("");
}
