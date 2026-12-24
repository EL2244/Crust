// VOLE-in-the-head signatures at the 128-bit level, following sections 4-8 of the FAEST v3.0
// specification by Baum et al. It signs for any relation in relations.h, with parameters chosen at
// run time. For FAEST-128s/f and FAEST-EM-128s/f, the signatures are those of FAEST's reference
// code, version 3.0.3, byte for byte. The signer is not constant-time.
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include "primitives.h"
#include "relations.h"

#define MAX_TAU 32
#define MAX_BLOCKS (MAX_WITNESS / 16 + 4)
#define MAX_SIGNATURE 32768
#define MAX_GATES 400
#define DEGREE 7
#define MASKS 10  // six for the constraint check and four for the VOLE check
enum { H0, H1, H3 = 3, H4, H5, H2 = 8 };  // hash domains; H2 + j is the j-th Fiat-Shamir hash
typedef block column[MAX_BLOCKS];

typedef struct {
  const relation *rel;
  int tau, grind, t_open;            // vectors, grinding bits, most tree nodes in an opening
  int depth, larger, leaves;         // the first "larger" vectors have 2^(depth+1) leaves, the rest 2^depth
  int com_len, blocks, gates, gate_bytes;
  int gates_at, u_at, d_at, a_at, com_at, nodes_at, chall_at, iv_at, ctr_at, size;  // signature layout
  int fault;                         // Tests only: the signer flips correction bit number fault - 1,
  u64 top;                           // aims at a challenge whose grinding bits are these,
  u32 start;                         // and tries counters from this one.
  // Tables from crt.py, and the coefficients of the Lagrange polynomials for DEGREE points.
  block modulus[MAX_TAU], lift[16][256], from_tree[128], lagrange[DEGREE][DEGREE];
  struct { block f, g, out; } gate[MAX_GATES];
  // Working memory. Tree node n has children 2n and 2n + 1, and the root is node 1.
  block iv, *tree;
  u8 *coms[LANES];
  leaf_key leaf;
  column u[MAX_TAU], v[128];
  block rows[128 * MAX_BLOCKS], q[128 * MAX_BLOCKS];  // one per witness bit, then one per mask
} scheme;

static void load_tables(scheme *s) {
  char name[32];
  block count, lift[128];
  sprintf(name, "crt-%d-%d.bin", s->tau, s->grind);
  FILE *f = fopen(name, "rb");
  if (!f) fprintf(stderr, "First run: crt.py %d %d\n", s->tau, s->grind), exit(1);
#define READ(to, n) if (fread(to, 16, n, f) != (size_t)(n)) abort()
  READ(&count, 1);
  s->gates = load64(&count), s->gate_bytes = (s->gates + 7) / 8, assert(s->gates <= MAX_GATES);
  READ(s->modulus, s->tau); READ(lift, 128); READ(s->from_tree, 128 - s->grind); READ(s->gate, 3 * s->gates);
  fclose(f);
  FOR(i, 16) FOR(b, 8) FOR(n, 1 << b) s->lift[i][(1 << b) + n] = add(s->lift[i][n], lift[8 * i + b]);
  FOR(i, DEGREE) {
    block *p = s->lagrange[i];
    p[0] = ONE;
    FOR(j, DEGREE) if (j != i) {
      block d = invert(make(i ^ j, 0));
      for (int k = DEGREE; k--;) p[k] = mul(d, add(mul(p[k], make(j, 0)), k ? p[k - 1] : ZERO));
    }
  }
}
static scheme *scheme_new(const relation *rel, int tau, int grind, int t_open) {
  scheme *s = calloc(1, sizeof *s);
  s->rel = rel, s->tau = tau, s->grind = grind, s->t_open = t_open;
  s->depth = (128 - grind) / tau, s->larger = (128 - grind) % tau;
  assert(tau <= MAX_TAU && s->depth >= 3 && s->depth <= 20 && grind >= 1 && grind <= 27 && t_open <= 256);
  s->leaves = (tau + s->larger) << s->depth;
  load_tables(s);
  s->com_len = rel->em ? 32 : 48, s->blocks = (8 * rel->witness_len + MASKS * (s->depth + !!s->larger) + 127) / 128;
  s->gates_at = (tau - 1) * rel->witness_len, s->u_at = s->gates_at + MASKS * s->gate_bytes;
  s->d_at = s->u_at + 64, s->a_at = s->d_at + rel->witness_len;
  s->com_at = s->a_at + 16 * (DEGREE - 1), s->nodes_at = s->com_at + tau * s->com_len;
  s->chall_at = s->nodes_at + 16 * t_open, s->iv_at = s->chall_at + 16, s->ctr_at = s->iv_at + 16;
  s->size = s->ctr_at + 4;
  s->tree = calloc(2 * s->leaves + 16, 16);
  FOR(l, LANES) s->coms[l] = calloc((s->com_len << (s->depth + 1)) + 2 * RATE, 1);
  return s;
}
static void scheme_free(scheme *s) { FOR(l, LANES) free(s->coms[l]); free(s->tree), free(s); }

INLINE int depth_of(const scheme *s, int i) { return s->depth + (i < s->larger); }
INLINE int first_column(const scheme *s, int i) { return i * s->depth + (i < s->larger ? i : s->larger); }
INLINE u32 leaf_node(const scheme *s, int i, int j) {  // the vectors' leaves are interleaved
  int n = 1 << s->depth;
  return s->leaves + i + (j < n ? s->tau * j : s->tau * n + s->larger * (j - n));
}

// ---- Openings ----

typedef struct { int index[MAX_TAU], count; u32 node[256]; } opening;

// Decodes a challenge into hidden leaves, and returns how many nodes would open all the others.
static int opening_size(const scheme *s, const void *chall, opening *o) {
  u8 padded[24] = {0};
  u32 path[MAX_TAU];
  int bits = 32 - __builtin_clz(2 * s->leaves - 1), hidden = 0;
  memcpy(padded, chall, 16);
  FOR(i, s->tau) {
    int at = first_column(s, i);
    o->index[i] = load64(padded + at / 8) >> at % 8 & ((1 << depth_of(s, i)) - 1);
    u32 n = leaf_node(s, i, o->index[i]), shallow = !(n >> (bits - 1)), nearest = path[i] = n << shallow;
    FOR(j, i) nearest = (path[i] ^ path[j]) < nearest ? path[i] ^ path[j] : nearest;
    hidden += 32 - __builtin_clz(nearest) - shallow;
  }
  return hidden - 2 * s->tau + 1;
}
static int descending(const void *a, const void *b) { return *(const int *)b - *(const int *)a; }
static void list_nodes(const scheme *s, opening *o) {  // lists those nodes in descending order
  u32 queue[512];
  int head = 0, tail = s->tau;
  FOR(i, s->tau) queue[i] = leaf_node(s, i, o->index[i]);
  qsort(queue, s->tau, sizeof *queue, descending);
  o->count = 0;
  for (u32 n; (n = queue[head++]) != 1; queue[tail++] = n / 2) {
    if (head < tail && queue[head] == (n ^ 1)) head++;
    else o->node[o->count++] = n ^ 1;
  }
}

// ---- VOLE commitments ----

// Commits to eight leaves, and leaves "a" keyed with their seeds.
INLINE void commit_leaves(const scheme *s, aes8 *a, int i, int j, u8 *com) {
  block key[8], x[4][8];
  u32 first = leaf_node(s, i, j), step = j >> s->depth ? s->larger : s->tau;
  UNROLL(n, 8) key[n] = s->tree[first + n * step], __builtin_prefetch((void *)((uintptr_t)s->tree + 16 * (first + (n + 8) * step)));
  aes8_keys(a, key);
  _Pragma("GCC unroll 1") for (int b = 0, end = s->rel->em ? 2 : 4; b < end; b++) {
    block r[8];
    UNROLL(n, 8) r[n] = counter(s->iv, i + s->leaves - 1, b);
    aes8_encrypt(a, r);
    UNROLL(n, 8) x[b][n] = r[n];
  }
  if (s->rel->em) {
    UNROLL(n, 8) store(com + 32 * n, x[0][n]), store(com + 32 * n + 16, x[1][n]);
    return;
  }
  FOR(n, 8) {
    block c[3] = {x[1][n], x[2][n], x[3][n]};
    leaf_hash(&s->leaf, x[0][n], c);
    UNROLL(b, 3) store(com + 48 * n + 16 * b, c[b]);
  }
  aes8_keys(a, x[0]);
}

// For vector i, u is the sum of all expanded seeds, and column d of v is the sum of those whose
// index has bit d set. That is also the sum of the running totals at multiples of 2^d.
static void expand_vector(scheme *s, int i, u8 *coms) {
  int depth = depth_of(s, i), blocks = s->blocks;
  column *v = s->v + first_column(s, i);
  block *u = s->u[i], iv = counter(s->iv, i + (1u << 31), 0);
  memset(v, 0, depth * sizeof *v), memset(u, 0, sizeof(column));
  for (int j = 0; j < 1 << depth; j += 8) {
    aes8 a;
    commit_leaves(s, &a, i, j, coms + j * s->com_len);
    FOR(b, blocks) {
      block r[8];
      UNROLL(n, 8) r[n] = counter(iv, 0, b);
      aes8_encrypt(&a, r);
      UNROLL(d, 3) {
        block odd = v[d][b];
        UNROLL(n, 4) if (n < 4 >> d) odd = add(odd, r[2 * n + 1]), r[n] = add(r[2 * n], r[2 * n + 1]);
        v[d][b] = odd;
      }
      u[b] = add(u[b], r[0]);
    }
    for (int d = 3; d < depth && d <= __builtin_ctz(j + 8); d++) FOR(b, blocks) v[d][b] = add(v[d][b], u[b]);
  }
}

// The signer expands the whole tree from its root. The verifier runs the same code from a dummy
// root, writing in the signature's nodes and hidden commitments. Its dummy seeds cancel later.
static void vole_commit(scheme *s, block root, const u8 *sig, const u8 mu[32], const opening *o, u8 com[32]) {
  u8 key[48], digests[MAX_TAU][32];
  HASH(&s->iv, 16, H4, {sig + s->iv_at, 16}, {mu, 32});
  if (!s->rel->em) HASH(key, 48, H0, {&s->iv, 16}), leaf_hash_init(&s->leaf, key);
  block *tree = s->tree, iv = s->iv;
  tree[1] = root;
  for (u32 level = 1, left = o ? o->count : 0, leaves = s->leaves; level < leaves; level *= 2) {
    for (u32 n = level; n < 2 * level && n < leaves; n += 8) {
      aes8 a;
      aes8_keys(&a, tree + n);
      FOR(b, 2) {
        block r[8];
        UNROLL(j, 8) r[j] = counter(counter(iv, n - 1, b), j, 0);
        aes8_encrypt(&a, r);
        UNROLL(j, 8) tree[2 * (size_t)n + 2 * j + b] = r[j];
      }
    }
    while (left && o->node[left - 1] < 4 * level) left--, tree[o->node[left]] = load(sig + s->nodes_at + 16 * left);
  }
  for (int first = 0; first < s->tau; first += LANES) {
    int n = s->tau - first < LANES ? s->tau - first : LANES;
    size_t len[LANES];
    FOR(l, n) {
      int i = first + l;
      expand_vector(s, i, s->coms[l]), len[l] = (size_t)s->com_len << depth_of(s, i);
      if (o) memcpy(s->coms[l] + o->index[i] * s->com_len, sig + s->com_at + i * s->com_len, s->com_len);
    }
    hash_lanes(digests + first, H1, s->coms, len, n);
  }
  HASH(com, 32, H1, {digests, 32 * s->tau});
}

// ---- From small VOLEs to correlations in GF(2^128) ----

INLINE block lift(const scheme *s, const void *residues) {  // by the Chinese remainder theorem
  block x = ZERO;
  UNROLL(i, 16) x = add(x, s->lift[i][((const u8 *)residues)[i]]);
  return x;
}
INLINE u64 bits_at(const void *p, int at, int n) { return load64((const u8 *)p + at / 8) >> at % 8 & ((1 << n) - 1); }
INLINE int mask_row(const scheme *s, int m) { return 8 * s->rel->witness_len + m * depth_of(s, 0); }
INLINE int dot(const void *a, const void *b) {
  return __builtin_parityll((load64(a) & load64(b)) ^ (load64((const u8 *)a + 8) & load64((const u8 *)b + 8)));
}

static void transpose(scheme *s) {  // from 128 bit columns to one field element per row
  FOR(word, s->rel->witness_len / 8) {
    u64 x[64][2], m = 0xffffffff;
    FOR(c, 64) FOR(h, 2) x[c][h] = load64((u8 *)s->v[c + 64 * h] + 8 * word);
    UNROLL(pass, 6) {
      int d = 32 >> pass;
      for (int base = 0; base < 64; base += 2 * d) FOR(i, d) FOR(h, 2) {
        u64 t = (x[base + i][h] >> d ^ x[base + i + d][h]) & m;
        x[base + i][h] ^= t << d, x[base + i + d][h] ^= t;
      }
      m ^= m << d / 2;
    }
    FOR(i, 64) s->rows[64 * word + i] = lift(s, x[i]);
  }
}

// Hashes each gate's label plus "offset". Bit m of the result belongs to mask m.
static void hash_gates(const scheme *s, block offset, u32 out[MAX_GATES]) {
  block sums[32][16];
  FOR(i, 32) { sums[i][0] = ZERO; UNROLL(b, 4) FOR(n, 1 << b) sums[i][(1 << b) + n] = add(sums[i][n], s->v[4 * i + b][0]); }
  for (int first = 0; first < s->gates; first += LANES) {
    lanes a[25] = {0};
    FOR(l, LANES) {
      const u8 *g = (const u8 *)&s->gate[first + l].g;
      block label = offset;
      UNROLL(i, 16) label = add(label, add(sums[2 * i][g[i] & 15], sums[2 * i + 1][g[i] >> 4]));
      u64 lo = load64(&label), hi = load64((u8 *)&label + 8);
      LANE(a[2], l) = lo << 32 | (first + l), LANE(a[3], l) = hi << 32 | lo >> 32, LANE(a[4], l) = hi >> 32;
    }
    a[0] ^= load64(&s->iv), a[1] ^= load64((u8 *)&s->iv + 8), a[4] ^= (u64)(0x1f00 | H5) << 32, a[20] ^= (u64)1 << 63;
    keccak_lanes(a);
    FOR(l, LANES) out[first + l] = LANE(a[0], l);
  }
}

// Fills s->rows with this party's share of each witness row and mask, given its shares of the gates.
static void assemble_rows(scheme *s, const u32 *gate_shares) {
  transpose(s);
  FOR(m, MASKS) {
    block x = ZERO;
    FOR(i, s->tau) {
      int d = depth_of(s, i), first = first_column(s, i);
      u64 r = 0, modulus = load64(s->modulus + i);
      for (int b = d; b--;) r = r << 1 ^ (r >> (d - 1)) * modulus ^ bits_at(s->v[first + b], mask_row(s, m), d);
      FOR(b, d) x = add(x, when(r >> b & 1, s->from_tree[first + b]));
    }
    FOR(e, s->gates) x = add(x, when(gate_shares[e] >> m & 1, s->gate[e].out));
    s->rows[8 * s->rel->witness_len + m] = x;
  }
}

// The signer's masks. Their residues come from the vectors, and their top bits from the root seed.
static void derive_masks(const scheme *s, block root, block mask[MASKS]) {
  aes8 a;
  block key[8], high[8];
  FOR(i, 8) key[i] = root, high[i] = counter(s->iv, (1u << 31) - 1, i);
  aes8_keys(&a, key), aes8_encrypt(&a, high);
  FOR(m, MASKS) {
    unsigned __int128 x = bits_at(high, m * s->grind, s->grind);
    for (int i = s->tau; i--;) x = x << depth_of(s, i) | bits_at(s->u[i], mask_row(s, m), depth_of(s, i));
    mask[m] = lift(s, &x);
  }
}

static void vole_hash(const scheme *s, const u8 key[136], const block *x, block out[4]) {
  int n = 8 * s->rel->witness_len + DEGREE - 1;
  factor point[5];
  block y[5] = {0};
  FOR(j, 5) factor_init(point + j, j < 4 ? load(key + 64 + 16 * j) : make(load64(key + 128), 0));
  FOR(i, n) UNROLL(j, 5) y[j] = add(scale(point + j, y[j]), x[i]);
  FOR(j, 4) out[j] = add(add(mul(load(key + 16 * j), y[0]), y[j + 1]), x[n + j]);
}

// ---- QuickSilver ----

// Evaluates the hashed constraint polynomial at delta, on the commitments rows + bits * delta.
static block evaluate(scheme *s, const u8 *key, const u8 chall2[56], const u8 *bits, block delta) {
  int n = 8 * s->rel->witness_len;
  factor point[2];
  factor_init(point, load(chall2 + 32)), factor_init(point + 1, make(load64(chall2 + 48), 0));
  checker c = {.next = s->q, .key = point, .delta = delta};
  FOR(i, n) s->q[i] = add(s->rows[i], when(bit(bits, i), delta));
  FOR(i, n) require_zero(&c, mul(s->q[i], add(s->q[i], delta)));  // each value is a bit
  s->rel->check(s->rel->em, &c, key);
  assert(c.next == s->q + n);
  return add(mul(c.h0, load(chall2)), mul(c.h1, load(chall2 + 16)));
}

// ---- Signing and verifying ----

// Relations other than FAEST's also bind their names.
static void hash_message(const scheme *s, u8 mu[32], const u8 *key, span msg) {
  const char *name = s->rel->name;
  HASH(mu, 32, H2, {name, s->rel->run == run_faest ? 0 : strlen(name) + 1}, {key, s->rel->key_len}, msg);
}

// Tries counters below "limit" until the challenge has its zero bits and a small enough opening.
static u32 grind(const scheme *s, const u8 chall2[56], const block a[DEGREE], u32 limit, u64 chall[2], opening *o) {
  shake h = {0};
  lanes start[25], x[25], count = {0};
  absorb(&h, chall2, 56), absorb(&h, a, 16 * DEGREE), absorb(&h, (u8[]){0, 0, 0, 0, H2 + 3}, 5), pad(&h);
  FOR(i, 25) FOR(l, LANES) LANE(start[i], l) = h.a[i], LANE(count, l) = s->start + l;
  for (u32 ctr = s->start; ctr < limit; ctr += LANES, count += LANES) {
    UNROLL(i, 25) x[i] = i ? start[i] : start[i] ^ count;  // the counter starts the second block
    keccak_lanes(x);
    FOR(l, LANES) {
      chall[0] = LANE(x[0], l), chall[1] = LANE(x[1], l);
      if (chall[1] >> (64 - s->grind) == s->top && opening_size(s, chall, o) <= s->t_open) return ctr + l;
    }
  }
  return limit;
}

// Signs with the caller's fresh randomness rho, and returns the counter plus one. With skip_grinding it takes
// counter 0 and clears the challenge's top bits, so the signature is valid only if they were zero already.
static u32 sign(scheme *s, u8 *sig, const witness *w, const u8 *key, span msg, const u8 rho[16], int skip_grinding) {
  u8 mu[32], seed[32], com[32], chall1[136], chall2[56], *u = (u8 *)s->u[0];
  u32 h0[MAX_GATES], h1[MAX_GATES];
  block mask[MASKS], u_hash[4], v_hash[4];
  int len = s->rel->witness_len;
  assert(w->len == len);
  memset(sig, 0, s->size);
  hash_message(s, mu, key, msg);
  HASH(seed, 32, H3, {w->w, 16}, {mu, 32}, {rho, 16});
  memcpy(sig + s->iv_at, seed + 16, 16);
  vole_commit(s, load(seed), sig, mu, NULL, com);
  FOR(i, s->tau - 1) FOR(b, len) sig[i * len + b] = u[b] ^ ((u8 *)s->u[i + 1])[b];
  derive_masks(s, load(seed), mask), hash_gates(s, ZERO, h0), hash_gates(s, load(u), h1), assemble_rows(s, h0);
  FOR(e, s->gates) UNROLL(m, MASKS)
    sig[s->gates_at + m * s->gate_bytes + e / 8] |= (((h0[e] ^ h1[e]) >> m & 1) ^ dot(&s->gate[e].f, mask + m)) << e % 8;
  if (s->fault) sig[(s->fault - 1) / 8] ^= 1 << (s->fault - 1) % 8;
  HASH(chall1, 136, H2 + 1, {mu, 32}, {com, 32}, {sig, s->u_at}, {sig + s->iv_at, 16});

  FOR(i, 8 * len) s->q[i] = make(bit(u, i), 0);
  memcpy(s->q + 8 * len, mask, sizeof mask);
  if (s->top) FOR(i, 8 * len + MASKS) s->rows[i] = add(s->rows[i], mul(s->q[i], lift(s, (u64[]){0, s->top << (64 - s->grind)})));
  vole_hash(s, chall1, s->q, u_hash), vole_hash(s, chall1, s->rows, v_hash), memcpy(sig + s->u_at, u_hash, 64);
  FOR(b, len) sig[s->d_at + b] = w->w[b] ^ u[b];
  HASH(chall2, 56, H2 + 2, {chall1, 136}, {u_hash, 64}, {v_hash, 64}, {sig + s->d_at, len});

  // For a valid witness the polynomial has degree 6, so we interpolate it from seven values.
  block a[DEGREE] = {0};
  FOR(i, DEGREE) {
    block f = evaluate(s, key, chall2, w->w, make(i, 0));
    FOR(j, DEGREE) a[j] = add(a[j], mul(f, s->lagrange[i][j]));
  }
  FOR(j, DEGREE - 1) a[j] = add(a[j], s->rows[8 * len + j]), a[j + 1] = add(a[j + 1], mask[j]);
  memcpy(sig + s->a_at, a + 1, 16 * (DEGREE - 1));

  opening o;
  u64 chall[2];
  u32 ctr = 0, limit = -LANES;
  if (skip_grinding) {
    HASH(chall, 16, H2 + 3, {chall2, 56}, {a, sizeof a}, {&ctr, 4});
    chall[1] &= ~0ull >> s->grind, opening_size(s, chall, &o);
  } else if ((ctr = grind(s, chall2, a, limit, chall, &o)) == limit) abort();
  list_nodes(s, &o);
  assert(o.count <= s->t_open);
  FOR(i, s->tau) {
    aes8 scratch;
    commit_leaves(s, &scratch, i, o.index[i] & ~7, s->coms[0]);
    memcpy(sig + s->com_at + i * s->com_len, s->coms[0] + o.index[i] % 8 * s->com_len, s->com_len);
  }
  FOR(n, o.count) store(sig + s->nodes_at + 16 * n, s->tree[o.node[n]]);
  memcpy(sig + s->chall_at, chall, 16), memcpy(sig + s->ctr_at, &ctr, 4);
  return ctr + 1;
}

// All of verification except the last comparison. Returns 0 if the signature is malformed.
static int recompute_challenge(scheme *s, const u8 *sig, const u8 *key, span msg, u8 out[16]) {
  u8 mu[32], com[32], chall1[136], chall2[56];
  const u8 *chall = sig + s->chall_at;
  int len = s->rel->witness_len;
  opening o;
  if (load64(chall + 8) >> (64 - s->grind) || opening_size(s, chall, &o) > s->t_open) return 0;
  list_nodes(s, &o);
  for (int at = s->nodes_at + 16 * o.count; at < s->chall_at; at++) if (sig[at]) return 0;  // unused slots
  if (s->gates % 8) FOR(m, MASKS) if (sig[s->gates_at + (m + 1) * s->gate_bytes - 1] >> s->gates % 8) return 0;

  hash_message(s, mu, key, msg);
  vole_commit(s, ZERO, sig, mu, &o, com);
  FOR(i, s->tau) {
    column correction = {0};
    if (i) memcpy(correction, sig + (i - 1) * len, len);
    FOR(d, depth_of(s, i)) if (o.index[i] >> d & 1) {
      block *v = s->v[first_column(s, i) + d];
      FOR(b, s->blocks) v[b] = add(v[b], add(s->u[i][b], correction[b]));
    }
  }
  u32 shares[MAX_GATES];
  hash_gates(s, ZERO, shares);
  FOR(e, s->gates) {
    u32 correction = 0;
    UNROLL(m, MASKS) correction |= bit(sig + s->gates_at + m * s->gate_bytes, e) << m;
    shares[e] ^= correction * dot(&s->gate[e].g, chall);
  }
  assemble_rows(s, shares);
  HASH(chall1, 136, H2 + 1, {mu, 32}, {com, 32}, {sig, s->u_at}, {sig + s->iv_at, 16});

  block delta = lift(s, chall), v_hash[4], a[DEGREE] = {0}, rest = ZERO;
  vole_hash(s, chall1, s->rows, v_hash);
  FOR(j, 4) v_hash[j] = add(v_hash[j], mul(delta, load(sig + s->u_at + 16 * j)));
  HASH(chall2, 56, H2 + 2, {chall1, 136}, {sig + s->u_at, 64}, {v_hash, 64}, {sig + s->d_at, len});

  memcpy(a + 1, sig + s->a_at, 16 * (DEGREE - 1));
  for (int j = DEGREE - 1; j--;) rest = add(mul(add(rest, a[j + 1]), delta), s->rows[8 * len + j]);
  a[0] = add(evaluate(s, key, chall2, sig + s->d_at, delta), rest);
  HASH(out, 16, H2 + 3, {chall2, 56}, {a, sizeof a}, {sig + s->ctr_at, 4});
  return 1;
}
static int verify(scheme *s, const u8 *sig, const u8 *key, span msg) {
  u8 chall[16];
  return recompute_challenge(s, sig, key, msg, chall) && !memcmp(chall, sig + s->chall_at, 16);
}

// Makes test key number n, and its witness.
static void test_key(const relation *rel, int n, u8 secret[48], u8 key[96], witness *w) {
  u8 seed[32];
  HASH(secret, 48, 100, {&n, 4}), HASH(key, 96, 101, {&n, 4}), HASH(seed, 32, 103, {&n, 4});
  if (rel->run == run_variant) variant_keygen(seed, secret), secret[16] &= ~3;
  secret[0] &= ~3, *w = (witness){0};
  rel->run(rel->em, w, secret, key);
}
