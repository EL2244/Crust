// extract format.kf records out wrong slack0,slack1,.. found0,found1,.. [direct]
// A prover commits to "wrong" false columns and writes its batch to out. From the record of its hash calls, cut down
// to "found" columns at each level, an extractor walks the trees and decodes level by level. Before each decoding
// the test changes folds * slack of the chosen columns in a way that the level's folds do not see. The extractor
// ends with the lanes of every slot, on which it runs the slot program.
// EXTRA=n plants n more errors at the first level. KNOWN=1 fixes the mixing weights, and one error at the last level
// then cancels in the mixture as well; KNOWN=2 plants the same error against fresh weights.
#include <math.h>
#include <sys/random.h>
#include "stages.h"
#include "decoder.h"
extern "C" {
extern const u32 *wrong_column;
extern long wrong_columns;
extern u32 g_fd[8];
void level_of(int l, int *bits, int *folds, long *k, u8 *root, F *challenge);
int level_count(void), opened(long pos);
const F *sent_vector(void), *symbol_basis(void);
void first_column(long pos, u64 *o), hash_call(const u32 *cv, const u32 *m, int kind, int sub, u32 *digest);
}
enum { COLUMN = 4, NODE = 5 }; // kinds of call

static Batch batch;
static u64 state = 1;
static u64 random64() {
  state ^= state << 13, state ^= state >> 7, state ^= state << 17;
  return state * 0x2545F4914F6CDD1DULL;
}
static F random128() { return _mm_set_epi64x(random64(), random64()); }
static int known;
static F known_weight(int row) { return _mm_set_epi64x(0x9E3779B97F4A7C15 * (row + 1), 0xD1B54A32D192ED03 * (row + 7)); }
static F fixed() {
  static int row;
  return known_weight(row++);
}
static F fresh() {
  F x;
  if (getrandom(&x, 16, 0) != 16) exit(1);
  return x;
}
static double cpu_seconds() {
  timespec t;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

struct Level {
  int bits, folds, blocks;
  long k, slack, found;
  u8 root[32];
  F challenge[8], weight[128]; // weight[row] = eq(challenges, row), lowest bit first
  u8 *column, *have;           // what the walk finds
  long points() { return 1L << bits; }
  long bytes() { return 64 * blocks; }
};
static Level level[8];
static int levels;

// ---- Symbols. An element of F is four symbols of GF(2^32) under 1, x, x^2, x^3; a symbol is 32 bits in a fixed basis.
static F byte_value[4][4][256]; // [power of x][byte of the symbol]
static LM coordinates;          // bit 32 j + i: basis element i of symbol j

static void symbols_init() {
  F column[128], inverse[128];
  for (int i = 0; i < 128; i++) column[i] = fm(symbol_basis()[i & 31], uf((u128)1 << (i >> 5)));
  lm_inv(column, inverse);
  lm_make(&coordinates, inverse);
  for (int j = 0; j < 4; j++)
    for (int t = 0; t < 4; t++)
      for (int b = 1; b < 256; b++)
        byte_value[j][t][b] = byte_value[j][t][b & (b - 1)] ^ column[32 * j + 8 * t + __builtin_ctz(b)];
}
// Symbol k of a first-level column, times x^j: byte k % 8 of four words
AI F first_symbol(const u8 *c, int k, int j) {
  c += k / 8 * 32 + k % 8;
  return byte_value[j][0][c[0]] ^ byte_value[j][1][c[8]] ^ byte_value[j][2][c[16]] ^ byte_value[j][3][c[24]];
}
// Entry k of a later column: byte t of its symbol j lies at 64 t + 4 k + j
AI F later_entry(const u8 *c, int k) {
  F y = F0;
  for (int t = 0; t < 4; t++)
    for (int j = 0; j < 4; j++) y ^= byte_value[j][t][c[64 * t + 4 * k + j]];
  return y;
}
static void put_later_entry(u8 *c, int k, F y) {
  u8 b[16];
  _mm_storeu_si128((F *)b, lm_ap(&coordinates, y));
  for (int t = 0; t < 4; t++)
    for (int j = 0; j < 4; j++) c[64 * t + 4 * k + j] = b[4 * j + t];
}
static F fold_column(int l, const u8 *c) {
  F y[128];
  int rows = 1 << level[l].folds;
  for (int k = 0; k < rows; k++) y[k] = l ? later_entry(c, k) : first_symbol(c, k, 0);
  return fdot(y, level[l].weight, rows);
}
// Where byte t of symbol "row" of coefficient I lies among the lanes, or 0 for the seven lanes that are always zero
static u8 *table_byte(V *in, long I, int row, int t) {
  int g = batch.shape.g, l = 4 * (row >> 3 & 7) + t;
  long slot = 64 * (I >> (8 + g)) + 2 * (I >> 3 & 31) + (row >> 6), group = I >> 8 & ((1 << g) - 1);
  return l < 25 ? (u8 *)(in + group * batch.lanes + 25 * slot + l) + 8 * (I & 7) + (row & 7) : 0;
}

// ---- The record of the prover's calls for its trees
struct Entry {
  u32 cv[8], block[16], digest[8], tag;
};
static Entry *record;
static const int RECORD_BITS = 25;
static long entries;
static Entry *next_entry(long i) { return record + (i * 0x9E3779B1 & ((1L << RECORD_BITS) - 1)); } // out of order

static void key(u32 *cv, u32 tree, u32 height, u32 index) {
  memcpy(cv, g_fd, 32);
  cv[6] ^= tree | height << 8;
  cv[7] ^= index;
}
static void note(Entry *e, const u32 *cv, const void *block, int kind, int sub) {
  memcpy(e->cv, cv, 32);
  memcpy(e->block, block, 64);
  e->tag = kind | sub << 8;
  hash_call(e->cv, e->block, kind, sub, e->digest);
}

// Records the calls for one tree, leaving out one block of each erased column. Returns whether the root is the proof's.
static bool record_tree(int l, const u8 *columns) {
  Level &v = level[l];
  long n = v.points();
  vector<u32> digest(8 * n);
  vector<u8> erased(n);
  for (long i = 0, left = n - v.found; i < n; i++)
    if ((long)(random64() % (n - i)) < left) erased[i] = 1 + random64() % v.blocks, left--;
#pragma omp parallel for
  for (long i = 0; i < n; i++) {
    u32 *cv = &digest[8 * i];
    key(cv, l, 0, i);
    for (int s = 0; s < v.blocks; s++) {
      Entry *e = next_entry(entries + i * v.blocks + s);
      note(e, cv, columns + i * v.bytes() + 64 * s, COLUMN, s);
      memcpy(cv, e->digest, 32);
      if (erased[i] == s + 1) e->tag = 0;
    }
  }
  entries += n * v.blocks;
  for (int height = 1; height <= v.bits; height++) {
    vector<u32> up(8 * (n >> height));
#pragma omp parallel for
    for (long i = 0; i < n >> height; i++) {
      u32 cv[8];
      Entry *e = next_entry(entries + i);
      key(cv, l, height, i);
      note(e, cv, &digest[16 * i], NODE, 0);
      memcpy(&up[8 * i], e->digest, 32);
    }
    entries += n >> height;
    digest.swap(up);
  }
  return !memcmp(&digest[0], v.root, 32);
}

// The honest prover's columns: the first level from its memory, and later ones from the folded table
static bool record_trees() {
  record = (Entry *)big(sizeof(Entry) << RECORD_BITS);
  u8 *columns = (u8 *)big(level[0].points() * 512);
  for (long i = 0; i < level[0].points(); i++) first_column(i, (u64 *)(columns + 512 * i));
  bool roots = record_tree(0, columns);
  vector<K> message(level[0].k);
#pragma omp parallel for
  for (long I = 0; I < level[0].k; I++) {
    u8 c[512];
    for (int row = 0; row < 128; row++)
      for (int t = 0; t < 4; t++) {
        u8 *p = table_byte(batch.in, I, row, t);
        c[row / 8 * 32 + 8 * t + row % 8] = p ? *p : 0;
      }
    message[I] = fu(fold_column(0, c));
  }
  for (int l = 1; l < levels; l++) {
    Level &v = level[l];
    vector<K> next(v.k);
    for (long I = 0; I < v.k; I++) next[I] = fu(fdot((F *)&message[16 * I], v.weight, 16));
#pragma omp parallel for
    for (int g = 0; g < 4; g++) {
      V *a = (V *)aligned_alloc(64, 64 * v.points());
      for (long i = 0; i < v.points(); i++) a[i] = i < v.k ? VL(&message[16 * i + 4 * g]) : ZE;
      evaluate(a, v.bits, 0);
      for (long i = 0; i < v.points(); i++)
        for (int j = 0; j < 4; j++) put_later_entry(columns + 256 * i, 4 * g + j, ((F *)(a + i))[j]);
      free(a);
    }
    roots &= record_tree(l, columns);
    message.swap(next);
  }
  munmap(columns, level[0].points() * 512);
  return roots && !memcmp(&message[0], sent_vector(), 16 * message.size());
}

// ---- The walk
static u32 *by_digest;
static const int TABLE_BITS = 26;
static long lookups;
static u64 slot_of_digest(const u32 *d) { return *(const u64 *)d * 0x9E3779B97F4A7C15 >> (64 - TABLE_BITS); }

static void index_record() {
  by_digest = (u32 *)big(4L << TABLE_BITS);
  for (long i = 0; i < 1L << RECORD_BITS; i++) {
    if (!record[i].tag) continue;
    u64 s = slot_of_digest(record[i].digest);
    while (by_digest[s]) s = (s + 1) & ((1L << TABLE_BITS) - 1);
    by_digest[s] = i + 1;
  }
}
static const Entry *find(const u32 *digest, u32 tag) {
  for (u64 s = slot_of_digest(digest); by_digest[s]; s = (s + 1) & ((1L << TABLE_BITS) - 1)) {
    const Entry *e = record + by_digest[s] - 1;
    if (e->tag == tag && !memcmp(e->digest, digest, 32)) return e;
  }
  return 0;
}
static long walk(int l, int height, u32 index, const u32 *digest) {
  Level &v = level[l];
  u32 cv[8];
  key(cv, l, height, index);
  if (height) {
    const Entry *e = find(digest, NODE);
    if (!e || memcmp(e->cv, cv, 32)) return 1;
    return 1 + walk(l, height - 1, 2 * index, e->block) + walk(l, height - 1, 2 * index + 1, e->block + 8);
  }
  for (int s = v.blocks; s--;) {
    const Entry *e = find(digest, COLUMN | s << 8);
    if (!e) return v.blocks - s;
    memcpy(v.column + index * v.bytes() + 64 * s, e->block, 64);
    digest = e->cv;
  }
  v.have[index] = !memcmp(digest, cv, 32);
  return v.blocks;
}

// ---- Errors that the folds do not see: the first rows absorb a change in another row
static void plant(int l, u8 *c) {
  Level &v = level[l];
  if (l) {
    int row = 1 + random64() % 15;
    F a = random128();
    put_later_entry(c, 0, later_entry(c, 0) ^ fm(a, v.weight[row]));
    put_later_entry(c, row, later_entry(c, row) ^ fm(a, v.weight[0]));
    return;
  }
  static LM absorb;
  static bool ready;
  if (!ready) {
    F column[128], inverse[128];
    for (int i = 0; i < 128; i++) column[i] = fm(symbol_basis()[i & 31], v.weight[i >> 5]);
    if (!lm_inv(column, inverse)) abort();
    lm_make(&absorb, inverse);
    ready = true;
  }
  u8 change[512] = {}, b[16];
  int row = 4 + random64() % 124;
  for (int t = 0; t < 4; t++) change[row / 8 * 32 + 8 * t + row % 8] = random64() | !t;
  _mm_storeu_si128((F *)b, lm_ap(&absorb, fm(first_symbol(change, row, 0), v.weight[row])));
  for (int j = 0; j < 4; j++)
    for (int t = 0; t < 4; t++) change[8 * t + j] = b[4 * j + t];
  for (int i = 0; i < 512; i++) c[i] ^= change[i];
}

// An error in rows 0 to 2 that neither the folds nor the known weights see
static void plant_unmixed(int l, u8 *c) {
  F *e = level[l].weight, r[3] = {known_weight(0), known_weight(1), known_weight(2)};
  for (int i = 0; i < 3; i++) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    put_later_entry(c, i, later_entry(c, i) ^ fm(e[j], r[k]) ^ fm(e[k], r[j]));
  }
}

// ---- One level: find the points that g fits, choose Y, decode. g becomes the table, rows side by side.
static double planting;
static bool decode_level(int l, vector<K> &g, bool direct) {
  Level &v = level[l];
  long n = v.points(), e = v.folds * v.slack, need = v.k + 2 * e, fits = 0, found = 0;
  g.resize(n);
  evaluate((F *)&g[0], v.bits, 0);
  count.bf += transform_cost(v.bits);
  vector<u8> fit(n);
#pragma omp parallel for reduction(+ : fits, found)
  for (long i = 0; i < n; i++)
    if (v.have[i]) found++, fits += fit[i] = fe(fold_column(l, v.column + i * v.bytes()), uf(g[i]));
  (l ? count.ff : count.bf) += (double)found * (1 << v.folds);
  // The fullest coset of the least size that holds enough points
  Decoder D = {0, 0, (u64)n, v.k, e, direct};
  long best = 0;
  for (D.d = bits_for(need); D.d <= v.bits && best < need; D.d++) {
    best = 0;
    for (long o = 0; o < n; o += 1L << D.d)
      if (long s = std::count(&fit[o], &fit[o] + (1L << D.d), 1); s > best) best = s, D.o = o;
  }
  if (best < need) return printf("level %d: only %ld points fit\n", l, fits), false;
  long M = 1L << --D.d;
  D.in_y = &fit[D.o];
  for (long i = 0, left = best, drop = best - need; i < M; i++)
    if (D.in_y[i] && (long)(random64() % left--) < drop) D.in_y[i] = 0, drop--;
  double t = cpu_seconds();
  long errors = e + (!l && getenv("EXTRA") ? atol(getenv("EXTRA")) : 0);
  for (long i = 0, left = need, todo = errors; i < M; i++)
    if (D.in_y[i] && (long)(random64() % left--) < todo) {
      u8 *c = v.column + (D.o + i) * v.bytes();
      if (--todo || !known || l + 1 < levels)
        plant(l, c);
      else
        plant_unmixed(l, c);
      if (!fe(fold_column(l, c), uf(g[D.o + i]))) abort();
    }
  planting += cpu_seconds() - t;
  vector<V *> rows(l ? 4 : 8);
  for (V *&a : rows) a = (V *)big(64 * M);
#pragma omp parallel for
  for (long i = 0; i < M; i++) {
    const u8 *c = v.column + (D.o + i) * v.bytes();
    for (size_t j = 0; D.in_y[i] && j < 4 * rows.size(); j++)
      ((F *)(rows[j / 4] + i))[j % 4] = l ? later_entry(c, j)
                                          : first_symbol(c, 4 * j, 0) ^ first_symbol(c, 4 * j + 1, 1) ^
                                                first_symbol(c, 4 * j + 2, 2) ^ first_symbol(c, 4 * j + 3, 3);
  }
  bool ok = D.decode(rows, known == 1 ? fixed : fresh);
  printf("level %d: points %ld, found %ld, fit %ld, used %ld of a coset of 2^%d, unseen errors %ld, located %ld, %s\n", l,
         n, found, fits, need, D.d, errors, D.located, ok ? "decoded" : "refused");
  g.resize(4 * rows.size() * v.k);
  for (long i = 0; i < v.k; i++)
    for (size_t j = 0; j < rows.size(); j++) VS(&g[4 * (rows.size() * i + j)], rows[j][i]);
  for (V *a : rows) munmap(a, 64 * M);
  return ok;
}

static void numbers(const char *s, long Level::*field) {
  for (int l = 0; l < 8 && *s; l++) {
    char *end;
    level[l].*field = strtol(s, &end, 10);
    s = end + !!*end;
  }
}

int main(int c, char **v) {
  if (c < 7) return puts("extract format.kf records out wrong slacks found [direct]"), 1;
  setbuf(stdout, 0);
  batch.open(v[1], true);
  decoder_init();
  symbols_init();
  FILE *f = fopen(v[2], "rb");
  batch.records = (u8 *)big((long)batch.G.rec * batch.copies + 64);
  long n = fread(batch.records, batch.G.rec, batch.copies, f);
  fclose(f);
  if (getenv("KNOWN")) known = atoi(getenv("KNOWN"));
  numbers(v[5], &Level::slack);
  numbers(v[6], &Level::found);

  // The cheating prover tries until the verifier opens none of its false columns.
  levels = level_count();
  int bits, folds, tries = 0;
  long k;
  level_of(0, &bits, &folds, &k, level[0].root, level[0].challenge);
  vector<u32> wrong;
  for (long i = 0, left = atol(v[4]); i < 1L << bits; i++)
    if ((long)(random64() % ((1L << bits) - i)) < left) wrong.push_back(i), left--;
  wrong_column = wrong.data();
  wrong_columns = wrong.size();
  vector<u64> salt(batch.copies);
  for (bool seen = true; seen; tries++) {
    for (u64 &s : salt) s = random64();
    if (!batch.admit(n)) return puts("no record admitted"), 1;
    seen = !batch.prove(salt.data());
    for (u32 p : wrong) seen |= opened(p);
  }
  if (batch.skip) return puts("the test needs a full batch"), 1;
  f = fopen(v[3], "wb");
  fwrite(batch.file, 1, batch.size, f);
  fclose(f);
  for (int l = 0; l < levels; l++) {
    Level &w = level[l];
    level_of(l, &w.bits, &w.folds, &w.k, w.root, w.challenge);
    if (l && w.folds != 4) return puts("later levels must fold four times"), 1;
    w.blocks = l ? 4 : 8;
    w.weight[0] = F1;
    for (int j = 0; j < w.folds; j++)
      for (int i = 0; i < 1 << j; i++) {
        w.weight[i + (1 << j)] = fm(w.weight[i], w.challenge[j]);
        w.weight[i] ^= w.weight[i + (1 << j)];
      }
  }
  bool roots = record_trees();
  printf("false columns committed %zu, tries %d, calls recorded %ld, roots and last vector match the proof: %d\n",
         wrong.size(), tries, entries, roots);

  double t0 = cpu_seconds();
  index_record();
  for (int l = 0; l < levels; l++) {
    level[l].column = (u8 *)big(level[l].points() * level[l].bytes());
    level[l].have = (u8 *)big(level[l].points());
    lookups += walk(l, level[l].bits, 0, (u32 *)level[l].root);
  }
  double t1 = cpu_seconds();
  vector<K> g((K *)sent_vector(), (K *)sent_vector() + level[levels - 1].k);
  for (int l = levels; l--;)
    if (!decode_level(l, g, c > 7)) return 1;
  V *in = (V *)big(64 * batch.lanes * batch.groups);
#pragma omp parallel for
  for (long I = 0; I < level[0].k; I++)
    for (int j = 0; j < 32; j++) {
      u8 b[16];
      _mm_storeu_si128((F *)b, lm_ap(&coordinates, uf(g[32 * I + j])));
      for (int s = 0; s < 16; s++)
        if (u8 *p = table_byte(in, I, 4 * j + s / 4, s % 4)) *p = b[s];
    }
  double t2 = cpu_seconds() - planting;
  bool same = !memcmp(in, batch.in, 64 * batch.lanes * batch.groups);
  long passed = 0;
  batch.in = in;
  for (int i = 0; i < batch.groups; i++) passed += 8 - __builtin_popcount(batch.check_lanes(i, batch.file));
  printf("lookups 2^%.2f; products 2^%.2f: both factors in GF(2^32) 2^%.2f, one 2^%.2f, neither 2^%.2f\n", log2(lookups),
         log2(count.all()), log2(count.bb), log2(count.bf), log2(count.ff));
  printf("lanes equal the prover's: %d; slots that pass: %ld of %d\n", same, passed, batch.copies);
  fprintf(stderr, "core-seconds: walk %.1f, decoding %.1f, slot checks %.1f\n", t1 - t0, t2 - t1,
          cpu_seconds() - planting - t2);
  return !same || passed != batch.copies;
}
