// sh run.sh
// The construction of Section B without its proofs: issue 1,024 entries, shuffle them three times, follow and open them.
// The bounds and the table's length are those of a list of M entries, of which these are a sample.
// Arguments: E lambda kappa n n' l Q B_y B alpha cap. Checks go to stdout, times to stderr.
#include <math.h>
#include <stdio.h>
#include <time.h>
#include "blake3.h"
#include "kernels.h"
#include "table.h"
typedef int64_t i64;
enum { N = 1024, BATCH = 160, HOPS = 3, ITEMS = 24, NAME = 48, WIDE = 8256 };
enum { MATRIX, SEED, ROOT, ENTRY, HEADER, ITEM, OFFSET, TABLE_KEY, LOOK, BIRTH, POOL };
enum { HONEST, EXTREME, NARROW };

static int n, n1, l, m, rows, groups, name_len, gam, trits;
static i64 beta, By, B, Delta;
static double sigma_x, sigma_y, b_r;
static u64 mask, slots, *A;
static size_t header_bytes, entry_bytes, item_bytes;
static u8 domain[16][32];

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static int by_value(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static double median(double *t, int k) { qsort(t, k, sizeof *t, by_value); return t[k / 2]; }

// BLAKE3 of a domain string, which stands for par and the use, and up to three inputs; keyed if key is given.
static void hash(const u8 *key, int dom, const void *a, size_t la, const void *b, size_t lb, const void *c, size_t lc, void *out, size_t len) {
  blake3_hasher h;
  if (key) blake3_hasher_init_keyed(&h, key); else blake3_hasher_init(&h);
  blake3_hasher_update(&h, domain[dom], 32);
  blake3_hasher_update(&h, a, la); blake3_hasher_update(&h, b, lb); blake3_hasher_update(&h, c, lc);
  blake3_hasher_finalize(&h, out, len);
}
static i64 dist(u64 v) { i64 r = v & (Delta - 1); return r < Delta - r ? r : Delta - r; }
static int top(u64 v) { return v >> (kappa - 1) & 1; }
static int bit(u64 v) { return v >> (kappa - 2) & 1; }
static int rnd(u64 v) { return top(v + Delta / 2); }

// A name and a ternary key (s, f, g): each byte below 243 gives five digits.
static void expand(int dom, const void *a, size_t la, const void *b, size_t lb, const void *c, size_t lc, u8 *name, int8_t *key) {
  static u8 buf[NAME + 2048];
  static int8_t five[243][8];
  if (!five[0][0])
    for (int v = 0; v < 243; v++)
      for (int j = 0, w = v; j < 5; j++, w /= 3) five[v][j] = w % 3 - 1;
  int len = name_len + trits / 5 * 9 / 8 + 64;
  hash(0, dom, a, la, b, lb, c, lc, buf, len);
  memcpy(name, buf, name_len);
  name[0] = (name[0] & 127) | (dom == POOL) << 7;
  for (int i = name_len, k = 0; k < trits; i++)
    if (i == len) abort();
    else if (buf[i] < 243) { memcpy(key + k, five[buf[i]], 8); k += 5; }
}
static void offsets(const u8 *hd, const u8 *name, u64 *c) {
  static u8 buf[D * 8 + 64];
  hash(hd, OFFSET, name, name_len, 0, 0, 0, 0, buf, D * kappa / 8);
  unpack(buf, D, c);
}
static equation look_equation(const u8 *key, const u8 *name, u8 i) {
  u64 h[3];
  hash(key, LOOK, name, name_len, &i, 1, 0, 0, h, 24);
  return equation_of(slots, h);
}
// Rounded Box-Muller samples, which stand in for discrete Gaussians.
static void gauss(const u8 *key, u64 index, double sigma, i64 *out, int count) {
  static u64 r[8192];
  hash(key, SEED, &index, 8, 0, 0, 0, 0, r, 8 * count);
  for (int i = 0; i < count; i += 2) {
    double rad = sigma * sqrt(-2 * log(((r[i] >> 11) + 1) * 0x1p-53)), s, c;
    sincos((r[i + 1] >> 11) * 0x1p-53 * 2 * M_PI, &s, &c);
    out[i] = llround(rad * c); out[i + 1] = llround(rad * s);
  }
}
// acc[e] += K(key[e]) for N ternary keys
static void add_keys(const int8_t *key, u64 *acc) {
  static u8 *code;
  if (!code) code = mem((size_t)N * groups);
  for (int e = 0; e < N; e++) {
    const int8_t *k = key + (size_t)e * (trits + 8);
    for (int g = 0; g < groups; g++) {
      int c = 0;
      for (int j = 2; j >= 0; j--) c = 3 * c + 1 + (3 * g + j < n1 ? k[3 * g + j] : 0);
      code[(size_t)e * groups + g] = c;
    }
    for (int r = 0; r < n + l; r++) acc[(size_t)e * rows + r] += k[n1 + r];
  }
  shift_batch(A, rows, groups, code, N, acc);
}

// A list holds N packed entries, sorted by name. An item is the header, then the table.
static u8 *entry(u8 *list, int e) { return list + (size_t)e * entry_bytes; }
static int by_name(const void *a, const void *b) { return memcmp(*(u8 **)a, *(u8 **)b, name_len); }
static void put(u8 *list, u8 (*name)[NAME], const u64 *v) {
  static u8 *order[N];
  for (int e = 0; e < N; e++) order[e] = name[e];
  qsort(order, N, sizeof *order, by_name);
  for (int j = 0; j < N; j++) {
    int e = (order[j] - name[0]) / NAME;
    memcpy(entry(list, j), name[e], name_len);
    pack(v + (size_t)e * rows, n + l, entry(list, j) + name_len);
  }
}
static int find(u8 *list, const u8 *name) {
  int lo = 0, hi = N - 1;
  while (lo < hi) { int mid = (lo + hi) / 2; if (memcmp(entry(list, mid), name, name_len) < 0) lo = mid + 1; else hi = mid; }
  return memcmp(entry(list, lo), name, name_len) ? -1 : lo;
}
static void root(u8 *list, u64 ctx, u8 *out) {
  static u8 digest[N][NAME];
  u64 head[2] = {ctx, N};
  for (int e = 0; e < N; e++) hash(0, ENTRY, entry(list, e), entry_bytes, 0, 0, 0, 0, digest[e], name_len);
  hash(0, ROOT, head, 16, digest, sizeof digest, 0, 0, out, name_len);
}

typedef struct { u8 name[NAME]; u64 *x; u64 *mu; } owner;   // x = (s, f, g)
typedef struct { u8 *bytes, rho[NAME], hd[NAME], key[32]; } item;
static double time_lists, time_products, time_rest, time_header;
static int listed;

// Hop. EXTREME is a mixer that knows the keys of the first D owners: row i points along the key of owner i, and all
// masking noise is at its bound. NARROW is the same mixer under a relation that asks for hint bits only within B.
static int hop(int mode, u64 ctx, u8 *in, u8 *out, item *J, const owner *o) {
  static u64 *R, *U, *P, *V, c[D] __attribute__((aligned(64)));
  static i64 row[8192], y[D];
  static int8_t *delta;
  static u8 name[N][NAME];
  if (!R) R = mem(8ul * D * 4096), U = mem(8ul * D * 4096), P = mem(8ul * N * 4096), V = mem(8ul * 4096 * D), delta = mem(N * 8192ul);
  u8 seed[32] = {mode}, coins[32], t[D / 8];
  double t0 = now(), t1;
  root(in, ctx, J->rho);
  time_lists = (t1 = now()) - t0;
  hash(seed, SEED, J->rho, name_len, 0, 0, 0, 0, coins, 32);
  for (int i = 0; i < D; i++) {
    if (mode == HONEST)
      for (u64 attempt = 0, norm = -1; norm > b_r * b_r; attempt++) {
        gauss(coins, attempt << 32 | i, sigma_x, row, m);
        norm = 0;
        for (int j = 0; j < m; j++) norm += row[j] * row[j];
      }
    else
      for (i64 j = 0, a = b_r / sqrt(m); j < m; j++)   // (r, e) along (f, -s)
        row[j] = j < n ? ((i64)o[i].x[n1 + j] < 0 ? -a : a) : ((i64)o[i].x[j - n] < 0 ? a : -a);
    memcpy(R + (size_t)i * n, row, 8 * n);
    memcpy(U + (size_t)i * n1, row + n, 8 * n1);
  }
  product_batch(R, n, A, rows, n1, V);
  for (int i = 0; i < D; i++)
    for (int j = 0; j < n1; j++) U[(size_t)i * n1 + j] += V[(size_t)j * D + i];
  pack(U, (size_t)D * n1, J->bytes);
  hash(0, HEADER, J->rho, name_len, J->bytes, header_bytes, 0, 0, J->hd, name_len);
  hash(J->hd, TABLE_KEY, 0, 0, 0, 0, 0, 0, J->key, 32);
  table T = table_new(slots);
  int ok = 1;
  time_header = (t0 = now()) - t1;
  for (int e = 0; e < N; e++) unpack(entry(in, e) + name_len, rows, P + (size_t)e * rows);
  time_rest = (t1 = now()) - t0;
  product_batch(R, n, P, rows, N, V);
  time_products = (t0 = now()) - t1;
  listed = 0;
  for (int e = 0; e < N; e++) {
    const u8 *a = entry(in, e);
    offsets(J->hd, a, c);
    gauss(coins, (u64)1 << 63 | e, sigma_y, y, D);
    memset(t, 0, sizeof t);
    for (int i = 0; i < D; i++) {
      if (mode != HONEST) y[i] = i < D / 2 || y[i] > 0 ? By : -By;
      if (llabs(y[i]) > By) abort();
      u64 v = V[(size_t)e * D + i] + y[i] + c[i];
      t[i / 8] |= top(v) << i % 8;
      if (dist(v) <= (mode == NARROW ? B : 2 * B)) ok &= table_add(T, look_equation(J->key, a, i), bit(v)), listed++;
    }
    expand(POOL, J->hd, name_len, a, name_len, t, sizeof t, name[e], delta + (size_t)e * (trits + 8));
  }
  time_rest += (t1 = now()) - t0;
  add_keys(delta, P);
  time_products += (t0 = now()) - t1;
  put(out, name, P);
  time_rest += (t1 = now()) - t0;
  u8 rho[NAME];
  root(out, ctx, rho);
  time_lists += now() - t1;
  table_solve(T);
  memcpy(J->bytes + header_bytes, T.T, slots / 8 + 1);
  table_free(T);
  for (int e = 1; e < N; e++) ok &= memcmp(entry(out, e - 1), entry(out, e), name_len) < 0;
  return ok;
}

// The part of Fol after the product w = U s. Returns the number of hint bits asked for.
static int finish(owner *o, const item *J, const u64 *w) {
  static u64 c[D] __attribute__((aligned(64)));
  static int8_t delta[8192];
  u8 t[D / 8] = {0}, old[NAME];
  int asked = 0;
  offsets(J->hd, o->name, c);
  for (int i = 0; i < D; i++) {
    u64 v = w[i] + c[i];
    int b = top(v);
    if (dist(v) <= B) b = rnd(v) ^ table_look(J->bytes + header_bytes, look_equation(J->key, o->name, i)), asked++;
    t[i / 8] |= b << i % 8;
  }
  memcpy(old, o->name, name_len);
  expand(POOL, J->hd, name_len, old, name_len, t, sizeof t, o->name, delta);
  for (int j = 0; j < trits; j++) o->x[j] += delta[j];
  return asked;
}
// What an owner hashes to check an item against the chain: hd = H(rho, U), which is compared here, and a digest of the rest,
// which is computed for its cost only: the chain's copy is not modelled.
static int check_item(const item *J) {
  u8 hd[NAME], digest[NAME];
  hash(0, HEADER, J->rho, name_len, J->bytes, header_bytes, 0, 0, hd, name_len);
  hash(0, ITEM, hd, name_len, J->bytes + header_bytes, item_bytes - header_bytes, 0, 0, digest, name_len);
  return !memcmp(hd, J->hd, name_len);
}
// Acc, by a plain loop
static int accept(const owner *o, const u8 *e) {
  static u64 v[4096] __attribute__((aligned(64)));
  unpack(e + name_len, rows, v);
  for (int j = 0; j < trits; j++) if (llabs((i64)o->x[j]) > beta) return 0;
  for (int j = 0; j < n1; j++)
    for (int r = 0; r < n + l; r++) v[r] -= o->x[j] * A[(size_t)j * rows + r];
  for (int r = 0; r < n + l; r++)
    if ((v[r] - o->x[n1 + r] - (r < n ? 0 : o->mu[r - n] << gam)) & mask) return 0;
  return 1;
}

int main(int argc, char **argv) {
  if (argc != 12) return 1;
  i64 E = atoll(argv[1]), lambda = atoi(argv[2]), Q = atoll(argv[7]);
  set_kappa(atoi(argv[3]));
  n = atoi(argv[4]), n1 = atoi(argv[5]), l = atoi(argv[6]), By = atoll(argv[8]), B = atoll(argv[9]);
  m = n + n1, trits = m + l, beta = E + 2, mask = ((u64)1 << kappa) - 1, Delta = (i64)1 << (kappa - 1);
  while ((1 << gam) <= 2 * beta) gam++;
  sigma_x = lambda == 128 ? 6.7 : 8.9, b_r = atof(argv[10]) * sigma_x * sqrt(m), sigma_y = sigma_x * beta * sqrt(m) * sqrt(Q + 1);
  name_len = lambda == 128 ? 32 : 48, slots = 1.06 * atof(argv[11]);
  rows = (n + l + TILE - 1) / TILE * TILE, groups = (n1 + 2) / 3;
  header_bytes = (size_t)D * n1 * kappa / 8, entry_bytes = name_len + ((n + l) * kappa + 7) / 8, item_bytes = header_bytes + slots / 8 + 1;
  for (int i = 0; i < 16; i++) { int par[3] = {i, kappa, n}; hash(0, 15, par, sizeof par, 0, 0, 0, 0, domain[i], 32); }
  A = mem(8ul * 3 * groups * rows);
  for (u64 j = 0; j < (u64)n1; j++) hash(0, MATRIX, &j, 8, 0, 0, 0, 0, A + j * rows, 8 * (n + l));

  // Owners 0 .. N/2 - 1 hold keys as large as E - HOPS earlier hops could make them. The others are newly issued.
  owner *o = mem(N * sizeof *o), *saved = mem(N * sizeof *o);
  u64 *S = mem(8ul * N * WIDE), *S2 = mem(8ul * N * WIDE), *P = mem(8ul * N * rows), *w = mem(8ul * N * D);
  int8_t *key = mem(N * 8192ul);
  u8 (*name)[NAME] = mem(N * NAME), *list[2] = {mem(N * entry_bytes + 1024), mem(N * entry_bytes + 1024)};
  for (int round = 0; round < 2; round++) {   // the address's key, then the shift of the issue
    for (u64 e = 0; e < N; e++) {
      int8_t *k = key + e * (trits + 8);
      expand(BIRTH, &e, 8, &round, 4, 0, 0, name[e], k);
      o[e].x = S + e * WIDE, o[e].mu = S + e * WIDE + 8000;
      for (int j = 0; j < trits; j++) {
        if (e < N / 2) k[j] = round ? 0 : k[j] | 1;
        o[e].x[j] += k[j] * (e < N / 2 ? beta - HOPS : 1);
      }
      memcpy(o[e].name, name[e], name_len);
    }
    add_keys(key, P);
    for (size_t i = 0; !round && i < (size_t)N / 2 * rows; i++) P[i] *= beta - HOPS;
  }
  for (u64 e = 0; e < N; e++) {
    hash(0, SEED, &e, 8, 0, 0, 0, 0, o[e].mu, 8 * l);
    for (int r = 0; r < l; r++) o[e].mu[r] &= mask >> gam, P[e * rows + n + r] += o[e].mu[r] << gam;
  }
  put(list[0], name, P);

  printf("kappa %d n %d n' %d l %d, horizon %d: entry %zu bytes, item %zu bytes\n", kappa, n, n1, l, (int)E, entry_bytes, item_bytes);
  item J = {mem(item_bytes + 64)};
  u64 *U = mem(8ul * D * n1);
  static const char *what[] = {"honest hop", "hop at the bounds", "the same, with hint bits only within B"};
  static const int mode[] = {HONEST, NARROW, EXTREME, HONEST};
  double mix[4][3];
  for (int h = 0, cur = 0; h < 4; h++) {
    int ok = hop(mode[h], h, list[cur], list[!cur], &J, o) && check_item(&J), found = 0, asked = 0, opened = 0;
    mix[0][h / 3] = time_products / N, mix[1][h / 3] = time_rest / N, mix[2][h / 3] = time_lists / N, mix[3][h / 3] = time_header;
    if (mode[h] == NARROW) { memcpy(saved, o, N * sizeof *o); memcpy(S2, S, 8ul * N * WIDE); }
    unpack(J.bytes, (size_t)D * n1, U);
    product_batch(U, n1, S, WIDE, N, w);
    for (int e = 0; e < N; e++) {
      if (e % 64 == 0) {
        u64 one[D];
        product_packed(J.bytes, n1, o[e].x, one);
        for (int i = 0; i < D; i++) ok &= !((one[i] ^ w[e * D + i]) & mask);
      }
      asked += finish(o + e, &J, w + e * D);
      int at = find(list[!cur], o[e].name);
      found += at >= 0;
      if (e % 64 == 0) opened += at >= 0 && accept(o + e, entry(list[!cur], at));
    }
    printf("  %s: %s, %d pairs listed, %d asked, %d of %d owners find their entry, %d of %d tested open it\n",
           what[mode[h]], ok ? "built" : "FAILED", listed, asked, found, N, opened, N / 64);
    if (h == 3) {   // owner 1 holds a key of norm beta
      const u8 *mine = entry(list[!cur], find(list[!cur], o[1].name));
      int right = accept(o + 1, mine), other = accept(o + 2, mine), payload, bound;
      o[1].mu[0] ^= 1, payload = accept(o + 1, mine), o[1].mu[0] ^= 1;
      i64 most = 0, keep = beta;
      for (int j = 0; j < trits; j++) if (llabs((i64)o[1].x[j]) > most) most = llabs((i64)o[1].x[j]);
      beta = most - 1, bound = accept(o + 1, mine), beta = keep;
      printf("  Acc: the owner %d, another owner's key %d, another payload %d, a key above the bound %d\n", right, other, payload, bound);
    }
    if (mode[h] == NARROW) { memcpy(o, saved, N * sizeof *o); memcpy(S, S2, 8ul * N * WIDE); }
    else cur = !cur;
  }

  // Times for an owner. Each step reads its item from memory, as when a trail is replayed.
  item *trail = mem(ITEMS * sizeof *trail);
  for (int h = 0; h < ITEMS; h++) { trail[h] = J; trail[h].bytes = memcpy(mem(item_bytes + 64), J.bytes, item_bytes); }
  double t[3][ITEMS], t0;
  for (int h = 0; h < ITEMS; h++) { t0 = now(); if (!check_item(trail + h)) abort(); t[0][h] = now() - t0; }
  for (int h = 0; h < ITEMS; h++) {
    t0 = now(); product_packed(trail[h].bytes, n1, o[0].x, w); finish(o, trail + h, w); t[1][h] = now() - t0;
  }
  for (int h = 0; h < ITEMS; h++) {
    t0 = now();
    unpack(trail[h].bytes, (size_t)D * n1, U);
    product_batch(U, n1, S, WIDE, BATCH, w);
    for (int e = 0; e < BATCH; e++) finish(o + e, trail + h, w + e * D);
    t[2][h] = (now() - t0) / BATCH;
  }
  fprintf(stderr, "kappa %d ms: hash item %.2f, follow one %.3f, follow in a batch %.3f; mixer per entry %.3f = products %.3f + other %.3f + hash lists %.3f; header %.0f\n",
          kappa, median(t[0], ITEMS), median(t[1], ITEMS), median(t[2], ITEMS), mix[0][1] + mix[1][1] + mix[2][1], mix[0][1], mix[1][1], mix[2][1], mix[3][1]);
}
