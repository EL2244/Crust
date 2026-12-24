// A parallel validator for the rules of Appendix D, without proofs and transparent parts, on synthetic blocks.
// validator lg_cells lg_old envelope_bytes : prints the time to apply a block of each shape. See README.md.
#include "field.h"
#include <omp.h>
typedef uint32_t u32;
#include "blake3.h"
#define FOR(i, n) for (long i = 0; i < (long)(n); i++)
#define PAR _Pragma("omp parallel for schedule(dynamic, 64)")
enum { CORE = 192, DEPTH = 24 };
typedef struct { u64 w[4]; } D;
static u64 mix(u64 x) { x += 0x9e3779b97f4a7c15; x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9; x = (x ^ x >> 27) * 0x94d049bb133111eb; return x ^ x >> 31; }

// BLAKE2b-256 of eight strings of len bytes, stride apart, with a tag as personalization
static const u64 IV2[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                           0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
static const u8 SG[12][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
    {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
    {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
    {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
    {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3}};
#define ADD _mm512_add_epi64
#define G2(a, b, c, d, x, y) \
  v[a] = ADD(ADD(v[a], v[b]), x), v[d] = _mm512_ror_epi64(vx(v[d], v[a]), 32), v[c] = ADD(v[c], v[d]), \
  v[b] = _mm512_ror_epi64(vx(v[b], v[c]), 24), v[a] = ADD(ADD(v[a], v[b]), y), \
  v[d] = _mm512_ror_epi64(vx(v[d], v[a]), 16), v[c] = ADD(v[c], v[d]), v[b] = _mm512_ror_epi64(vx(v[b], v[c]), 63)
static void b2x8(u64 tag, const void *in, long stride, long len, void *out, long ostride) { // len is a multiple of 8
  V h[8], v[16], m[16], at = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(stride));
  FOR(i, 8) h[i] = _mm512_set1_epi64(IV2[i] ^ (i ? i == 6 ? tag : 0 : 0x01010020));
  for (long o = 0; o < len; o += 128) {
    int last = o + 128 >= len;
    FOR(i, 16) m[i] = o + 8 * i < len ? _mm512_i64gather_epi64(at, (u8 *)in + o + 8 * i, 1) : _mm512_setzero_si512();
    FOR(i, 8) v[i] = h[i], v[8 + i] = _mm512_set1_epi64(IV2[i] ^ (i == 4 ? last ? len : o + 128 : i == 6 && last ? -1 : 0));
    _Pragma("GCC unroll 12") for (int r = 0; r < 12; r++) {
      const u8 *s = SG[r];
      G2(0, 4, 8, 12, m[s[0]], m[s[1]]); G2(1, 5, 9, 13, m[s[2]], m[s[3]]);
      G2(2, 6, 10, 14, m[s[4]], m[s[5]]); G2(3, 7, 11, 15, m[s[6]], m[s[7]]);
      G2(0, 5, 10, 15, m[s[8]], m[s[9]]); G2(1, 6, 11, 12, m[s[10]], m[s[11]]);
      G2(2, 7, 8, 13, m[s[12]], m[s[13]]); G2(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    FOR(i, 8) h[i] = vx3(h[i], v[i], v[8 + i]);
  }
  u64 t[4][8];
  FOR(i, 4) VS(t[i], h[i]);
  FOR(l, 8) FOR(i, 4) ((u64 *)((u8 *)out + l * ostride))[i] = t[i][l];
}
// keyed BLAKE3 of sixteen strings of len <= 1024 bytes, contiguous at a stride; word i of the key is tag + i
static void b3x16(u32 tag, const void *in, int stride, int len, D *out) {
  V cv[8], m[16], at = _mm512_mullo_epi32(IOTA16, _mm512_set1_epi32(stride));
  FOR(i, 8) cv[i] = _mm512_set1_epi32(tag + i);
  for (int o = 0; o < len; o += 64) {
    int n = len - o < 64 ? len - o : 64;
    FOR(i, 16) m[i] = 4 * i < n ? _mm512_i32gather_epi32(at, (u8 *)in + o + 4 * i, 1) : _mm512_setzero_si512();
    b3c16(cv, m, _mm512_setzero_si512(), n, B3K | (o ? 0 : B3S) | (o + 64 >= len ? B3E | B3R : 0), cv, 0);
  }
  FOR(i, 8) _mm512_i32scatter_epi32((u32 *)out + i, _mm512_slli_epi32(IOTA16, 3), cv[i], 4);
}

// state: a table of nullifiers under a private key, a trie over all of them with a hash chain at each leaf, past blocks
static u64 *table, mask, nold, secret;
static D *trie, roots[1 << 14], hashes[1 << 14], *nf, *item, *level, *txid;
static long *slot;
static D old(u64 i) { return (D){mix(4 * i), mix(4 * i + 1), mix(4 * i + 2), mix(4 * i + 3)}; }
static long file(const D *x, u64 index) { // the slot taken, or -1 if x is there already. Slot: 24 bits of hash, 40 of index
  u64 h = mix(x->w[0] ^ secret) ^ mix(x->w[3] + secret), mine = h >> 40 << 40 | (index + 1);
  for (u64 s = h & mask;; s = (s + 1) & mask) {
    u64 y = table[s];
    if (!y && (y = __sync_val_compare_and_swap(table + s, 0, mine), !y)) return s;
    if (y >> 40 == h >> 40) {
      u64 j = (y << 24 >> 24) - 1;
      D z = j < nold ? old(j) : nf[j - nold];
      if (!memcmp(&z, x, 32)) return -1;
    }
  }
}

typedef struct { u32 cells, exponent, token, expiry; D seed; } Head;
static long n, c, cell;
static u8 *body;
static Head *head;
static u64 *order, *spare;
static u32 *dirty;

static int apply(u32 height) {
  long ntx = n / c, bad = 0;
  PAR FOR(g, ntx / 16) {
    static __thread D part[16][2][19], top[16][4], msg[16][3], m[3][16], gate[16][2], lk0[16];
    static __thread struct { u64 w[48]; } fact[16];
    static __thread D pair[16][2];
    static __thread u64 agg[16][10] = {[0 ... 15] = {1, 0, 1, 2, 3, 4}}; // two fixed words, the format's digest, the fact
    const Head *h = head + 16 * g;
    const u8 *b = body + 16 * g * c * cell;
    for (int k = 0; k < 16; k += 8) {
      FOR(i, c) b2x8(1, b + (k * c + i) * cell, c * cell, CORE, &part[k][0][i], sizeof *part),
                b2x8(2, b + (k * c + i) * cell + CORE, c * cell, cell - CORE, &part[k][1][i], sizeof *part);
      FOR(j, 2) b2x8(3 + j, part[k][j], sizeof *part, 32 * c, &top[k][j], sizeof *top);
      FOR(l, 8) top[k + l][2] = (D){0}, top[k + l][3] = (D){h[k + l].cells, h[k + l].exponent, h[k + l].expiry, 7};
      b2x8(5, top[k], sizeof *top, 128, txid + 16 * g + k, 32);
      b2x8(6, top[k], sizeof *top, 128, msg[k], sizeof *msg); // the sighash; no transparent input adds to it here
      FOR(s, 3) {
        FOR(l, 8) msg[k + l][1] = hashes[(h[k + l].expiry - 64 - (int[]){32, 1216, 8192}[s]) & 16383], msg[k + l][2] = (D){s};
        b2x8(7, msg[k], sizeof *msg, 96, m[s] + k, 32);
      }
    }
    int tokens = 0, wrong = 0;
    FOR(l, 16) tokens |= h[l].token, wrong |= h[l].expiry % 8 || height < h[l].expiry - 53 || height > h[l].expiry || h[l].exponent > 5;
    if (tokens) { // mask from the seed, the gate, and the link; the synthetic links are not compared
      FOR(l, 16) gate[l][0] = gate[l][1] = h[l].seed;
      FOR(r, 4) b3x16(10 + r, gate, 64, 64, lk0), gate[r][1] = lk0[r];
    }
    FOR(i, c) {
      FOR(l, 16) {
        const D *q = (D *)(b + (l * c + i) * cell); // nf0 nf1 cm0 cm1 lk rk
        u64 *w = fact[l].w;
        w[0] = 3 + 256 * !i + 512 * (i == c - 1) + (1ULL << (32 + i));
        w[1] = i ? 0 : (4 * c + 1) << h[l].exponent;
        D f[7] = {roots[(h[l].expiry - 64) & 16383], q[2], q[3], m[0][l], q[4], i < c - 1 ? *(D *)((u8 *)(q + 4) + cell) : (D){0}, m[1][l]};
        memcpy(w + 2, f, 224), memcpy(w + 30, &m[2][l], 32), memcpy(w + 40, q, 64);
        long a = 2 * ((16 * g + l) * c + i);
        nf[a] = q[0], nf[a + 1] = q[1];
        FOR(j, 2) wrong |= !(q[j].w[0] | q[j].w[1] | q[j].w[2] | q[j].w[3]);
      }
      D e[16];
      b3x16(20, fact, sizeof *fact, 384, e);
      FOR(l, 16) memcpy(agg[l] + 6, e + l, 32);
      b3x16(21, agg, 80, 80, e);
      FOR(l, 16) item[(16 * g + l) * c + i] = e[l];
      FOR(j, 2) {
        FOR(l, 16) pair[l][0] = ((D *)(b + (l * c + i) * cell))[2 + j], pair[l][1] = (D){0, j ? 0 : h[l].token};
        b3x16(22, pair, 64, 64, e);
        FOR(l, 16) level[2 * ((16 * g + l) * c + i) + j] = e[l];
      }
    }
    if (wrong) bad = 1;
  }
  if (bad) return 0;
  PAR FOR(g, n / 16) {
    FOR(i, 32) { D *x = nf + 32 * g + i; __builtin_prefetch(table + ((mix(x->w[0] ^ secret) ^ mix(x->w[3] + secret)) & mask), 1); }
    FOR(i, 32) if ((slot[32 * g + i] = file(nf + 32 * g + i, nold + 32 * g + i)) < 0) bad = 1;
  }
  if (bad) {
    PAR FOR(i, 2 * n) if (slot[i] >= 0) table[slot[i]] = 0;
    return 0;
  }
  for (long k = 2 * n, o = 0; k >= 32; o += k, k /= 2) { PAR FOR(g, k / 32) b3x16(23, level + o + 32 * g, 64, 64, level + o + k + 16 * g); }
  for (long k = ntx, o = 0; k >= 32; o += k, k /= 2) { PAR FOR(g, k / 32) FOR(j, 2) b2x8(8, txid + o + 32 * g + 16 * j, 64, 64, txid + o + k + 16 * g + 8 * j, 32); }
  // the trie: sort by leaf and then by position in the block, extend the chains, and hash the paths
  static long start[4097];
  int T = omp_get_max_threads();
  long(*count)[4096] = calloc(T, sizeof *count);
  _Pragma("omp parallel") {
    int t = omp_get_thread_num();
    long lo = 2 * n * t / T, hi = 2 * n * (t + 1) / T;
    for (long i = lo; i < hi; i++) count[t][nf[i].w[0] >> 52]++;
    _Pragma("omp barrier") _Pragma("omp single") {
      long s = 0;
      FOR(p, 4096) { start[p] = s; FOR(u, T) { long x = count[u][p]; count[u][p] = s; s += x; } }
      start[4096] = s;
    }
    for (long i = lo; i < hi; i++) spare[count[t][nf[i].w[0] >> 52]++] = nf[i].w[0] >> (64 - DEPTH) << 32 | i;
    _Pragma("omp barrier") _Pragma("omp for schedule(dynamic)") FOR(p, 4096) {
      long at[4097] = {0};
      for (long i = start[p]; i < start[p + 1]; i++) at[(spare[i] >> 32 & 4095) + 1]++;
      FOR(j, 4096) at[j + 1] += at[j];
      for (long i = start[p]; i < start[p + 1]; i++) order[start[p] + at[spare[i] >> 32 & 4095]++] = spare[i];
    }
  }
  free(count);
  long k = 0;
  FOR(i, 2 * n) if (!i || order[i] >> 32 != order[i - 1] >> 32) spare[k] = i, dirty[k++] = 1 << DEPTH | order[i] >> 32;
  spare[k] = 2 * n;
  PAR FOR(g, (k + 15) / 16) {
    D pair[16][2], e[16];
    for (long r = 0, more = 2; more; r++) {
      if (more == 1) { // one long chain is left, and single calls are faster
        u32 key[8], o[16];
        FOR(i, 8) key[i] = 24 + i;
        FOR(l, 16) for (long j = 16 * g + l, i = r; j < k && spare[j] + i < spare[j + 1]; i++)
          pair[0][0] = trie[dirty[j]], pair[0][1] = nf[(u32)order[spare[j] + i]], b3c(key, (u32 *)pair, 0, 64, B3K | B3S | B3E | B3R, o), memcpy(trie + dirty[j], o, 32);
        break;
      }
      more = 0;
      FOR(l, 16) { long j = 16 * g + l; if (j < k && spare[j] + r < spare[j + 1]) pair[l][0] = trie[dirty[j]], pair[l][1] = nf[(u32)order[spare[j] + r]]; }
      b3x16(24, pair, 64, 64, e);
      FOR(l, 16) { long j = 16 * g + l; if (j < k && spare[j] + r < spare[j + 1]) trie[dirty[j]] = e[l], more += spare[j] + r + 1 < spare[j + 1]; }
    }
  }
  FOR(d, DEPTH) {
    long j = 0;
    FOR(i, k) if (!j || dirty[j - 1] != dirty[i] >> 1) dirty[j++] = dirty[i] >> 1;
    k = j;
    PAR FOR(g, (k + 15) / 16) {
      D pair[16][2], e[16];
      FOR(l, 16) if (16 * g + l < k) memcpy(pair[l], trie + 2L * dirty[16 * g + l], 64);
      b3x16(25, pair, 64, 64, e);
      FOR(l, 16) if (16 * g + l < k) trie[dirty[16 * g + l]] = e[l];
    }
  }
  return 1;
}

static void selftest() { // run.sh compares these two digests with Python's
  u64 in[16][40];
  D o[16];
  FOR(l, 16) FOR(i, 40) in[l][i] = l + i;
  b2x8(9, in, sizeof *in, 296, o, 32), printf("blake2b %016lx", o[5].w[0]);
  b3x16(9, in, sizeof *in, 296, o), printf(" blake3 %016lx\n", o[13].w[0]);
}

int main(int argc, char **v) {
  if (argc < 4) return selftest(), 0;
  long cells = 1L << atoi(v[1]);
  nold = 1L << atoi(v[2]), cell = CORE + atoi(v[3]), mask = 2 * nold - 1, secret = mix(nanos());
  table = big(8 * (mask + 1)), trie = big(64L << DEPTH), nf = big(64 * cells), item = big(32 * cells), level = big(128 * cells);
  txid = big(64 * cells), slot = big(16 * cells), order = big(16 * cells + 8), spare = big(16 * cells + 8), dirty = big(8 * cells);
  body = big(cells * cell), head = big(cells * sizeof *head);
  PAR FOR(i, nold) { D x = old(i); file(&x, i); }
  PAR FOR(i, 2L << DEPTH) trie[i] = old(i);
  FOR(i, 1 << 14) roots[i] = old(i + 5), hashes[i] = old(i + 99999);
  struct { const char *name; int c, token, ground, fault; } shape[] = {
      {"one cell each", 1}, {"19 cells each", 19}, {"tokens, nullifiers in 256 leaves", 1, 1, 16}, {"tokens, nullifiers in one leaf", 1, 1, 24},
      {"invalid: last nullifier is old", 1, 0, 0, 1}, {"invalid: last nullifier repeats", 1, 0, 0, 2}, {"invalid: last expiry", 1, 0, 0, 3}};
  FOR(s, 7) {
    double best[3];
    int ok;
    FOR(rep, 3) {
      c = shape[s].c, n = cells / (16 * c) * 16 * c;
      PAR FOR(i, n * cell / 8) ((u64 *)body)[i] = mix(i + ((s * 3 + rep + 1L) << 40));
      PAR FOR(i, n) FOR(j, 2) { u64 *w = (u64 *)(body + i * cell + 32 * j); *w = *w << shape[s].ground >> shape[s].ground; }
      PAR FOR(i, n / c) head[i] = (Head){c, i % 6, shape[s].token, 20000 + 8 * (i % 7), old(i)};
      if (shape[s].fault == 1) *(D *)(body + (n - 1) * cell) = old(12345);
      if (shape[s].fault == 2) memcpy(body + (n - 1) * cell, body, 32);
      if (shape[s].fault == 3) head[n / c - 1].expiry = 30000;
      u64 t = nanos();
      ok = apply(20000);
      best[rep] = (nanos() - t) / 1e9;
      if (ok) { PAR FOR(i, 2 * n) table[slot[i]] = 0; }
    }
    double a = best[0], b = best[1], m = best[2], med = a > b ? (b > m ? b : a > m ? m : a) : (a > m ? a : b > m ? m : b);
    printf("%-34s %s, %.2f us of core time a cell, %.0f s for 8.25 million\n", shape[s].name, ok ? "valid" : "refused",
           med * omp_get_max_threads() / n * 1e6, med * omp_get_max_threads() / n * 8.25e6);
  }
}
