// The sealer's transcript, its table, and the fold of the table under a weight.
#define _GNU_SOURCE
#include <malloc.h>
#include <pthread.h>
#include "interface.h"
#include "blake3.h"
#include "oracle.h"
int CH, KQ, Gg, Ga[2], GnEu, GnU, GLN, GNH, GCL, C0, C1, H0, H1, GNL, Gmo, tr_pl, tr_np[3], tr_gx, gk_ch;
u8 *pool_;
size_t poolz;
F *tr_pad[3], tr_true[4096];
u32 g_fd[8], g_rank, g_sm[8], tr_n0, tr_nn, seal_state[4][8][8];
int seal_count[8], seal_tail, seal_lazy; // lazy: a cheating sealer that skips grinding before the tail
double seal_grinding; // milliseconds spent on nonces
double seal_tries, seal_expected; // number of tries, and its mean
extern const u32 *ly_ct;
void ly_init(int), ly_trace(V *, const V *), ly_prove(Tr *, Wt *, F *);

// The kernels' thread-local tables lie in every thread's stack.
__attribute__((constructor)) static void stacks(void) {
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setstacksize(&a, 64 << 20);
  pthread_setattr_default_np(&a);
  setenv("RUST_MIN_STACK", "67108864", 0);
}
void tr_init(Tr *t, u8 *proof, size_t len, int unused) {
  memset(t, 0, sizeof *t);
  t->pf = proof;
  t->len = len;
  t->buf = malloc(1 << 21);
}
void tr_free(Tr *t) { free(t->buf); }
void tr_pub(Tr *t, const void *p, size_t n) {
  if (t->nb + n > 1 << 21) abort();
  memcpy(t->buf + t->nb, p, n);
  t->nb += n;
}
void tr_raw(Tr *t, void *p, size_t n) {
  if (t->n + n > t->len) abort();
  memcpy(t->pf + t->n, p, n);
  t->n += n;
}
void tr_sendb(Tr *t, void *p, size_t n) {
  tr_raw(t, p, n);
  tr_pub(t, p, n);
}
void tr_pair(Tr *t, const F *m) { tr_sendb(t, (void *)m, 32); }

// length, round, the digest of the last bundle from round 2 on, and the message
static void absorb(Tr *t, u32 round, u32 *st) {
  u8 b[192] = {0};
  u32 h[8], head[2] = {t->nb, round};
  size_t n = 8, p = 0;
  memcpy(h, seal_state[ABSORB][0], 32);
  memcpy(b, head, 8);
  if (round > 1) memcpy(b + 8, t->st, 32), n = 40;
  u64 bits = __builtin_bswap64(8 * (704 + n + t->nb));
  for (;;) {
    size_t c = t->nb - p < 64 - n ? t->nb - p : 64 - n;
    memcpy(b + n, t->buf + p, c);
    p += c;
    n += c;
    if (n < 64) break;
    shc(h, b);
    n = 0;
  }
  memset(b + n, 0, 128 - n);
  b[n] = 128;
  memcpy(b + (n < 56 ? 56 : 120), &bits, 8);
  shc(h, b);
  if (n >= 56) shc(h, b + 64);
  for (int i = 0; i < 8; i++) st[i] = __builtin_bswap32(h[i]);
  t->nb = 0;
}
static void squeeze16(const u32 *st, V nonce, u32 round, V j, V *o) {
  V h[8], w[16] = {0};
  seal_start(h, SQUEEZE, 0);
  for (int i = 0; i < 8; i++) w[i] = _mm512_set1_epi32(st[i]);
  w[8] = nonce;
  w[10] = _mm512_set1_epi32(round);
  w[11] = j;
  w[12] = _mm512_set1_epi32(128);
  w[15] = _mm512_set1_epi32(__builtin_bswap32(8 * (704 + 48)));
  s16(h, w, o, 1);
}
static u32 search(const u32 *st, u32 round, u32 mask, u32 from, u32 to) {
  V o[8];
  for (u32 n = from; n < to; n += 16) {
    squeeze16(st, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(n)), round, _mm512_setzero_si512(), o);
    __mmask16 q = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32(mask));
    if (q) return n + __builtin_ctz(q);
  }
  return -1;
}
// Block 0 of a bundle holds the grinding bits and one challenge, block 1 is its digest, and the others hold two challenges each.
void tr_xof(Tr *t, int g, F *out, size_t n) {
  g = g == -99 ? 0 : g + tr_gx;
  if (g < 0 || g > 30) abort();
  u32 st[8], round = ++t->rd, nonce = 0;
  absorb(t, round, st);
  if (g) {
    u32 mask = ~0u >> 32 - g;
    double t0 = now();
    nonce = seal_lazy && !seal_tail ? tr_n0 : -1;
    for (u32 from = tr_n0; !~nonce; from += g > 15 ? 64 << 11 : 1 << 11) {
      if (g <= 15) {
        nonce = search(st, round, mask, from, from + (1 << 11));
        continue;
      }
      _Pragma("omp parallel for schedule(dynamic)")
      for (u32 c = 0; c < 64; c++) {
        if (from + (c << 11) > *(volatile u32 *)&nonce) continue;
        u32 x = search(st, round, mask, from + (c << 11), from + (c + 1 << 11));
        _Pragma("omp critical")
        if (x < nonce) nonce = x;
      }
    }
    seal_grinding += now() - t0;
    seal_expected += 1L << g;
    seal_tries += nonce - tr_n0 + 1;
    tr_nn = nonce;
    int nz = g <= 10 ? 2 : g <= 18 ? 3 : 4;
    if (nz < 4 && nonce >> 8 * nz) abort();
    if (!seal_tail) tr_raw(t, &nonce, nz);
  }
  for (u32 j = 0, k = 0; j < 2 || k < n; j += 16) {
    V o[16] = {0}, u[16];
    squeeze16(st, _mm512_set1_epi32(nonce), round, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(j)), o);
    b3t16((u8 *)o, 64, u);
    for (u32 i = 0; i < 16; i++) {
      const F *b = (F *)(u + i);
      if (j + i == 1)
        memcpy(t->st, b, 32);
      else
        for (int h = !(j + i); h < 2 && k < n; h++) out[k++] = b[h];
    }
  }
}

// All tables come from here (the build renames mmap), so that a new format can release those of the old one.
#undef mmap
void *mmap(void *, size_t, int, int, int, off_t);
static struct {
  void *p;
  size_t n;
} maps[1024];
static int nmaps;
void *seal_map(void *a, size_t n, int prot, int flags, int fd, off_t off) {
  void *p = mmap(a, n, prot, flags, fd, off);
  int i = __atomic_fetch_add(&nmaps, 1, __ATOMIC_RELAXED);
  if (p == MAP_FAILED || i >= 1024) abort();
  maps[i].p = p, maps[i].n = n;
  return p;
}
static V *IN, *RAW;
// d = g, a0, a1, c0, c1, h0, h1, LN, CH, NH, CL, X
void seal_init(const int *d, const char *shape, const u32 *constants, int *header) {
  while (nmaps) nmaps--, munmap(maps[nmaps].p, maps[nmaps].n);
  mallopt(M_MMAP_THRESHOLD, 32 << 20); // keep freed memory for the next seal
  mallopt(M_TRIM_THRESHOLD, 1 << 30);
  mallopt(M_TOP_PAD, 64 << 20);
  f_init();
  Gg = d[0], Ga[0] = d[1], Ga[1] = d[2], C0 = d[3], C1 = d[4], H0 = d[5], H1 = d[6];
  GLN = d[7], CH = d[8], GNH = d[9], GCL = d[10];
  GNL = 1 + !!Ga[1];
  GnEu = C0 * Ga[0] + C1 * Ga[1];
  GnU = 4 * GnEu + H0 * Ga[0] + H1 * Ga[1];
  ly_ct = constants;
  poolz = 0;
  pc_init(GLN, d[11], shape, 1);
  pc_hdr(header);
  ly_init(1);
  pool_ = big(poolz + 4095 & -4096L);
  IN = big(INBYTES(GLN));
  RAW = big((((size_t)GCL << GNH) + 2) * TS * 64);
  pc_pool();
}
// 32 tags of 704 bytes, by kind and level
void seal_tags(const u8 *tags) {
  for (int i = 0; i < 32; i++) {
    u32 *h = seal_state[i / 8][i % 8];
    memcpy(h, B3IV, 32); // SHA-256 starts from the same words
    for (int b = 0; b < 11; b++) shc(h, tags + 704 * i + 64 * b);
  }
}
V *seal_block(long unit, long al) { return BLK(IN, unit, al); }
V *seal_inputs(long tile, long al) { return RAW + ((tile << Gg) + al) * TS; }
void seal_trace(void) { ly_trace(IN, RAW); }
void seal_commit(Tr *t) { pc_commit(t, IN); }
void seal_layers(Tr *t, Wt *w, F *folds) { ly_prove(t, w, folds); }
void seal_open(Tr *t, const Wt *w) { pc_open(t, IN, w); }

AI V gab(V x, const u64 *m) {
  V r;
  asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0" : "=v"(r) : "v"(x), "m"(*m));
  return r;
}
#define AFFINE _mm512_gf2p8affine_epi64_epi8
// s[64 L + z] = sum over blocks and instances of the weight times bit z of lane L
void seal_fold(const Wt *w, const F *low, F *s) {
  u8 b[4][64];
  for (int q = 0; q < 8; q++)
    for (int n = 0; n < 8; n++) b[0][8 * q + 7 - n] = 8 * n + q, b[2][8 * q + 7 - n] = 16 * n + q, b[3][8 * q + 7 - n] = 16 * n + q + 8;
  for (int o = 0; o < 16; o++)
    for (int k = 0; k < 4; k++) b[1][16 * k + o] = 4 * o + k;
  V in = VL(b[0]), out = VL(b[1]), lo = VL(b[2]), hi = VL(b[3]);
  V id = _mm512_set1_epi64(0x8040201008040201ULL), rev = _mm512_set1_epi64(0x0102040810204080ULL);
  memset(s, 0, 16 * 2048);
  _Pragma("omp parallel") {
    static __thread V a[32][16];
    static __thread u64 M[64][16];
    memset(a, 0, sizeof a);
    _Pragma("omp for schedule(dynamic)")
    for (long B = 0; B < (long)GnU << Gg; B++) {
      F c = fm(w->top[B >> Gg], low[B & (1 << Gg) - 1]);
      if (fz(c)) continue;
      for (int h = 0; h < 64; h++) {
        V x = vm(VL(w->in + 8 * h), _mm512_broadcast_i32x4(c)), y = vm(VL(w->in + 8 * h + 4), _mm512_broadcast_i32x4(c));
        VS(M[h], AFFINE(rev, _mm512_permutex2var_epi8(x, lo, y), 0));
        VS(M[h] + 8, AFFINE(rev, _mm512_permutex2var_epi8(x, hi, y), 0));
      }
      const V *p = BLK(IN, B >> Gg, B & (1 << Gg) - 1);
      for (int h0 = 0; h0 < 64; h0 += 8)
        for (int L = 0; L < 32; L++) {
          V r[16];
          _Pragma("GCC unroll 16") for (int i = 0; i < 16; i++) r[i] = a[L][i];
          for (int h = h0; h < h0 + 8; h++) {
            V x = AFFINE(id, _mm512_permutexvar_epi8(in, p[32 * h + L]), 0);
            _Pragma("GCC unroll 16") for (int i = 0; i < 16; i++) r[i] = vx(r[i], gab(x, M[h] + i));
          }
          _Pragma("GCC unroll 16") for (int i = 0; i < 16; i++) a[L][i] = r[i];
        }
    }
    _Pragma("omp critical")
    for (int L = 0; L < 32; L++) {
      V t[16];
      b3t16((u8 *)a[L], 64, t);
      for (int j = 0; j < 16; j++) VS(s + 64 * L + 4 * j, vx(VL(s + 64 * L + 4 * j), _mm512_permutexvar_epi8(out, t[j])));
    }
  }
}
