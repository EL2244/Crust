/* Compares the ML-DSA routines of each target with the portable ones, on random and extreme inputs. Byte strings end at a
 * guard page, or as far before it as machine_dsa.h allows, or lie across a multiple of 4 GiB. Target-specific representations
 * are compared through the routines that read them. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "across.h"
#include "edge.h"
#include "fastpq.h"
#include "kept.h"
#include "machine.h"
#include "machine_dsa.h"

typedef struct {
  dsa_key_row_f *key_row;
  dsa_commit_row_f *commit_row;
  dsa_aim_f *aim;
  dsa_r0_f *r0;
  dsa_z_f *z;
  dsa_ready_c_f *hint_c;
  dsa_verify_c_f *verify_c;
  dsa_hint_f *hint;
  dsa_z_ntt_f *z_ntt;
  dsa_verify_row_f *verify_row;
} per_set;
typedef struct {
  const char *name;
  unsigned cpu;
  int32_t hat; /* the bound on the words of an NTT (lean/Proof/Dsa/Forms.lean, lean/Proof/Port/DsaJobs.lean) */
  dsa_sample_f *sample;
  dsa_eta_f *eta[2];
  dsa_challenge_f *challenge;
  dsa_pack_eta_f *pack_eta[2];
  dsa_ntt_small_f *ntt_small;
  dsa_windows_f *windows[2];
  dsa_mask_ntt_f *mask_ntt[2];
  dsa_prepare_f *prepare_t0, *prepare_t1;
  per_set set[3];
} target;

/* The symbols are weak: a routine that a target lacks is null and is not tested. */
#define R(name, T) fastpq_dsa_##name##_##T
#define SET(N, T) {R(key_row##N, T), R(commit_row##N, T), R(aim##N, T), R(r0_##N, T), R(z_##N, T), R(hint_c##N, T), \
                   R(verify_c##N, T), R(hint##N, T), R(z_ntt##N, T), R(verify_row##N, T)}
#define TARGET_OF(T, cpu, fifths) {#T, cpu, fifths * DSA_Q / 5, R(sample, T), {R(eta2, T), R(eta4, T)}, R(challenge, T), {R(pack_eta2, T), R(pack_eta4, T)}, \
                           R(ntt_small, T), {R(windows2, T), R(windows4, T)}, {R(mask_ntt17, T), R(mask_ntt19, T)},             \
                           R(prepare_t0, T), R(prepare_t1, T), {SET(44, T), SET(65, T), SET(87, T)}}
#define WEAK_(name) _Pragma(#name)
#define WEAK(name, T) WEAK_(weak fastpq_dsa_##name##_##T)
#define WEAK_SET(N, T) WEAK(key_row##N, T) WEAK(commit_row##N, T) WEAK(aim##N, T) WEAK(r0_##N, T) WEAK(z_##N, T) WEAK(hint_c##N, T) \
  WEAK(verify_c##N, T) WEAK(hint##N, T) WEAK(z_ntt##N, T) WEAK(verify_row##N, T)
#define DECLARE_WEAK(T) DSA_DECLARE(T) WEAK(sample, T) WEAK(eta2, T) WEAK(eta4, T) WEAK(challenge, T) WEAK(pack_eta2, T) WEAK(pack_eta4, T) \
  WEAK(ntt_small, T) WEAK(windows2, T) WEAK(windows4, T) WEAK(mask_ntt17, T) WEAK(mask_ntt19, T) WEAK(prepare_t0, T) WEAK(prepare_t1, T)   \
  WEAK_SET(44, T) WEAK_SET(65, T) WEAK_SET(87, T)
#if defined(FASTPQ_X86)
DECLARE_WEAK(avx2) DECLARE_WEAK(avx512y) DECLARE_WEAK(avx512)
#define MACHINES TARGET_OF(avx2, FASTPQ_AVX2, 41), TARGET_OF(avx512y, FASTPQ_AVX512Y, 41), TARGET_OF(avx512, FASTPQ_AVX512, 41),
#elif defined(FASTPQ_ARM)
#include "dsa_wide.h"
DECLARE_WEAK(neon) DECLARE_WEAK(wide)
#define MACHINES TARGET_OF(neon, FASTPQ_NEON, 28), TARGET_OF(wide, FASTPQ_NEON, 28),
#else
#define MACHINES
#endif
static const target targets[] = {TARGET_OF(portable, 0, 35), MACHINES};
static const struct { int l, eta, tau, beta, log_gamma1, gamma2, w1; } sets[] = {
    {4, 2, 39, 78, 17, 95232, 192}, {5, 4, 49, 196, 19, 261888, 128}, {7, 2, 60, 120, 19, 261888, 128}};

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t random_word(void) { return state ^= state << 13, state ^= state >> 7, state ^= state << 17; } /* Marsaglia's xorshift */

/* n random bytes in buffer i, followed by spare random bytes and a guard page. While across is set, a multiple of 4 GiB lies
 * at a random place in the buffer. */
static int across;
static uint8_t *at_edge(int i, size_t n, size_t spare) {
  static uint8_t *end[18], *multiple[18];
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  if (!end[i]) {
    end[i] = (uint8_t *)mmap(0, 5 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) + 4 * page;
    mprotect(end[i], page, PROT_NONE);
  }
  uint8_t *top = end[i];
  if (across && (multiple[i] || (multiple[i] = multiple_of_4_gib(4 * page))))
    top = multiple[i] + 64 * (random_word() % ((n + spare) / 64 + 1));
  for (size_t j = 1; j <= n + spare + 64; j++)
    top[-(long)j] = (uint8_t)random_word();
  return top - n - spare;
}

static void pack(uint8_t *out, const int32_t *x, int bits) {
  memset(out, 0, 32 * (size_t)bits);
  for (int j = 0; j < 256 * bits; j++)
    out[j / 8] |= (uint8_t)((x[j / bits] >> j % bits & 1) << j % 8);
}

/* 256 numbers in [low, high]: random, all low, all high, or each low or high. */
static void fill(int32_t *x, int32_t low, int32_t high, int kind) {
  for (int j = 0; j < 256; j++)
    x[j] = kind == 1 ? low : kind == 2 ? high : kind == 3 ? (random_word() & 1 ? low : high) : low + (int32_t)(random_word() % (uint64_t)(high - low + 1));
}

static long bad;
static void expect(int ok, const target *t, const char *what, int set) {
  if (!ok && bad++ < 20)
    printf("FAIL %s %s, set %d\n", t->name, what, set);
}
static uint8_t *scratch;
#define AT_EDGE(i, name, count) *name = (void *)at_edge(i, (count) * sizeof *name, 0)

static void samplers(const target *t, int turn) {
  const target *p = targets;
  int32_t(*a)[272] = (void *)at_edge(8, 2 * sizeof *a, 0);
  int8_t(*s)[320] = (void *)at_edge(9, 2 * sizeof *s, 0);
  uint16_t(*offsets)[64] = (void *)at_edge(10, 2 * sizeof *offsets, 0);
  size_t blocks = 1 + random_word() % 5, count = turn & 1 ? random_word() % 256 : 0;
  uint8_t *in = at_edge(0, 168 * blocks, 64);
  for (size_t i = 0; turn % 4 > 1 && i < 56 * blocks; i++) /* many candidates near q */
    if (random_word() % 4 == 0) {
      uint32_t v = DSA_Q - 2 + random_word() % 4 + (random_word() & 1) * (1u << 23);
      in[3 * i] = (uint8_t)v, in[3 * i + 1] = (uint8_t)(v >> 8), in[3 * i + 2] = (uint8_t)(v >> 16);
    }
  for (size_t i = 0, at = (size_t)turn / 4 % (56 * blocks); turn % 4 == 0 && i < 56 * blocks; i++) /* exactly one rejected candidate */
    i == at ? (void)memcpy(in + 3 * i, "\x01\xe0\x7f", 3) : (void)(in[3 * i + 2] &= 0xbf);
  if (turn % 64 == 63)
    memset(in, 0xff, 168 * blocks);
  fill(a[0], 0, DSA_Q - 1, 0), memcpy(a[1], a[0], sizeof a[0]);
  if (t->sample) {
    size_t n = p->sample(a[0], in, blocks, count);
    expect(n == CALL(t->sample)(a[1], in, blocks, count) && !memcmp(a[0], a[1], 4 * n), t, "sample", 0);
    for (size_t i = 0, at = (size_t)turn / 4 % (56 * blocks); turn % 4 == 0 && i < 168 * blocks; i++) /* the same among zeros */
      in[i] = i / 3 == at ? 0xff : 0;
    n = p->sample(a[0], in, blocks, count);
    expect(n == CALL(t->sample)(a[1], in, blocks, count) && !memcmp(a[0], a[1], 4 * n), t, "sample", 1);
  }
  for (int e = 0; e < 2; e++) {
    in = at_edge(0, 136, 64);
    if (turn % 64 == 63)
      memset(in, turn & 64 ? 0xff : 0, 136);
    memset(s, 1, 2 * sizeof *s);
    if (t->eta[e]) {
      size_t n = p->eta[e](s[0], in, count);
      expect(n == CALL(t->eta[e])(s[1], in, count) && !memcmp(s[0], s[1], n), t, "eta", e);
    }
    fill(a[0], -2 - 2 * e, 2 + 2 * e, turn % 8);
    for (int j = 0; j < 256; j++)
      s[0][j] = (int8_t)a[0][j];
    uint8_t *x = at_edge(1, 96 + 32 * (size_t)e, 0), *y = at_edge(2, 96 + 32 * (size_t)e, 0);
    if (t->pack_eta[e])
      p->pack_eta[e](x, s[0]), CALL(t->pack_eta[e])(y, s[0]), expect(!memcmp(x, y, 96 + 32 * (size_t)e), t, "pack_eta", e);
  }
  for (int n = 0; t->challenge && n < 3; n++) {
    size_t len = turn & 1 ? 136 : 272, tau = (size_t)sets[n].tau;
    in = at_edge(0, len, 64);
    for (size_t i = 8; turn % 8 > 5 && i < len; i++)
      in[i] |= random_word() % 3 ? 0xf0 : 0;
    size_t ok = p->challenge(offsets[0], in, len, tau);
    int c[2][513] = {{0}};
    expect(!ok == !CALL(t->challenge)(offsets[1], in, len, tau), t, "challenge", n);
    for (size_t i = 0; ok && i < tau; i++)
      c[0][offsets[0][i]]++, c[1][offsets[1][i] % 513]++;
    expect(!memcmp(c[0], c[1], sizeof c[0]), t, "challenge", n);
  }
}

/* The outputs of one target. Targets are compared on inputs generated from the same random state. */
typedef struct {
  uint8_t t1[320], t0[416], w1[192], z[640], hints[32], used[192];
  size_t range, r0, large, ones, norm;
} results;

static void ring(results *r, const target *t, int n, int turn) {
  dsa_poly AT_EDGE(8, a, sets[n].l);
  dsa_hat AT_EDGE(9, hat, sets[n].l);
  dsa_low AT_EDGE(10, low, 1);
  dsa_window AT_EDGE(11, window, 3);
  dsa_tail AT_EDGE(12, tail, 3), AT_EDGE(13, c, 1);
  dsa_aimed AT_EDGE(14, aimed, 1);
  const per_set *f = &t->set[n];
  int l = sets[n].l, eta = sets[n].eta, bits = sets[n].log_gamma1 + 1, gamma1 = 1 << (bits - 1), kind = turn % 16, beta = sets[n].beta;
  size_t which = random_word() % 3, zb = 32 * (size_t)bits, sb = eta == 2 ? 96 : 128, w1b = (size_t)sets[n].w1;
  int32_t x[256];
  uint16_t AT_EDGE(16, offsets, 64);
  memset(r, 0, sizeof *r);
  for (int i = 0; i < l; i++)
    fill(a[i].c, 0, DSA_Q - 1, kind % 4 ? 0 : kind / 4);
  /* In some cases w is a multiple of a single mask, so that its coefficients can be placed at the boundaries of Decompose and of the checks. */
  int plain = kind >= 12 && kind % 4;
  for (int i = 0; plain && i < l; i++)
    fill(a[i].c, !i * (kind == 13 ? 1 : 16), !i * (kind == 13 ? 1 : 16), 1);
  uint8_t chosen[256] = {0};
  for (int i = 0; i < sets[n].tau; i++) {
    int p = kind == 1 ? i : kind == 2 ? 255 - i : (int)(random_word() % 256);
    for (; chosen[p]; p = (p + 1) % 256) {}
    chosen[p] = 1;
    offsets[i] = (uint16_t)((kind == 1 || (kind != 2 && random_word() & 1) ? 256 : 512) - p);
  }

  int8_t *s = (int8_t *)at_edge(0, 256, 64);
  for (int i = 0; i <= l; i++) {
    fill(x, -eta, eta, kind < 4 ? kind : 0);
    for (int j = 0; j < 256; j++)
      s[j] = (int8_t)x[j];
    if (i < l)
      CALL(t->ntt_small)(&hat[i], s, scratch);
  }
  uint8_t *t1 = at_edge(1, 320, 0), *t0 = at_edge(2, 416, 0);
  CALL(f->key_row)(t1, t0, a, hat, s, scratch);
  memcpy(r->t1, t1, 320), memcpy(r->t0, t0, 416);

  uint8_t *mask = 0, *packed = at_edge(3, sb, 0);
  for (int i = l - 1; i >= 0; i--) {
    mask = at_edge(4, zb, 64);
    if (kind < 4 || plain) {
      fill(x, 0, 2 * gamma1 - 1, kind);
      for (int j = 0; plain && j < 256; j++) {
        int32_t g = sets[n].gamma2, edge = (int32_t[]){0, g, g - beta, -g, beta - g, gamma1 - beta, beta - gamma1, gamma1}[random_word() % 8];
        edge += (int32_t)(random_word() % 5) - 2;
        x[j] = random_word() % 16 || edge > gamma1 || edge <= -gamma1 ? gamma1 - (x[j] % 4096) : gamma1 - edge;
      }
      pack(mask, x, bits);
    }
    CALL(t->mask_ntt[bits == 20])(&hat[i], mask, scratch);
  }
  uint8_t *w1 = at_edge(5, w1b, 64);
  CALL(f->commit_row)(w1, low, a, hat, scratch);
  memcpy(r->w1, w1, w1b);
#ifdef FASTPQ_ARM /* the variants with an interleaved permutation replace the plain ones */
  if (t->sample == fastpq_dsa_sample_neon) {
    static _Alignas(64) uint64_t lone[32], want[32];
    static uint8_t block[136], bytes[168];
    lone[turn % 25] += state, block[turn % 136]++, memcpy(want, lone, 200), memset(hat, 0, sizeof *hat), memset(low, 0, sizeof *low);
    CALL(bits == 20 ? fastpq_dsa_mask_ntt19_with_neon : fastpq_dsa_mask_ntt17_with_neon)(hat, mask, scratch, lone, block, bytes);
    fastpq_keccak_one136_portable(want, block, 1), expect(!memcmp(want, lone, 200) && !memcmp(want, bytes, 168), t, "mask_ntt_with", n);
    CALL(n == 0 ? fastpq_dsa_commit_row44_with_neon : n == 1 ? fastpq_dsa_commit_row65_with_neon : fastpq_dsa_commit_row87_with_neon)(w1, low, a, hat, scratch, lone, block, bytes);
    fastpq_keccak_one136_portable(want, block, 1), expect(!memcmp(want, lone, 200) && !memcmp(want, bytes, 168) && !memcmp(r->w1, w1, w1b), t, "commit_row_with", n);
  }
#endif
  fill(x, 0, 2 * eta, kind < 4 ? kind : 0);
  if (turn % 64 == 17 || turn % 64 == 18) /* s = 0: z is packed to zeros or to ones, and is refused */
    fill(x, eta, eta, 1);
  if (turn % 32 == 31)
    x[random_word() % 256] = 2 * eta + 1 + (int32_t)(random_word() % (eta == 2 ? 3 : 7));
  pack(packed, x, eta == 2 ? 3 : 4);
  r->range = !!CALL(t->windows[eta == 4])(&window[which], packed, scratch);
  if (!r->range) {
    CALL(f->aim)(aimed, offsets, window);
    r->r0 = !!CALL(f->r0)(low, aimed, which * sizeof *window, scratch);
    uint8_t *z = at_edge(6, zb, 64);
    r->large = !!CALL(f->z)(z, mask, aimed, which * sizeof *window, scratch);
    if (!r->large)
      memcpy(r->z, z, zb);
    if (!r->r0) {
      fill(x, 0, 8191, kind % 2 ? 0 : turn / 16 % 4), pack(t0, x, 13);
      CALL(f->hint_c)(c, offsets, tail, scratch);
      CALL(t->prepare_t0)(&tail[which], t0, scratch);
      uint8_t *hints = at_edge(7, 32, 0);
      r->ones = CALL(f->hint)(hints, low, w1, which * sizeof *tail, c, scratch);
      if (r->ones < 1024)
        memcpy(r->hints, hints, 32);
      else
        r->ones = 1024;
    }
  }

  for (int i = 0; i < l; i++) {
    uint8_t *z = at_edge(6, zb, 0);
    fill(x, beta + 1, 2 * gamma1 - beta - 1, kind < 4 ? kind : 0);
    if (turn % 8 == 7)
      x[random_word() % 256] = random_word() & 1 ? (int32_t)(random_word() % (uint64_t)(beta + 1)) : 2 * gamma1 - 1 - (int32_t)(random_word() % (uint64_t)beta);
    pack(z, x, bits);
    r->norm |= !!CALL(f->z_ntt)(&hat[i], z, scratch);
  }
  fill(x, 0, 1023, turn / 16 % 8), pack(t1, x, 10);
  int8_t *terms = memset(at_edge(17, 256, 0), 0, 256);
  for (int i = 0; i < sets[n].tau; i++)
    terms[-offsets[i] & 255] = offsets[i] > 256 ? -1 : 1;
  CALL(f->verify_c)(c, offsets, tail, scratch, terms);
  CALL(t->prepare_t1)(&tail[which], t1, scratch);
  w1 = at_edge(5, w1b, 64);
  if (!r->norm)
    CALL(f->verify_row)(w1, a, hat, which * sizeof *tail, c, scratch), memcpy(r->used, w1, w1b);
}

/* The NTT of FIPS 204. With the vector (1, 0, ..., 0) on the right, it gives a matrix row whose product is a chosen w. */
static void transform(dsa_poly *a, const int32_t *w) {
  int64_t x[256];
  for (int j = 0; j < 256; j++)
    x[j] = (w[j] % DSA_Q + DSA_Q) % DSA_Q;
  for (int len = 128, m = 1; len; len /= 2)
    for (int start = 0; start < 256; start += 2 * len, m++) {
      int64_t z = 1, b = 1753;
      for (int bit = 7; bit >= 0; bit--, b = b * b % DSA_Q)
        z = m >> bit & 1 ? z * b % DSA_Q : z;
      for (int j = start; j < start + len; j++) {
        int64_t u = z * x[j + len] % DSA_Q;
        x[j + len] = (x[j] - u + DSA_Q) % DSA_Q, x[j] = (x[j] + u) % DSA_Q;
      }
    }
  for (int j = 0; j < 256; j++)
    a->c[j] = (int32_t)x[j];
}

static void times_c(int32_t *out, const int32_t *x, const uint16_t *offsets, int tau) {
  for (int j = 0; j < 256; j++) {
    out[j] = 0;
    for (int i = 0; i < tau; i++)
      out[j] += (offsets[i] + j) / 256 == 1 ? x[(offsets[i] + j) % 256] : -x[(offsets[i] + j) % 256];
  }
}

/* Tests every comparison at its boundary. A check on a whole polynomial gets coefficient at on either side of the bound,
 * chosen by turn; routines with a result per coefficient get all coefficients at boundaries. */
static void edges(results *r, const target *t, int n, int turn) {
  dsa_poly AT_EDGE(8, a, sets[n].l);
  dsa_hat AT_EDGE(9, hat, sets[n].l);
  dsa_low AT_EDGE(10, low, 1);
  dsa_window AT_EDGE(11, window, 1);
  dsa_tail AT_EDGE(12, tail, 1), AT_EDGE(13, c, 1);
  dsa_aimed AT_EDGE(14, aimed, 1);
  const per_set *f = &t->set[n];
  int l = sets[n].l, eta = sets[n].eta, tau = sets[n].tau, bits = sets[n].log_gamma1 + 1, gamma1 = 1 << (bits - 1), beta = sets[n].beta;
  int g = sets[n].gamma2, top = (DSA_Q - 1) / (2 * g), at = turn % 256, sign = turn & 256 ? -1 : 1, beyond = turn >> 9 & 1;
  int too = turn >> 11 & 1 ? (at + (4 << random_word() % 6)) % 256 : at; /* a second coefficient: two failures must not cancel */
  size_t zb = 32 * (size_t)bits, w1b = (size_t)sets[n].w1;
  int32_t x[256], w[256], cs[256], ct[256];
  uint16_t AT_EDGE(16, offsets, 64);
  int8_t *terms = memset(at_edge(17, 256, 0), 0, 256);
  memset(r, 0, sizeof *r);
  for (int i = 0; i < tau; i++) {
    int p = (int)(random_word() % 256);
    for (; terms[p]; p = (p + 1) % 256) {}
    terms[p] = random_word() & 1 ? 1 : -1;
    offsets[i] = (uint16_t)((terms[p] > 0 ? 256 : 512) - p);
  }
#define NEAR (int32_t)(random_word() % 4) - 1
#define ONE(i) (fill(x, gamma1, gamma1, 1), x[0] -= !(i), pack(z, x, bits))
  for (int i = 1; i < l; i++)
    fill(a[i].c, 0, DSA_Q - 1, 0);

  int8_t *s = (int8_t *)at_edge(0, 256, 64);
  for (int i = l - 1; i >= 0; i--)
    memset(s, 0, 256), s[0] = !i, CALL(t->ntt_small)(&hat[i], s, scratch);
  for (int j = 0; j < 256; j++) {
    s[j] = (int8_t)((int)(random_word() % (uint64_t)(2 * eta + 1)) - eta);
    w[j] = (random_word() % 4 ? (int32_t)(random_word() % 2046) * 4096 : 0) + NEAR - s[j];
  }
  uint8_t *t1 = at_edge(1, 320, 0), *t0 = at_edge(2, 416, 0), *z = at_edge(4, zb, 64), *packed = at_edge(3, eta == 2 ? 96 : 128, 0);
  transform(a, w), CALL(f->key_row)(t1, t0, a, hat, s, scratch);
  memcpy(r->t1, t1, 320), memcpy(r->t0, t0, 416);

  for (int i = 0; i < l; i++)
    ONE(i), CALL(t->mask_ntt[bits == 20])(&hat[i], z, scratch);
  uint8_t *w1 = at_edge(5, w1b, 64);
  for (int j = 0; j < 256; j++)
    w[j] = (int32_t)(random_word() % (uint64_t)(2 * top + 1)) * g + NEAR;
  transform(a, w), CALL(f->commit_row)(w1, low, a, hat, scratch);
  memcpy(r->w1, w1, w1b);

  fill(x, 0, 2 * eta, 0), x[too] = x[at] = 2 * eta + 1 + turn / 256 % (eta == 2 ? 3 : 7), pack(packed, x, eta == 2 ? 3 : 4);
  r->range = !!CALL(t->windows[eta == 4])(window, packed, scratch);
  fill(x, 0, 2 * eta, 0), pack(packed, x, eta == 2 ? 3 : 4), CALL(t->windows[eta == 4])(window, packed, scratch);
  for (int j = 0; j < 256; j++)
    x[j] = eta - x[j];
  times_c(cs, x, offsets, tau);
  CALL(f->aim)(aimed, offsets, window);

  /* t0: random, or such that coefficient at of c t0 is next to gamma2 */
  fill(x, -4095, 4096, 0);
  if (n == 0 && turn >> 10 & 1) {
    memset(x, 0, sizeof x);
    for (int i = 0, left = sign * (g - 1 + beyond); i < tau; i++) {
      int part = left / (tau - i);
      x[(offsets[i] + at) % 256] = (offsets[i] + at) / 256 == 1 ? part : -part, left -= part;
    }
    for (int i = 0; too != at && beyond && i < 2 * tau; i++) {
      int j = offsets[i / 2] + (i & 1 ? too : at);
      x[j % 256] = j / 256 == 1 ? 4000 * sign : -4000 * sign;
    }
  }
  times_c(ct, x, offsets, tau);
  for (int j = 0; j < 256; j++)
    x[j] = 4096 - x[j];
  pack(t0, x, 13);
  for (int j = 0; j < 256; j++) { /* low - c s2 + c t0 next to gamma2 or -gamma2, where the bound on low - c s2 allows */
    int32_t v = (ct[j] > 0 ? g : -g) + NEAR - ct[j];
    w[j] = (int32_t)(random_word() % 2 * (random_word() % (uint64_t)top)) * 2 * g + (abs(v) < g - beta ? v : 0) + cs[j];
  }
  if (!(turn >> 10 & 1))
    w[at] = (int32_t)(random_word() % (uint64_t)top) * 2 * g + sign * (g - beta - 1 + beyond) + cs[at], w[too] = w[at] - cs[at] + cs[too];
  else if (turn >> 8 == 13)
    w[at] = DSA_Q - g; /* the end case of Decompose, alone */
  transform(a, w), CALL(f->commit_row)(w1, low, a, hat, scratch);
  r->r0 = !!CALL(f->r0)(low, aimed, 0, scratch);
  if (!r->r0) {
    uint8_t *hints = at_edge(7, 32, 0);
    CALL(f->hint_c)(c, offsets, tail, scratch), CALL(t->prepare_t0)(tail, t0, scratch);
    r->ones = CALL(f->hint)(hints, low, w1, 0, c, scratch);
    r->ones < 1024 ? (void)memcpy(r->hints, hints, 32) : (void)(r->ones = 1024);
  }

  fill(x, 2 * beta + 1, 2 * gamma1 - 2 * beta - 1, 0), x[at ^ 1] = gamma1; /* y = 0, so that z and y differ in sign */
  x[at] = gamma1 - sign * (gamma1 - beta - 1 + beyond) + cs[at];
  x[too] = (x[at] - cs[at] + cs[too]) & (2 * gamma1 - 1), x[at] &= 2 * gamma1 - 1, pack(z, x, bits);
  uint8_t *out = at_edge(6, zb, 64);
  r->large = !!CALL(f->z)(out, z, aimed, 0, scratch);
  if (!r->large)
    memcpy(r->z, out, zb);

  z = at_edge(6, zb, 0);
  fill(x, beta + 1, 2 * gamma1 - beta - 1, 0), x[too] = x[at] = gamma1 - sign * (gamma1 - beta - 1 + beyond), pack(z, x, bits);
  r->norm = !!CALL(f->z_ntt)(hat, z, scratch);
  for (int i = 0; i < l; i++)
    ONE(i), CALL(f->z_ntt)(&hat[i], z, scratch);
  fill(x, 0, 1023, 0), pack(t1, x, 10), times_c(ct, x, offsets, tau);
  for (int j = 0; j < 256; j++)
    w[j] = (int32_t)(random_word() % (uint64_t)(2 * top + 1)) * g + NEAR + ct[j] * 8192;
  CALL(f->verify_c)(c, offsets, tail, scratch, terms), CALL(t->prepare_t1)(tail, t1, scratch);
  w1 = at_edge(5, w1b, 64);
  transform(a, w), CALL(f->verify_row)(w1, a, hat, 0, c, scratch), memcpy(r->used, w1, w1b);
}

/* Moves the words of an NTT by multiples of q to the ends of their range. One bit of the index, or none, chooses the end. */
static void stretch(void *hat, const target *t, int pattern) {
  int32_t *x = hat;
  for (int j = 0; j < 256; j++) {
    expect(abs(x[j]) <= t->hat, t, "the bound on an NTT", 0);
    x[j] = (pattern ^ j >> pattern / 2 % 9) & 1 ? t->hat - (t->hat - x[j]) % DSA_Q : (t->hat + x[j]) % DSA_Q - t->hat;
  }
}

/* The rows on NTTs at their bound, with a matrix near q in one pair of entries and zero elsewhere, or near q throughout. */
static void bounds(const target *t, int n, int turn) {
  static dsa_poly a[7];
  static dsa_hat hat[2][7];
  static dsa_tail tail[2], c[2];
  static dsa_low low;
  static _Alignas(64) int8_t s[320], terms[256];
  static uint8_t mask[704], t1[320], out[2][800];
  const target *both[] = {targets, t};
  int l = sets[n].l, bits = sets[n].log_gamma1 + 1;
  int32_t x[256];
  uint16_t offsets[64] = {0};
  for (int i = 0; i < l; i++) {
    fill(x, 0, (1 << bits) - 1, 0), pack(mask, x, bits);
    for (int k = 0; k < 2; k++)
      both[k]->mask_ntt[bits == 20](&hat[k][i], mask, scratch), stretch(&hat[k][i], both[k], turn);
  }
  memset(terms, 0, 256), fill(x, 0, turn / 18 % 2 * 1023, 0), pack(t1, x, 10);
  for (int i = 0; i < sets[n].tau; i++)
    terms[4 * i + turn % 4] = 1, offsets[i] = (uint16_t)(256 - 4 * i - turn % 4);
  for (int k = 0; k < 2; k++) {
    both[k]->set[n].verify_c(&c[k], offsets, &tail[k], scratch, terms), both[k]->prepare_t1(&tail[k], t1, scratch);
    stretch(&c[k], both[k], turn / 36), stretch(&tail[k], both[k], turn);
  }
  for (int pair = 0; pair <= 128; pair++) {
    memset(a, 0, sizeof a);
    for (int j = pair % 128 * 2; j < (pair < 128 ? 2 * pair + 2 : 256); j++)
      for (int i = 0; i < l; i++)
        a[i].c[j] = DSA_Q - 1 - (int32_t)(random_word() % 4096);
    for (int k = 0; k < 2; k++) {
      memset(out[k], 0, sizeof out[k]);
      if ((turn + pair) % 8 == 0)
        both[k]->set[n].key_row(out[k], out[k] + 320, a, hat[k], s, scratch);
      else if ((turn + pair) % 8 == 1)
        both[k]->set[n].verify_row(out[k], a, hat[k], 0, &c[k], scratch);
#ifdef FASTPQ_ARM
      else if ((turn + pair) % 2 && both[k]->sample == fastpq_dsa_sample_neon) {
        static _Alignas(64) uint64_t lone[32];
        static uint8_t bytes[168];
        (n == 0 ? fastpq_dsa_commit_row44_with_neon : n == 1 ? fastpq_dsa_commit_row65_with_neon : fastpq_dsa_commit_row87_with_neon)(out[k], &low, a, hat[k], scratch, lone, mask, bytes);
      }
#endif
      else
        both[k]->set[n].commit_row(out[k], &low, a, hat[k], scratch);
    }
    expect(!memcmp(out[0], out[1], (turn + pair) % 8 ? (size_t)sets[n].w1 : 736), t, "a row at the bound", n);
  }
}

static int64_t power(int64_t b, int e) {
  int64_t z = 1;
  for (; e; e /= 2, b = b * b % DSA_Q)
    z = e & 1 ? z * b % DSA_Q : z;
  return z;
}

/* The twiddle factor for entry j in the layer whose butterflies join entries 2^layer apart. */
static int64_t twiddle(int j, int layer) {
  int m = (128 >> layer) + (j >> (layer + 1)), reversed = 0;
  for (int bit = 0; bit < 8; bit++)
    reversed |= (m >> bit & 1) << (7 - bit);
  return power(1753, reversed);
}

/* The inverse NTT of x86-64 at the ends of its ranges, where an inexact quotient w' in a table shows. A product by a twiddle
 * factor lies in [0, q] and is added to others until the next product. Here the products of layer from are close to 0 or q,
 * which makes the differences in layer to extreme. With from = -1 the same holds for the reduced sums of the row, which NTTs
 * at their bound move away from 0. The products of layer to are small in one half of the polynomial and large in the other,
 * which pushes the last layer to the end of its range. */
static void layers(const target *t, int n, int from, int to, int turn) {
  static dsa_poly a[7];
  static dsa_hat hat[2][7];
  static dsa_tail tail[2], c[2];
  static _Alignas(64) int8_t s[320], terms[256];
  static uint8_t t1[320], out[2][800];
  const target *both[] = {targets, t};
  const int64_t q = DSA_Q, margin = q / 256, half = (q + 1) / 2;
  int l = sets[n].l, level = from < 0 ? 0 : from, sign = turn & 1, flip = turn >> 1 & 1;
  int64_t x[256], high = q - margin, low = margin, scale = 256;
  if (from < 0) { /* a sum is reduced to within q / 2 of its quotient by 2^32 */
    high = (2 * (t->hat / q * q) * ((l - 1) * (q - 4096) + t->hat - q) >> 32) + q / 2 - margin;
    low = -high, scale = power(2, 32);
  }
  for (int j = 0; j < 256; j++)
    x[j] = (from < 0 ? ~j : j >> from) & 1 ? ((j >> to ^ sign) & 1 ? low : high) : (int64_t)(random_word() % DSA_Q);
  int64_t most = to ? (high - low) * (1 << (to - level - 1)) % q : high, ratio = 256 * power(scale, DSA_Q - 2) % q;
  int64_t last = power(twiddle(0, 7), DSA_Q - 2), g = sets[n].gamma2, difference[256] = {0};
  for (int j = 0, mask = (2 << to) - 1; j < 256; j++) {
    if ((j & mask) >> (from + 1) != 1 << (to - from - 1) || (from >= 0 && !(j >> from & 1)))
      continue;
    int64_t factor = twiddle(j, to) * ratio % q, product, less, w;
    do { /* a product in its range, of a difference less than q / 64 from the extreme */
      product = margin + (int64_t)(random_word() % (DSA_Q / 64));
      product = (j >> 7 ^ flip) & 1 ? q - product : product;
      less = (most + (sign ? 1 : q - 1) * (product * factor % q)) % q;
      /* Because verify_row shows only high bits, the result of the last layer is placed just above a step of Decompose */
      w = (difference[j & mask] + q - product) * last % q;
    } while (less >= q / 64 || (from < 0 && to < 7 && (j | mask) == 255 && (w + g - 1) % (2 * g) > q / 512));
    difference[j & mask] = (difference[j & mask] + (j < 128 ? product : q - product)) % q;
    if (to)
      x[j - (1 << to)] += sign ? less : -less;
    else
      x[j] = product * ratio % q;
  }
  for (int j = 0; j < 256; j++)
    x[j] = (x[j] + 2 * q) % q * scale % q;
  for (int k = level; k >= 0; k--) /* back through the layers, to the row in the NTT domain */
    for (int j = 0; j < 256; j++)
      if (!(j >> k & 1)) {
        int64_t u = x[j], v = x[j + (1 << k)] * twiddle(j, k) % q;
        x[j] = (u + v) * half % q, x[j + (1 << k)] = (u - v + q) * half % q;
      }
  for (int j = 0; j < 256; j++) {
    for (int i = 1; i < l; i++)
      a[i].c[j] = DSA_Q - 1 - (int32_t)(random_word() % 4096), x[j] += q - a[i].c[j];
    a[0].c[j] = (int32_t)(x[j] % q);
  }
  uint16_t offsets[64] = {0};
  memset(terms, 0, 256);
  for (int i = 0; i < sets[n].tau; i++)
    terms[4 * i] = 1, offsets[i] = (uint16_t)(256 - 4 * i);
  for (int k = 0; k < 2; k++) {
    const per_set *f = &both[k]->set[n];
    s[0] = 1;
    for (int i = 0; i < l; i++) /* the polynomial 1, whose NTT is 1 throughout */
      both[k]->ntt_small(&hat[k][i], s, scratch), stretch(&hat[k][i], both[k], turn / 8);
    s[0] = 0;
    memset(out[k], 0, sizeof out[k]);
    if (from < 0) { /* t1 = 0 */
      f->verify_c(&c[k], offsets, &tail[k], scratch, terms), both[k]->prepare_t1(&tail[k], t1, scratch);
      stretch(&c[k], both[k], 16 + (turn >> 2 & 1)), stretch(&tail[k], both[k], turn / 8);
      f->verify_row(out[k], a, hat[k], 0, &c[k], scratch);
    } else
      f->key_row(out[k], out[k] + 320, a, hat[k], s, scratch);
  }
  expect(!memcmp(out[0], out[1], from < 0 ? (size_t)sets[n].w1 : 736), t, "the layers of a row at their bounds", n);
}

#ifdef FASTPQ_ARM
/* The inverse NTT of AArch64 at the ends of its ranges. Its layers add to an entry the product of another by a root of unity,
 * within q / 2, or in the first four layers the entry itself if the root is 1. Here, in each block of size entries, all terms
 * of entry at have the same sign, and remainders of the sums of the row that are added directly are the largest found. */
static void blocks(const target *t, int n, int size, int at, int turn) {
  static dsa_poly a[7];
  static dsa_hat hat[2][7];
  static _Alignas(64) int8_t s[320];
  static uint8_t out[2][736];
  const target *both[] = {targets, t};
  const int64_t q = DSA_Q;
  int l = sets[n].l;
  for (int k = 0; k < 2; k++)
    for (int i = 0; i < l; i++) /* the polynomial 1: all words of its NTT are equal */
      s[0] = 1, both[k]->ntt_small(&hat[k][i], s, scratch), stretch(&hat[k][i], both[k], 16 + (turn >> 1)), s[0] = 0;
  int64_t word = hat[1][0].c[0], far[2] = {0}, most[2] = {0};
  for (int i = 0; i < 2048; i++) { /* the reduction in products (gen/dsa_a64.py) */
    int64_t sum = l * (q - 1) - (int64_t)(random_word() % DSA_Q);
    int64_t rest = sum * word - ((((sum * word + (1 << 21)) >> 22) * (((1ll << 53) + q / 2) / q) + (1 << 30)) >> 31) * q;
    if (llabs(rest) > most[rest < 0])
      most[rest < 0] = llabs(rest), far[rest < 0] = sum;
  }
  int64_t product, entry, result;
  do { /* the result for the whole polynomial is next to a multiple of q, where a wrong quotient takes it out of range */
    product = q / 100 * 49 - (int64_t)(random_word() % (DSA_Q / 64)), entry = most[turn & 1];
    for (int step = 1; step < size; step *= 2)
      entry += step <= 8 && at % step == 0 ? step * most[(turn ^ !!(at & step)) & 1] : product;
    result = entry * power(1753, 512 - at) % q * (q - q / 256) % q; /* 256 (q - q / 256) = 1 modulo q */
  } while (size == 256 && (turn >> 1 ? result : q - result) > q / 64);
  for (int j = 0; j < 256; j++) {
    int step = j % size ? 1 << (31 - __builtin_clz((unsigned)(j % size))) : 0, minus = (turn ^ !!(at & step)) & 1;
    int64_t sum = 0;
    if (step <= 8 && (!step || at % step == 0))
      sum = far[minus];
    else if (j % size == step)
      sum = (minus ? q - product : product) * power(1753, at % step * 256 / step) % q * (word % q + q) % q;
    for (int i = 0; i < l; i++)
      a[i].c[j] = (int32_t)(sum / l + (i < sum % l));
  }
  for (int k = 0; k < 2; k++)
    both[k]->set[n].key_row(out[k], out[k] + 320, a, hat[k], s, scratch);
  expect(!memcmp(out[0], out[1], 736), t, "the blocks of a row at their bounds", n);
}
#endif

int main(void) {
  unsigned best = fastpq_cpu() & 255;
#ifdef __x86_64__ /* Ice Lake supports the 512-bit target, which fastpq_cpu does not select */
  if (best == FASTPQ_AVX512Y && __builtin_cpu_supports("avx512vbmi2") && __builtin_cpu_supports("avx512vnni"))
    best = FASTPQ_AVX512;
#endif
  long reached = 0;
  scratch = at_edge(15, DSA_SCRATCH, 0);
  memset(scratch - DSA_SCRATCH, 7, DSA_SCRATCH);
  for (const target *t = targets + 1; t < targets + sizeof targets / sizeof *targets; t++) {
    if (t->cpu > best || (getenv("ONLY_DSA") && strcmp(getenv("ONLY_DSA"), t->name)))
      continue;
    for (int turn = 0; turn < 8192; turn++) {
      kept.wide = t->cpu < FASTPQ_NEON ? (t->cpu > FASTPQ_AVX2) + 1 : 0;
      across = turn % 14 > 11;
      samplers(t, turn);
      expect(!kept.broken, t, "a register of the caller", 0);
      for (int n = 0; n < 3 && t->set[n].verify_row && t->set[n].hint && t->set[n].key_row; n++) {
        results a, b;
        uint64_t start = state;
        (turn & 1 ? edges : ring)(&a, targets, n, turn / 2);
        state = start;
        (turn & 1 ? edges : ring)(&b, t, n, turn / 2);
        reached += !a.range && !a.r0;
#define SAME(field) expect(!memcmp(&a.field, &b.field, sizeof a.field), t, #field, n);
        SAME(t1) SAME(t0) SAME(w1) SAME(range) SAME(r0) SAME(large) SAME(z) SAME(ones) SAME(hints) SAME(norm) SAME(used)
      }
    }
    for (int turn = 0; turn < 3 * 18 * 36; turn++)
      bounds(t, turn % 3, turn / 3);
    for (int to = 0; to < 8; to++)
      for (int from = -1; from < to; from++)
        for (int turn = 0; turn < 3 * (from < 0 ? 8 * 18 : 8); turn++)
          layers(t, turn % 3, from, to, turn / 3);
#ifdef FASTPQ_ARM
    for (int size = 2; size <= 256; size *= 2)
      for (int turn = 0; turn < 12 * size; turn++)
        blocks(t, turn % 3, size, turn / 12, turn / 3 % 4);
#endif
    for (int j = 1; j <= DSA_SCRATCH; j++)
      expect(scratch[-j] == 7, t, "the bytes before the scratch memory", 0);
    printf("%s: tested\n", t->name);
  }
  printf("%ld turns reached the hints, %ld failures\n", reached, bad);
  return bad != 0;
}
