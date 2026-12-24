/* Compares the Keccak and ML-KEM routines of each target with the portable ones, on random and extreme inputs. */
#include "edge.h"
#include "machine_dsa.h"
#include "routines.h"
#include "vectors.h"
#include "guard.h"
#include "kept.h"
#include "undo.h"
enum { Q = 3329 };
#define TABLE(t) extern const routines fastpq_routines_##t __attribute__((weak));
TABLE(portable) TABLE(avx2) TABLE(avx512y) TABLE(avx512) TABLE(neon) TABLE(sha3) TABLE(apple) TABLE(zen) TABLE(v2)
TABLE(width2) TABLE(width3) TABLE(width4) TABLE(width8)
static const routines *const R = &fastpq_routines_portable;
void (*volatile fastpq_mlkem512_keygen_linked)(unsigned, uint8_t *, uint8_t *, const uint8_t *) = fastpq_mlkem512_keygen; /* forces all targets to be linked */
static long bad;
static unsigned now;
#define CHECK(c, what) (void)((c) || (bad++ < 30 && printf("FAIL cpu %u case %d: %s\n", now, turn, what)))

static const routines *table(unsigned cpu) {
  const routines *t[] = {R, &fastpq_routines_avx2, &fastpq_routines_avx512y, &fastpq_routines_avx512, &fastpq_routines_neon,
                         &fastpq_routines_sha3, &fastpq_routines_apple, &fastpq_routines_zen, &fastpq_routines_v2};
  return cpu == 102 ? &fastpq_routines_width2 : cpu == 103 ? &fastpq_routines_width3 : cpu == 104 ? &fastpq_routines_width4
         : cpu == 108 ? &fastpq_routines_width8 : t[cpu & 255];
}

static void absorb(uint64_t s[25], bytes in, int words) {
  for (int i = 0; i < words; i++, in += 8) {
    uint64_t w;
    memcpy(&w, in, 8), s[i] ^= w;
  }
}

static void pool(const routines *t, int turn) {
  int W = t->width, end = turn & 1;
  uint64_t *s = guarded(0, 256 * W, end), *tail = guarded(1, 64, 0), want[8][25], got[25];
  for (int j = 0; j < 8; j++)
    tail[j] >>= 1;
  for (int j = 0; j < W; j++)
    t->slot(want[j], s, j);
  for (int kind = 0; kind < 6; kind++) {
    int words = kind < 3 ? 4 : 8, rate = (int[]){72, 136, 168, 72, 136, 0}[kind];
    size_t mask = random64() % ((1u << W) - 1) + 1;
    bytes seed = guarded(2, 8 * words, end);
    kind < 5 ? CALL(t->seed[kind])(s, mask, seed, tail) : CALL(t->clear)(s, mask);
    for (int j = 0; j < W; j++) {
      if (mask >> j & 1) {
        memset(want[j], 0, 200);
        if (kind < 5)
          absorb(want[j], seed, words), want[j][words] = tail[j], want[j][rate / 8 - 1] |= 1ull << 63;
      }
      t->slot(got, s, j);
      CHECK(!memcmp(got, want[j], 200), "seed");
    }
  }
  for (int n = 1; n <= W; n++) {
    if (!t->run[n])
      continue;
    size_t count = random64() % 5 + 1, step = turn & 2 ? 136 : 168, at = random64() % 4 * 8, size = (size_t)W * STRIDE;
    bytes in0 = guarded(3, 136 * count, end), in1 = guarded(4, 136 * count, end);
    uint8_t *out = guarded(5, size, end), *expect = memcpy(guarded(6, size, 0), out, size);
    CALL(t->run[n])(s, out + at, in0, in1, count, step);
    for (int j = 0; j < W; j++) {
      for (size_t b = 0; j < n && b < count; b++) {
        if (j < 2)
          absorb(want[j], (j ? in1 : in0) + 136 * b, 17);
        R->one(want[j]);
        memcpy(expect + j * STRIDE + at + b * step, want[j], 168);
      }
      t->slot(got, s, j);
      CHECK(!memcmp(got, want[j], 200), "run: state");
    }
    CHECK(!memcmp(out, expect, size), "run: bytes");
  }
  for (int n = 1; n <= 2; n++) {
    if (!t->chain[n])
      continue;
    size_t count = random64() % 12 + 1, size = (size_t)(n - 1) * STRIDE + 64;
    bytes in0 = guarded(3, 136 * count, end), in1 = guarded(4, 136 * count, end);
    uint8_t *out = guarded(5, size, end);
    for (int j = 0; j < n; j++)
      t->slot(want[j], s, j), R->one136(want[j], j ? in1 : in0, count);
    CALL(t->chain[n])(s, out, in0, in1, count);
    for (int j = 0; j < n; j++)
      t->slot(got, s, j), CHECK(!memcmp(got, want[j], 200) && !memcmp(out + j * STRIDE, got, 64), "chain");
  }
  uint64_t *lone = guarded(0, 256, end);
  size_t count = random64() % 12 + 1;
  bytes in = guarded(3, 168 * count, end);
  memcpy(got, lone, 200);
  uint64_t *other = guarded(1, 256, end); /* permuted between the calls, so that no register still holds the state */
  CALL(t->one)(lone), CALL(t->one)(other), CALL(t->one136)(lone, in + 32 * count, count), CALL(t->one)(other), CALL(t->one168)(lone, in, count);
  R->one(got), R->one136(got, in + 32 * count, count), R->one168(got, in, count);
  CHECK(!memcmp(got, lone, 200), "one");
}

/* n polynomials with coefficients in [low, high]: random, each low or high, all low, or all high. */
static kem_poly *polys(int i, int n, int low, int high, int turn) {
  kem_poly *a = guarded(i, n * sizeof *a, turn & 1);
  int how = (int)(random64() % 6);
  for (int j = 0; j < 256 * n; j++)
    a[j / 256].c[j % 256] = (int16_t)(how < 2 ? low + (int)(random64() % (unsigned)(high - low + 1)) : how < 4 ? (random64() >> 9 & 1 ? low : high)
                                      : how == 4 ? low : high);
  return a;
}

/* n bytes followed by spare bytes: random, one value repeated, or each byte one of two values. */
static uint8_t *string(int i, size_t n, size_t spare, int turn) {
  static const uint8_t special[] = {0, 255, 0x33, 0xcc, 0x3c, 0xc3, 0x0d, 0xd0, 0x07, 0x38, 0xc7, 0x71, 0x1c, 0x55, 0xaa, 0x01};
  uint8_t *p = guarded(i, n + spare, turn & 1), a = special[random64() % 16], b = special[random64() % 16];
  int how = (int)(random64() % 4);
  for (size_t j = 0; how < 2 && j < n; j++)
    p[j] = how && random64() >> 9 & 1 ? a : b;
  return p;
}

static int congruent(const kem_poly *a, const kem_poly *b, int bound) {
  for (int i = 0; i < 256; i++)
    if ((a->c[i] - b->c[i]) % Q || abs(a->c[i]) > bound)
      return 0;
  return 1;
}

static void kem(const routines *t, int turn) {
  static kem_poly x[16], tmp0[2];
  static kem_factor y[4];
  uint8_t want[400];
  int end = turn & 1;
  kem_poly *tmp = guarded(0, 2 * sizeof *tmp, end), *a = guarded(1, sizeof *a, end);
  size_t blocks = random64() % 3 + 1, count = turn & 2 ? 0 : random64() % 256;
  uint8_t *in = string(2, 168 * blocks, 64, turn), *out = guarded(3, 384, end);
  *x = *a;
  size_t n = CALL(t->sample)(a, in, blocks, count);
  CHECK(n == R->sample(x, in, blocks, count) && !memcmp(a, x, 2 * n), "sample");
  in = string(2, 384, 0, turn);
  if (turn & 2)
    R->pack12(in, polys(4, 1, 0, Q - 1, turn)), in[random64() % 384] |= turn & 4 ? 0xd0 : 0;
  CHECK(!CALL(t->unpack12)(a, in) == !R->unpack12(x, in) && !memcmp(a, x, 512), "unpack12");
  a = polys(1, 1, -t->hat, t->hat, turn);
  CALL(t->pack12)(out, a), R->pack12(want, a);
  CHECK(!memcmp(out, want, 384), "pack12");

  for (int k = 2; k <= 4; k++) {
    const __typeof__(t->set[0]) *f = &t->set[k - 2], *r = &R->set[k - 2];
    int eta = k == 2 ? 3 : 2, du = k == 4 ? 11 : 10, dv = k == 4 ? 5 : 4, from = turn / 2 % 3;
    a = guarded(1, sizeof *a, end), in = string(2, 64 * eta, 32, turn);
    CALL(f->noise_ntt)(a, in, tmp), r->noise_ntt(x, in, tmp0);
    CHECK(congruent(a, x, t->hat), "noise_ntt");
    /* factors from each routine that produces them */
    kem_factor *b = guarded(5, k * sizeof *b, end);
    for (int i = 0; i < k; i++) {
      if (from == 0)
        a = polys(1, 1, -t->hat, t->hat, turn), CALL(t->prepare)(b + i, a), R->prepare(y + i, a);
      else if (from == 1)
        in = string(2, 64 * eta, 32, turn), CALL(f->noise_prepare)(b + i, in, tmp), r->noise_prepare(y + i, in, tmp0);
      else
        in = string(2, 32 * du, 0, turn), CALL(f->expand_prepare)(b + i, in, tmp), r->expand_prepare(y + i, in, tmp0);
    }
    kem_poly *e = polys(4, 1, -t->hat, t->hat, turn);
    a = polys(1, k * (k - 1) + 1, 0, Q - 1, turn), out = guarded(3, 384, end);
    CALL(f->key_row)(out, a, b, e), r->key_row(want, a, y, e);
    CHECK(!memcmp(out, want, 384), "key_row");
    uint8_t *noise = string(6, 128, 32, turn), *m = string(7, 32, 0, turn);
    a = polys(1, k, 0, 4095, turn), out = guarded(3, 32 * du, end);
    CALL(f->encrypt_u)(out, a, b, noise, tmp), r->encrypt_u(want, a, y, noise, tmp0);
    CHECK(!memcmp(out, want, 32 * du), "encrypt_u");
    uint64_t *state = guarded(10, 408, end), lone[25];
    uint8_t *block = guarded(11, 136, end);
    memcpy(lone, state + 26, 200), R->one136(lone, block, 1);
    CALL(f->u_with)(out = guarded(3, 32 * du, end), a, b, noise, tmp, state, block);
    CHECK(!memcmp(out, want, 32 * du) && !memcmp(lone, state + 26, 200), "encrypt_u_with");
    out = guarded(3, 32 * dv, end);
    CALL(f->encrypt_v)(out, a, b, noise, m, tmp), r->encrypt_v(want, a, y, noise, m, tmp0);
    CHECK(!memcmp(out, want, 32 * dv), "encrypt_v");
    CALL(f->v_with)(out = guarded(3, 32 * dv, end), a, b, noise, m, tmp, state, block), R->one136(lone, block, 1);
    CHECK(!memcmp(out, want, 32 * dv) && !memcmp(lone, state + 26, 200), "encrypt_v_with");
    in = string(2, 32 * dv, 0, turn), out = guarded(3, 32, end);
    CALL(f->decrypt)(out, a, b, in, tmp), r->decrypt(want, a, y, in, tmp0);
    CHECK(!memcmp(out, want, 32), "decrypt");
    CALL(f->decrypt_with)(out = guarded(3, 32, end), a, b, in, tmp, state, block), R->one136(lone, block, 1);
    CHECK(!memcmp(out, want, 32) && !memcmp(lone, state + 26, 200), "decrypt_with");
    if (t->key_factor) {
      kem_poly *u = guarded(8, k * sizeof *u, end);
      for (int i = 0; i < k; i++) {
        uint8_t *c = string(9, 32 * du, 0, turn);
        CALL(t->prepare)(b + i, a + i), CALL(f->expand_ntt)(u + i, c, tmp), r->expand_prepare(y + i, c, tmp0);
      }
      CALL(f->decrypt)(out, u, b, in, tmp), r->decrypt(want, a, y, in, tmp0);
      CHECK(!memcmp(out, want, 32), "decrypt, kept key");
    }
    size_t length = 32 * (size_t)(du * k + dv), bit = (size_t)turn * 13 % (8 * length);
    uint8_t *c = guarded(2, length, end), *c2 = memcpy(guarded(8, length, end), c, length), *other = guarded(6, 32, end);
    CALL(f->select)(out, m, other, c, c2);
    CHECK(!memcmp(out, m, 32), "select, equal");
    c2[bit / 8] ^= (uint8_t)(1 << bit % 8);
    CALL(f->select)(out, m, other, c, c2);
    CHECK(!memcmp(out, other, 32), "select, different");
    size_t second = (bit / 8 + 16 * (1 + random64() % (length / 16 - 1))) % length; /* differences must not cancel */
    c2[second] ^= (uint8_t)(1 << bit % 8);
    CALL(f->select)(out, m, other, c, c2);
    CHECK(!memcmp(out, other, 32), "select, different twice");
  }
}

/* The challenge at the limit of two blocks, whose last term reads byte 269, 270 or 271 of the stream, or would read byte 272. */
static void last_bytes(const routines *t, int turn) {
  uint64_t *lone = guarded(0, 256, 0), next[25];
  uint8_t *in = guarded(1, 272 + 64, 1);
  uint16_t *offsets = guarded(3, 128, 1), other[64];
  size_t tau = (size_t[]){39, 49, 60}[turn % 3], last = 269 + (size_t)turn / 3 % 4, left = tau - 2;
  int c[513] = {0}, same = 1;
  for (size_t b = 8; b < last - 1; b++) /* 255 is refused for all terms but the last, which takes any byte */
    random64() % (last - 1 - b) < left ? (void)(in[b] %= 257 - tau, left--) : (void)(in[b] = 255);
  in[last - 1] %= 257 - tau;
  memcpy(lone, in + 136, 136), undo(lone), memcpy(next, lone, 200), R->one(next);
  CHECK(!memcmp(next, in + 136, 136), "the inverse permutation");
  int whole = CALL(t->challenge)(offsets, lone, in, random64() % (unsigned)t->width, tau);
  CHECK(!whole == (last == 272) && !whole == !fastpq_dsa_challenge_portable(other, in, 272, tau), "challenge at the limit");
  for (size_t i = 0; whole && i < tau; i++)
    c[offsets[i] % 513]++, c[other[i] % 513]--;
  for (int i = 0; i < 513; i++)
    same &= !c[i];
  CHECK(same, "challenge at the limit");
}

/* Matrix entries and the ML-DSA challenge, from input with many rejected candidates. */
static void short_of_bytes(const routines *t, int turn) {
  uint64_t *lone = guarded(0, 256, 0), next[25];
  uint8_t *in = guarded(1, 1008 + 64, 1);
  int32_t *a = guarded(2, 1024 + 64, 1), want[272];
  uint16_t *offsets = guarded(3, 128, 1), other[64];
  size_t slot = random64() % (unsigned)t->width, tau = (size_t[]){39, 49, 60}[turn % 3];
  int c[513] = {0}, same = 1;
  memcpy(next, lone, 200), R->one(next), memcpy(in + 840, next, 168);
  memset(in + 3 * (random64() % 100), 255, 3 * (size_t)(turn % 100));
  size_t n = fastpq_dsa_sample_portable(want, in, 6, 0);
  CHECK(CALL(t->entry)(a, lone, in, slot, random64() % 5) == (n == 256) && !memcmp(a, want, 4 * n), "entry");
  in = guarded(1, 272 + 64, 1), memcpy(in + 136, next, 136), memset(in + 8, 255, (size_t)turn % 129);
  CHECK(CALL(t->challenge)(offsets, lone, in, slot, tau) && fastpq_dsa_challenge_portable(other, in, 272, tau), "challenge");
  for (size_t i = 0; i < tau; i++)
    c[offsets[i] % 513]++, c[other[i]]--;
  for (int i = 0; i < 513; i++)
    same &= !c[i];
  CHECK(same, "challenge");
  kem_poly *x = guarded(2, sizeof *x, 1), y;
  in = guarded(1, 504 + 64, 1), memset(in, 255, (size_t)turn % 505), memcpy(next, lone, 200);
  for (n = R->sample(&y, in, 3, 0), t->entries(x, lone, in, slot); n < 256; n = R->sample(&y, in, 1, n))
    R->one(next), memcpy(in, next, 168);
  CHECK(!memcmp(x, &y, 512), "entries");
}

/* Steps that the tables call only in sequence must not rely on what the step before left in registers. */
static void steps(int turn) {
#ifdef FASTPQ_X86
#define STEPS(X, t) X(bytes2, t) X(bytes3, t) X(bytes16, t) X(widen2, t) X(widen3, t)
#define DECLARE(name, t) void fastpq_kem_##name##_##t(kem_poly *, const void *);
#define ENTRY(name, t) fastpq_kem_##name##_##t,
  STEPS(DECLARE, avx2) STEPS(DECLARE, avx512y)
  static void (*const step[2][5])(kem_poly *, const void *) = {{STEPS(ENTRY, avx2)}, {STEPS(ENTRY, avx512y)}};
  for (int i = 0; (now == FASTPQ_AVX2 || now == FASTPQ_AVX512Y) && i < 5; i++) {
    kem_poly *in = guarded(0, sizeof *in, 1), a = *in, b = *in;
    CALL(step[now != FASTPQ_AVX2][i])(&a, in), CALL(step[now != FASTPQ_AVX2][i])(&b, in);
    CHECK(!memcmp(&a, &b, sizeof a), "a step on its own");
  }
#endif
  (void)turn;
}

int main(void) {
  unsigned cpu[16];
  (void)run_files;
  if (!fastpq_mlkem512_keygen_linked)
    return 1;
  for (int i = targets(cpu); i-- > 0;)
    for (int turn = 0; turn < 13000; turn++) {
      now = cpu[i], kept.wide = now == FASTPQ_AVX2 ? 1 : now == FASTPQ_AVX512Y || now == FASTPQ_AVX512 || now == FASTPQ_ZEN ? 2 : 0;
      across = turn % 16 >= 14;
      if (turn < 240)
        last_bytes(table(now), turn), steps(turn);
      if (turn < 2000)
        pool(table(now), turn), short_of_bytes(table(now), turn);
      if (now < 100 || now > 108)
        kem(table(now), turn);
      CHECK(!kept.broken, "a register of the caller");
    }
  printf("%ld failures\n", bad);
  return bad != 0;
}
