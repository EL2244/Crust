/* The public functions on buffers that end at a guard page or cross a multiple of 4 GiB. All targets agree; invalid
 * inputs are rejected. */
#include "edge.h"
#include "vectors.h"
#include "guard.h"
static long bad;
/* Calls find bytes on the stack that every sampler refuses, so that a result that depends on them is wrong. */
static int dirty;
static __attribute__((noinline)) unsigned painted(unsigned cpu) {
  uint8_t below[160 << 10];
  if (dirty)
    memset(below, 255, sizeof below);
  __asm__ volatile("" : : "r"(below) : "memory");
  return cpu;
}
#define CHECK(c) (void)((painted(0), (c)) || (bad++ < 30 && printf("FAIL cpu %u set %d case %d: %s\n", cpu, set, turn, #c)))
static int empty(const void *p, size_t n) { return !*(const uint8_t *)p && !memcmp(p, (const uint8_t *)p + 1, n - 1); }
#define COPY(i, p, n) memcpy(guarded(i, n, 1), p, n)
#define cpu painted(target)

#define KEM(N, K)                                                                                                     \
  static void kem##N(unsigned target, int turn) {                                                                     \
    enum { set = N, EK = FASTPQ_MLKEM##N##_EK, DK = FASTPQ_MLKEM##N##_DK, CT = FASTPQ_MLKEM##N##_CT };                \
    uint8_t *seed = guarded(0, 64, 1), *m = guarded(1, 32, 1), *ek = guarded(2, EK, 1), *dk = guarded(3, DK, 1);      \
    uint8_t *ct = guarded(4, CT, 1), *key = guarded(5, 32, 1), *got = guarded(6, 32, 1), *other, want[DK + EK];       \
    fastpq_mlkem##N##_ek *pe = guarded(7, sizeof *pe, 1);                                                             \
    fastpq_mlkem##N##_dk *pd = guarded(8, sizeof *pd, 1);                                                             \
    fastpq_mlkem##N##_keygen(cpu, ek, dk, seed), fastpq_mlkem##N##_keygen(0, want + DK, want, seed);                  \
    CHECK(!memcmp(dk, want, DK) && !memcmp(ek, want + DK, EK));                                                       \
    CHECK(fastpq_mlkem##N##_encaps(cpu, ct, key, ek, m) && fastpq_mlkem##N##_prepare_ek(cpu, pe, ek));                \
    fastpq_mlkem##N##_encaps_prepared(other = guarded(9, CT, 1), got, pe, m);                                         \
    CHECK(!memcmp(ct, other, CT) && !memcmp(key, got, 32));                                                           \
    CHECK(fastpq_mlkem##N##_decaps(cpu, got, ct, dk) && !memcmp(key, got, 32));                                       \
    fastpq_mlkem##N##_keygen_prepared(cpu, other = guarded(9, EK, 1), pd, seed);                                      \
    fastpq_mlkem##N##_decaps_prepared(got = guarded(6, 32, 1), ct, pd);                                               \
    CHECK(!memcmp(ek, other, EK) && !memcmp(key, got, 32) && fastpq_mlkem##N##_prepare_dk(cpu, pd, dk));              \
    /* a modified ciphertext gives J(z, c) */                                                                         \
    fastpq_sha3 h;                                                                                                    \
    ct[(size_t)turn * 7 % CT] ^= (uint8_t)(1 << turn % 8);                                                            \
    fastpq_shake256_init(0, &h), fastpq_sha3_absorb(&h, seed + 32, 32), fastpq_sha3_absorb(&h, ct, CT), fastpq_sha3_squeeze(&h, want, 32); \
    CHECK(fastpq_mlkem##N##_decaps(cpu, got, ct, dk) && !memcmp(want, got, 32));                                      \
    fastpq_mlkem##N##_decaps_prepared(got = guarded(6, 32, 1), ct, pd);                                               \
    CHECK(!memcmp(want, got, 32));                                                                                    \
    /* a modified hash or key; a coefficient of t equal to q - 1 or q */                                                 \
    other = COPY(9, dk, DK), other[turn & 1 ? DK - 64 + turn / 2 % 32 : 384 * K + turn * 3 % EK] ^= (uint8_t)(1 << turn % 8); \
    CHECK(!fastpq_mlkem##N##_decaps(cpu, got, ct, other) && !fastpq_mlkem##N##_prepare_dk(cpu, pd, other));           \
    CHECK(!memcmp(want, got, 32) && empty(pd, sizeof *pd) && !fastpq_mlkem##N##_decaps_prepared(got, ct, pd) && !memcmp(want, got, 32)); \
    int at = turn * 5 % (256 * K), v = 3328 + (turn >> 1 & 1);                                                        \
    uint8_t *e = ek + at / 2 * 3;                                                                                     \
    if (at & 1)                                                                                                       \
      e[1] = (uint8_t)((e[1] & 15) | v << 4), e[2] = (uint8_t)(v >> 4);                                               \
    else                                                                                                              \
      e[0] = (uint8_t)v, e[1] = (uint8_t)((e[1] & 240) | v >> 8);                                                     \
    CHECK(fastpq_mlkem##N##_encaps(cpu, ct, key, ek, m) == (v < 3329) && fastpq_mlkem##N##_prepare_ek(cpu, pe, ek) == (v < 3329)); \
    CHECK(empty(pe, sizeof *pe) == (v == 3329) && fastpq_mlkem##N##_encaps_prepared(ct, key, pe, m) == (v < 3329));   \
  }
KEM(512, 2) KEM(768, 3) KEM(1024, 4)

#define DSA(N, K, L, S, OMEGA)                                                                                        \
  static void dsa##N(unsigned target, int turn) {                                                                     \
    enum { set = N, PK = FASTPQ_MLDSA##N##_PK, SK = FASTPQ_MLDSA##N##_SK, SIG = FASTPQ_MLDSA##N##_SIG, H = SIG - OMEGA - K }; \
    size_t n = (size_t)turn * 37 % 2100, cn = turn % 3 ? (size_t)turn * 11 % 256 : 255;                                \
    uint8_t *seed = guarded(0, 32, 1), *rnd = guarded(1, 32, 1), *pk = guarded(2, PK, 1), *sk = guarded(3, SK, 1);    \
    uint8_t *sig = guarded(4, SIG, 1), *m = guarded(5, n, 1), *c = guarded(6, cn + 1, 1) + 1, *mu = guarded(7, 64, 1), *other, want[SK + PK]; \
    static fastpq_mldsa##N##_signer s;                                                                                \
    static fastpq_mldsa##N##_verifier v;                                                                              \
    CHECK(fastpq_mldsa##N##_keygen(cpu, pk, sk, seed) && fastpq_mldsa##N##_keygen(0, want + SK, want, seed));         \
    CHECK(!memcmp(sk, want, SK) && !memcmp(pk, want + SK, PK));                                                       \
    CHECK(fastpq_mldsa##N##_sign(cpu, sig, sk, m, n, c, cn, rnd) && fastpq_mldsa##N##_sign(0, want, sk, m, n, c, cn, rnd)); \
    CHECK(!memcmp(sig, want, SIG) && fastpq_mldsa_mu(cpu, mu, sk + 64, 0, c, cn, m, n));                              \
    fastpq_sha3 hash;                                                                                                 \
    fastpq_shake256_init(0, &hash), fastpq_sha3_absorb(&hash, sk + 64, 64), fastpq_sha3_absorb(&hash, (uint8_t[]){0, (uint8_t)cn}, 2); \
    fastpq_sha3_absorb(&hash, c, cn), fastpq_sha3_absorb(&hash, m, n), fastpq_sha3_squeeze(&hash, want, 64);          \
    CHECK(!memcmp(mu, want, 64));                                                                                     \
    CHECK(turn & 1 ? fastpq_mldsa##N##_prepare_sk(cpu, &s, sk) : fastpq_mldsa##N##_keygen_prepared(cpu, guarded(8, PK, 1), &s, seed)); \
    CHECK(fastpq_mldsa##N##_sign_prepared(other = guarded(8, SIG, 1), &s, m, n, c, cn, rnd) && !memcmp(sig, other, SIG)); \
    CHECK(fastpq_mldsa##N##_prepare_pk(cpu, &v, pk));                                                                 \
    for (int how = 0; how < 9; how++) { /* unchanged; one bit flipped; hints out of order, repeated, left over or miscounted */ \
      uint8_t *x = COPY(8, sig, SIG), *h = x + H, ones = h[OMEGA + K - 1], row = (uint8_t)(turn % K), from = row ? h[OMEGA + row - 1] : 0; \
      if (how == 1) x[turn % (N == 44 ? 32 : N == 65 ? 48 : 64)] ^= (uint8_t)(1 << turn % 8);                         \
      if (how == 2) x[(size_t)turn * 29 % SIG] ^= (uint8_t)(1 << turn % 8);                                           \
      if ((how == 3 || how == 4) && h[OMEGA + row] - from < 2) continue;                                              \
      if (how == 3) from += (uint8_t)(turn % (h[OMEGA + row] - from - 1)), h[from] ^= h[from + 1], h[from + 1] ^= h[from], h[from] ^= h[from + 1]; \
      if (how == 4 && ones < OMEGA) {                                                                                 \
        memmove(h + from + 1, h + from, (size_t)(ones - from));                                                       \
        for (int i = row; i < K; i++) h[OMEGA + i]++;                                                                 \
      }                                                                                                               \
      if (how == 5 && ones < OMEGA) h[turn & 1 ? ones : OMEGA - 1] = 1;                                               \
      if (how == 6) h[OMEGA + K - 1] = OMEGA + 1;                                                                     \
      if (how == 7) h[OMEGA + row] = (uint8_t)(from - 1);                                                             \
      for (int i = 0; how == 8 && i < OMEGA + K; i++) /* increasing up to the last count, which points past the end */      \
        h[i] = (uint8_t)(i == OMEGA + K - 1 ? 255 : i >= OMEGA ? i - K + 1 : i == OMEGA - 1 ? 0 : i);                 \
      int same = !memcmp(x, sig, SIG);                                                                                \
      CHECK(fastpq_mldsa##N##_verify(cpu, pk, x, m, n, c, cn) == same && fastpq_mldsa##N##_verify_mu(cpu, pk, x, mu) == same); \
      CHECK(fastpq_mldsa##N##_verify_prepared(&v, x, m, n, c, cn) == same && fastpq_mldsa##N##_verify_prepared_mu(&v, x, mu) == same); \
    }                                                                                                                 \
    c = guarded(6, 256, 1);                                                                                           \
    CHECK(!fastpq_mldsa##N##_sign(cpu, sig, sk, m, n, c, 256, rnd) && !fastpq_mldsa##N##_sign_prepared(sig, &s, m, n, c, 256, rnd)); \
    CHECK(!fastpq_mldsa##N##_verify(cpu, pk, sig, m, n, c, 256) && !fastpq_mldsa##N##_verify_prepared(&v, sig, m, n, c, 256)); \
    CHECK(!fastpq_mldsa_mu(cpu, mu, sk + 64, turn & 1, c, 256, m, n));                                                \
    CHECK(!fastpq_mldsa_mu(cpu, mu, sk + 64, turn & 1 ? 2 : 256, c, 0, m, n));                                         \
    CHECK(fastpq_mldsa##N##_sign(cpu, sig, sk, 0, 0, c, 70, rnd) && fastpq_mldsa##N##_verify(cpu, pk, sig, 0, 0, c, 70)); \
    /* with an all-zero key, A and t would be 0, and z = 0 would verify with the hash of mu and zeros */                   \
    memset(&v, 0, sizeof v), memset(want, 0, 1024), memset(sig, 0, SIG);                                              \
    for (int i = 0, bits = N == 44 ? 18 : 20; i < 256 * L; i++)                                                       \
      sig[H - 32 * bits * L + (bits * i + bits - 1) / 8] |= (uint8_t)(1 << (bits * i + bits - 1) % 8);                \
    fastpq_shake256_init(0, &hash), fastpq_sha3_absorb(&hash, mu, 64), fastpq_sha3_absorb(&hash, want, K * (N == 44 ? 192 : 128)); \
    fastpq_sha3_squeeze(&hash, sig, N == 44 ? 32 : N == 65 ? 48 : 64);                                                \
    CHECK(!fastpq_mldsa##N##_verify_prepared_mu(&v, sig, mu) && !fastpq_mldsa##N##_verify_prepared(&v, sig, m, n, c, 0)); \
    sk[128 + S * (turn % (K + L))] |= 15; /* a coefficient of s out of range */                                           \
    CHECK(!fastpq_mldsa##N##_sign_mu(cpu, sig, sk, mu, rnd) && !fastpq_mldsa##N##_prepare_sk(cpu, &s, sk));           \
    CHECK(empty(&s, sizeof s) && !fastpq_mldsa##N##_sign_prepared_mu(sig, &s, mu, rnd) && !fastpq_mldsa##N##_sign_prepared(sig, &s, m, n, c, 0, rnd)); \
  }
DSA(44, 4, 4, 96, 80) DSA(65, 6, 5, 128, 55) DSA(87, 8, 7, 96, 75)
#undef cpu

/* Multi-block output squeezed in two pieces equals that of the portable code squeezed one byte at a time. */
static void shake(unsigned cpu, int turn) {
  enum { set = 0 };
  size_t n = (size_t)turn * 5;
  uint8_t *in = guarded(0, n, 1), *out = guarded(1, n, 1), byte;
  fastpq_sha3 a, b;
  (turn & 1 ? fastpq_shake128_init : fastpq_shake256_init)(cpu, &a), (turn & 1 ? fastpq_shake128_init : fastpq_shake256_init)(0, &b);
  fastpq_sha3_absorb(&a, in, n), fastpq_sha3_squeeze(&a, out, n / 7), fastpq_sha3_squeeze(&a, out + n / 7, n - n / 7), fastpq_sha3_absorb(&b, in, n);
  for (size_t i = 0; i < n; i++)
    fastpq_sha3_squeeze(&b, &byte, 1), CHECK(byte == out[i]);
}

/* A message absorbed in two pieces, compared with the portable code fed byte by byte. */
static void pieces(unsigned cpu, int turn) {
  static void (*const init[])(unsigned, fastpq_sha3 *) = {fastpq_sha3_224_init, fastpq_sha3_256_init, fastpq_sha3_384_init,
                                                          fastpq_sha3_512_init, fastpq_shake128_init, fastpq_shake256_init};
  uint8_t *in = guarded(0, 512, 1), got[28], want[28];
  for (int set = 0; set < 6; set++) {
    fastpq_sha3 a, b;
    init[set](cpu, &a), fastpq_sha3_absorb(&a, in, (size_t)turn), fastpq_sha3_absorb(&a, in + turn, 512 - (size_t)turn);
    init[set](0, &b);
    for (int i = 0; i < 512; i++)
      fastpq_sha3_absorb(&b, in + i, 1);
    fastpq_sha3_squeeze(&a, got, 28), fastpq_sha3_squeeze(&b, want, 28), CHECK(!memcmp(got, want, 28));
  }
}

/* mu for lengths around block boundaries */
static void mu(unsigned cpu, int turn) {
  enum { set = 0 };
  for (size_t cn = (size_t)turn % 3; cn < 256; cn += 23) {
    size_t n = (size_t)turn * 3 + cn % 3;
    uint8_t *tr = guarded(0, 64, 1), *c = guarded(1, cn, 1), *m = guarded(2, n, 1), *got = guarded(3, 64, 1), want[64];
    fastpq_sha3 h;
    fastpq_shake256_init(0, &h), fastpq_sha3_absorb(&h, tr, 64), fastpq_sha3_absorb(&h, (uint8_t[]){turn & 1, (uint8_t)cn}, 2);
    fastpq_sha3_absorb(&h, c, cn), fastpq_sha3_absorb(&h, m, n), fastpq_sha3_squeeze(&h, want, 64);
    CHECK(fastpq_mldsa_mu(cpu, got, tr, turn & 1, c, cn, m, n) && !memcmp(got, want, 64));
  }
}

/* Compares fastpq_cpu() with /proc/cpuinfo. */
static void processor(void) {
#if defined(__linux__) && (defined(FASTPQ_X86) || defined(FASTPQ_ARM))
  static char text[1 << 14];
  FILE *f = fopen("/proc/cpuinfo", "r");
  unsigned cpu = fastpq_cpu(), want;
  int set = 0, turn = 0;
  if (!f || !fread(text, 1, sizeof text - 1, f) || !strstr(text, "\n\n"))
    return;
  for (char *p = strcpy(strstr(text, "\n\n"), " ") - 1; p > text; p--)
    *p = *p == '\n' || *p == '\t' ? ' ' : *p;
#define HAS(word) !!strstr(text, " " word " ")
#ifdef FASTPQ_X86
  want = !(HAS("avx2") && HAS("bmi1") && HAS("bmi2") && HAS("popcnt"))                         ? FASTPQ_PORTABLE
         : !(HAS("avx512f") && HAS("avx512dq") && HAS("avx512bw") && HAS("avx512vl"))          ? FASTPQ_AVX2
         : !(HAS("avx512vbmi") && HAS("avx512_vbmi2") && HAS("avx512_vnni"))                   ? FASTPQ_AVX512Y
         : HAS("AuthenticAMD")                                                                 ? FASTPQ_ZEN
         : HAS("avx512_fp16")                                                                  ? FASTPQ_AVX512
                                                                                               : FASTPQ_AVX512Y;
#else
  want = !HAS("sha3") ? FASTPQ_NEON : HAS("implementer : 0x61") ? FASTPQ_APPLE : HAS("implementer : 0x41") && HAS("part : 0xd4f") ? FASTPQ_V2 : FASTPQ_SHA3;
  want |= HAS("dit") * FASTPQ_DIT | HAS("sb") * FASTPQ_SB;
#endif
  CHECK(cpu == want);
#endif
}

int main(void) {
  unsigned cpu[16];
  (void)run_files;
  processor();
  for (int i = targets(cpu); i-- > 0;)
    for (int turn = 0; turn < (cpu[i] >= 100 && cpu[i] < 256 ? 64 : 768); turn++) {
      across = turn % 5 == 4, dirty = turn % 32 == 7;
      kem512(cpu[i], turn), kem768(cpu[i], turn), kem1024(cpu[i], turn);
      if (turn < 170)
        pieces(cpu[i], turn);
      if (turn < 96)
        shake(cpu[i], turn), mu(cpu[i], turn), dsa44(cpu[i], turn), dsa65(cpu[i], turn), dsa87(cpu[i], turn);
    }
  printf("%ld failures\n", bad);
  return bad != 0;
}
