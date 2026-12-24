/* The public functions that take secrets, for residue.c (library built with -DFASTPQ_TAINT) and tools/stack.c.
 * make writes the inputs and marks the secret bytes. round selects the secrets; the public inputs are those of round 0. */
#include <string.h>
#include "fastpq.h"

enum { IN = 1 << 13, OUT = 1 << 17, KEY = 1 << 13 }; /* a prepared key is stored in the output at offset KEY */
typedef struct {
  const char *name;
  void (*make)(uint8_t *in, uint8_t *secret, unsigned round);
  int (*run)(unsigned cpu, uint8_t *out, const uint8_t *in);
} call;

static void fill(uint8_t *p, size_t n, uint64_t seed) {
  for (seed = seed * 0x9e3779b97f4a7c15 + 1; n--; *p++ = seed >> 32) seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17; /* Marsaglia's xorshift */
}
static void hide(uint8_t *in, uint8_t *secret, size_t at, size_t n, const uint8_t *value) {
  memcpy(in + at, value, n);
  memset(secret + at, 1, n);
}
static void make_seed(uint8_t *in, uint8_t *secret, unsigned round) {
  fill(in, 500, 100 + round);
  memset(secret, 1, 500);
}
static inline void make_rare(uint8_t *in, uint8_t *secret, unsigned round) { /* a seed for which ML-DSA-65 needs a third block for a polynomial of s */
  make_seed(in, secret, round ? round : 4324 - 100);
}
static int shake(unsigned cpu, uint8_t *out, const uint8_t *in) {
  fastpq_sha3 *h = (fastpq_sha3 *)(out + KEY);
  fastpq_shake256_init(cpu, h);
  fastpq_sha3_absorb(h, in, 5);
  fastpq_sha3_absorb(h, in + 5, 495);
  fastpq_sha3_squeeze(h, out, 300);
  return 1;
}

/* encaps: m, ek. decaps: dk, ct; in later rounds s and z are those of another key. */
#define KEM(N)                                                                                          \
  enum { EK##N = FASTPQ_MLKEM##N##_EK, DK##N = FASTPQ_MLKEM##N##_DK };                                  \
  static void make_encaps##N(uint8_t *in, uint8_t *secret, unsigned round) {                            \
    uint8_t seed[64], dk[DK##N];                                                                        \
    fill(seed, 64, 1), fastpq_mlkem##N##_keygen(0, in + 32, dk, seed);                                  \
    fill(seed, 32, 200 + round), hide(in, secret, 0, 32, seed);                                         \
  }                                                                                                     \
  static void make_decaps##N(uint8_t *in, uint8_t *secret, unsigned round) {                            \
    uint8_t seed[64], ek[EK##N], dk[DK##N], key[32];                                                    \
    fill(seed, 64, 1), fastpq_mlkem##N##_keygen(0, ek, in, seed);                                       \
    fastpq_mlkem##N##_encaps(0, in + DK##N, key, ek, seed);                                             \
    fill(seed, 64, 1 + round), fastpq_mlkem##N##_keygen(0, ek, dk, seed);                               \
    hide(in, secret, 0, EK##N - 32, dk), hide(in, secret, DK##N - 32, 32, dk + DK##N - 32);             \
  }                                                                                                     \
  static int kem_keygen##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                             \
    return fastpq_mlkem##N##_keygen(cpu, out, out + EK##N, in), 1;                                      \
  }                                                                                                     \
  static int kem_keygen_prepared##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                    \
    return fastpq_mlkem##N##_keygen_prepared(cpu, out, (void *)(out + KEY), in), 1;                     \
  }                                                                                                     \
  static int encaps##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                                 \
    return fastpq_mlkem##N##_encaps(cpu, out + 32, out, in + 32, in);                                   \
  }                                                                                                     \
  static int encaps_prepared##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                        \
    return fastpq_mlkem##N##_prepare_ek(cpu, (void *)(out + KEY), in + 32) &&                           \
           (fastpq_mlkem##N##_encaps_prepared(out + 32, out, (void *)(out + KEY), in), 1);              \
  }                                                                                                     \
  static int decaps##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                                 \
    return fastpq_mlkem##N##_decaps(cpu, out, in + DK##N, in);                                          \
  }                                                                                                     \
  static int prepare_dk##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                             \
    return fastpq_mlkem##N##_prepare_dk(cpu, (void *)(out + KEY), in);                                  \
  }                                                                                                     \
  static int decaps_prepared##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                        \
    return prepare_dk##N(cpu, out, in) && (fastpq_mlkem##N##_decaps_prepared(out, in + DK##N, (void *)(out + KEY)), 1); \
  }
#define KEM_CALLS(N)                                                                                    \
  {"mlkem" #N "_keygen", make_seed, kem_keygen##N}, {"mlkem" #N "_keygen_prepared", make_seed, kem_keygen_prepared##N}, \
  {"mlkem" #N "_encaps", make_encaps##N, encaps##N}, {"mlkem" #N "_encaps_prepared", make_encaps##N, encaps_prepared##N}, \
  {"mlkem" #N "_decaps", make_decaps##N, decaps##N}, {"mlkem" #N "_prepare_dk", make_decaps##N, prepare_dk##N},           \
  {"mlkem" #N "_decaps_prepared", make_decaps##N, decaps_prepared##N},

/* sign: rnd, 64 bytes of context and message (or mu), sk; rnd, K, s1, s2 and t0 are secret. */
#define SIG(N)                                                                                          \
  enum { PK##N = FASTPQ_MLDSA##N##_PK, SK##N = FASTPQ_MLDSA##N##_SK };                                  \
  static void make_sign##N(uint8_t *in, uint8_t *secret, unsigned round) {                              \
    uint8_t seed[64], pk[PK##N], sk[SK##N];                                                             \
    fill(in, 96, 1), fastpq_mldsa##N##_keygen(0, pk, in + 96, in);                                      \
    fill(seed, 64, 1 + round), fastpq_mldsa##N##_keygen(0, pk, sk, seed);                               \
    hide(in, secret, 0, 32, seed + 32), hide(in, secret, 96 + 32, 32, sk + 32);                         \
    hide(in, secret, 96 + 128, SK##N - 128, sk + 128);                                                  \
  }                                                                                                     \
  static int dsa_keygen##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                             \
    return fastpq_mldsa##N##_keygen(cpu, out, out + PK##N, in);                                         \
  }                                                                                                     \
  static int dsa_keygen_prepared##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                    \
    return fastpq_mldsa##N##_keygen_prepared(cpu, out, (void *)(out + KEY), in);                        \
  }                                                                                                     \
  static int sign##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                                   \
    return fastpq_mldsa##N##_sign(cpu, out, in + 96, in + 40, 50, in + 32, 8, in);                      \
  }                                                                                                     \
  static int sign_mu##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                                \
    return fastpq_mldsa##N##_sign_mu(cpu, out, in + 96, in + 32, in);                                   \
  }                                                                                                     \
  static int prepare_sk##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                             \
    return fastpq_mldsa##N##_prepare_sk(cpu, (void *)(out + KEY), in + 96);                             \
  }                                                                                                     \
  static int sign_prepared##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                          \
    return prepare_sk##N(cpu, out, in) && fastpq_mldsa##N##_sign_prepared(out, (void *)(out + KEY), in + 40, 50, in + 32, 8, in); \
  }
#define DSA_CALLS(N)                                                                                    \
  {"mldsa" #N "_keygen", make_seed, dsa_keygen##N}, {"mldsa" #N "_keygen_prepared", make_seed, dsa_keygen_prepared##N}, \
  {"mldsa" #N "_sign", make_sign##N, sign##N}, {"mldsa" #N "_sign_mu", make_sign##N, sign_mu##N},                         \
  {"mldsa" #N "_prepare_sk", make_sign##N, prepare_sk##N}, {"mldsa" #N "_sign_prepared", make_sign##N, sign_prepared##N},

/* A control, which the test must report. */
static int control_left(unsigned cpu, uint8_t *out, const uint8_t *in) {
  volatile uint8_t copy[32];
  shake(cpu, out, in);
  for (int i = 0; i < 32; i++) copy[i] = out[i];
  return (void)copy, 1;
}

KEM(512) KEM(768) KEM(1024)
SIG(44) SIG(65) SIG(87)
static const call calls[] = {
    {"shake256", make_seed, shake}, KEM_CALLS(512) KEM_CALLS(768) KEM_CALLS(1024)
    DSA_CALLS(44) DSA_CALLS(65) DSA_CALLS(87) {"mldsa65_keygen_rare", make_rare, dsa_keygen65},
    {"control_left", make_seed, control_left}};
enum { CALLS = sizeof calls / sizeof *calls };

/* The targets that this processor supports, starting with the portable one. */
static inline unsigned targets(unsigned list[8]) {
  static const char *const runs[] = {[FASTPQ_PORTABLE] = "", [FASTPQ_AVX2] = "\1", [FASTPQ_AVX512Y] = "\1\2", [FASTPQ_AVX512] = "\1\2\3\7",
      [FASTPQ_ZEN] = "\1\2\3\7", [FASTPQ_NEON] = "\4", [FASTPQ_SHA3] = "\4\5\6\10", [FASTPQ_APPLE] = "\4\5\6\10", [FASTPQ_V2] = "\4\5\6\10"};
  unsigned own = fastpq_cpu(), n = 0;
#ifdef __x86_64__ /* Ice Lake supports the 512-bit targets, which fastpq_cpu does not select */
  if (own == FASTPQ_AVX512Y && __builtin_cpu_supports("avx512vbmi2") && __builtin_cpu_supports("avx512vnni")) own = FASTPQ_AVX512;
#endif
  list[n++] = FASTPQ_PORTABLE | (own & ~255u);
  for (const char *t = runs[own & 255]; *t; t++) list[n++] = *t | (own & ~255u);
  return n;
}

/* For comparing two calls: the values made public in round 0 overwrite those made public in a later round. The later results
 * are then wrong, but everything that depends only on public values is the same in both rounds. */
#ifdef REPLAY
static struct { uint8_t bytes[1 << 20]; size_t at, recorded; int on, later, lost; } replay;
static void *caller;
static uint64_t mode; /* MXCSR or PSTATE.DIT during the call */
static int refuse;    /* the samplers for s1 and s2 report no coefficient, and the first block for a challenge has no usable byte */
void fastpq_made_public(const void *p, size_t n) {
  volatile uint8_t *b = (volatile uint8_t *)p;
  caller = __builtin_return_address(0);
#ifdef __x86_64__
  __asm__ volatile("stmxcsr %0" : "=m"(mode));
#else
  static int dit = -1;
  if (dit < 0 ? (dit = fastpq_cpu() & FASTPQ_DIT) : dit) __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(mode));
#endif
  for (size_t i = n == 136 ? 8 : 0; refuse && (n == 136 || n == (size_t)refuse) && i < n; i++) b[i] = n == 136 ? 255 : 0;
  if (!replay.on) return;
  if (replay.later && replay.at + n > replay.recorded) replay.lost = 1, n = 0;
  for (size_t i = 0; i < n; i++, replay.at++) {
    if (replay.later) b[i] = replay.bytes[replay.at];
    else replay.bytes[replay.at] = b[i];
  }
}
static inline void replay_round(unsigned round) {
  if (round == 1) replay.recorded = replay.at;
  replay.on = 1, replay.later = round > 0, replay.at = 0, replay.lost = 0;
}
#endif
