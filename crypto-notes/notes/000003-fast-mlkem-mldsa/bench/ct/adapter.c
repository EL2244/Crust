/* The calls that take secrets, for the tools in tools/ct. The argument is the number of a target (fastpq.h), by default the
 * processor's; for the taint tests it may go on with +public-message or, if built with -DWITHHOLD, with + and a name that kind returns.
 *
 * build.sh links this file twice. plain is the library as it is shipped. marked is built with -DFASTPQ_TAINT: the values that
 * the code may reveal are recorded once, for the input course, and overwrite those of every later call. The results are then
 * wrong, but all calls reveal the same values, so nothing else may differ among them. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ct.h"
#include "edge.h"
#include "fastpq.h"
#include "machine_dsa.h"

typedef uint8_t u8;
typedef const struct ct_op op;
#define PREPARE(name) static void name(op *o, u8 *work, u8 *secret, const u8 *in)
#define RUN(name) static int name(op *o, u8 *out, const u8 *work)
static unsigned cpu;
static char option[24];

/* n bytes from a seed and a number */
static void draw(u8 *out, size_t n, const u8 seed[32], uint32_t number) {
  fastpq_sha3 h;
  fastpq_shake128_init(0, &h);
  fastpq_sha3_absorb(&h, seed, 32), fastpq_sha3_absorb(&h, (u8 *)&number, 4);
  fastpq_sha3_squeeze(&h, out, n);
}
static u8 *pack(u8 *out, int top, int sign, const void *v, int width, size_t count, int bits) {
  uint32_t held = 0, have = 0;
  for (size_t i = 0; i < count; i++) {
    held |= (uint32_t)(top + sign * (width == 1 ? ((const int8_t *)v)[i] : (int16_t)(((const u8 *)v)[2 * i] | ((const u8 *)v)[2 * i + 1] << 8))) << have;
    for (have += bits; have >= 8; have -= 8, held >>= 8) *out++ = (u8)held;
  }
  return out;
}
static void hide(u8 *work, u8 *secret, size_t at, const void *value, size_t n) { memcpy(work + at, value, n), memset(secret + at, 1, n); }
/* Whether the values that depend on course alone are yet to be made. */
static int fresh(op *o, const u8 *course) {
  static op *last;
  static u8 seen[32];
  if (o == last && !memcmp(seen, course, 32)) return 0;
  return last = o, memcpy(seen, course, 32), 1;
}

/* A precomputed key lies in the output, from KEY on. Its public part is written once, and its secret parts before each timed call. */
enum { KEY = 8192 };
static _Alignas(64) u8 made[sizeof(fastpq_mldsa87_signer)];
static void *key_at(u8 *out, size_t bytes) {
  if (!out[KEY + 3]) memcpy(out + KEY, made, bytes);
  return out + KEY;
}

#ifdef FASTPQ_TAINT
static struct { u8 bytes[1 << 15]; size_t at, attempts, check, refused[16]; enum { OFF, RECORD, REPLAY } mode, next; int starve; } tape;
#ifdef WITHHOLD
static const char *kind(size_t n);
static u8 withheld[sizeof tape.bytes]; /* by place on the tape */
static op *recorded;
#endif
static void play(void) { tape.at = 0, tape.mode = tape.next; }
static int stop(int ok) { return tape.mode = OFF, !ok; }
static void record(op *o, const u8 *work) {
  static _Alignas(64) u8 out[KEY + sizeof made];
  memset(out, 0, sizeof out), memset(tape.refused, 0, sizeof tape.refused);
  tape.next = RECORD, tape.attempts = tape.check = 0;
#ifdef WITHHOLD
  recorded = o, kind(0);
#endif
  o->run(o, out, work);
  tape.next = REPLAY;
}
void fastpq_made_public(const void *p, size_t n) {
#ifdef WITHHOLD
  if (n > 512) ct_public((void *)p, n);
#endif
  if (tape.mode == OFF || n > 512 || tape.at + n > sizeof tape.bytes) return; /* z, which is only copied, keeps its value */
#ifdef WITHHOLD /* the recorded value, by arithmetic that keeps the taint */
  if (tape.mode == RECORD) withheld[tape.at] = !strcmp(option, kind(n));
  for (size_t i = 0; tape.mode == REPLAY && withheld[tape.at] && i < n; i++) {
    u8 v = ((u8 *)p)[i], w = v;
    __asm__("" : "+r"(w));
    ((u8 *)p)[i] = tape.bytes[tape.at + i] + v - w;
  }
  if (tape.mode == REPLAY && withheld[tape.at]) return (void)(tape.at += n);
#endif
  if (tape.mode == REPLAY) memcpy((void *)p, tape.bytes + tape.at, n);
  else {
    memcpy(tape.bytes + tape.at, p, n);
    if (n == 136) tape.attempts++, tape.check = 0;
    if (n == 8 && tape.attempts) tape.refused[tape.check++] += *(const size_t *)p != 0;
  }
  tape.at += n;
}

/* The samplers of s1 and s2 may reveal which candidates they refuse. Their input is changed so that these are the recorded ones. */
static size_t held(dsa_eta_f *sample, unsigned bound, int8_t *s, const u8 *bytes, size_t count) {
  _Alignas(64) u8 own[256] = {0};
  u8 *refused = tape.bytes + tape.at;
  if (tape.mode == OFF) return sample(s, bytes, count);
#ifdef WITHHOLD
  if (!strcmp(option, "refusals")) return sample(s, bytes, count);
#endif
  tape.at += 144;
  for (int i = 0; tape.mode == RECORD && i < 144; i++)
    refused[i] = i < tape.starve ? 255 : (bytes[i] % 16 >= bound) * 15 + (bytes[i] / 16 >= bound) * 240;
  tape.starve -= tape.starve < 136 ? tape.starve : 136;
  for (int i = 0; i < 144; i++) {
    u8 low = bytes[i] & 15, high = bytes[i] >> 4, over_low = (u8)(low + 16 - bound) >> 4, over_high = (u8)(high + 16 - bound) >> 4;
    u8 over = (u8)(-over_low & 15) | (u8)(-over_high & 240);
    own[i] = ((bytes[i] | ~over) & refused[i]) | ((bytes[i] - (over & 17 * (16 - bound))) & ~refused[i]);
  }
  count = sample(s, own, count);
  fastpq_edge_wipe_portable(own, sizeof own);
  return count;
}
#define HELD(t)                                                                                                       \
  DSA_DECLARE(t)                                                                                                      \
  size_t held_eta2_##t(int8_t *s, const u8 *b, size_t n) { return held(fastpq_dsa_eta2_##t, 15, s, b, n); }          \
  size_t held_eta4_##t(int8_t *s, const u8 *b, size_t n) { return held(fastpq_dsa_eta4_##t, 9, s, b, n); }
HELD(portable)
#ifdef FASTPQ_X86
HELD(avx2) HELD(avx512)
#else
HELD(neon)
#endif
#endif

/* ML-KEM */
typedef struct {
  size_t k, ek, dk, ct;
  void (*keygen)(unsigned, u8 *, u8 *, const u8 *), (*keygen_prepared)(unsigned, u8 *, void *, const u8 *);
  int (*encaps)(unsigned, u8 *, u8 *, const u8 *, const u8 *), (*decaps)(unsigned, u8 *, const u8 *, const u8 *);
  int (*prepare_ek)(unsigned, void *, const u8 *), (*prepare_dk)(unsigned, void *, const u8 *);
  int (*encaps_prepared)(u8 *, u8 *, const void *, const u8 *), (*decaps_prepared)(u8 *, const u8 *, const void *);
} kem;
#define KEM(N, K)                                                                                                     \
  static const kem kem##N = {K, FASTPQ_MLKEM##N##_EK, FASTPQ_MLKEM##N##_DK, FASTPQ_MLKEM##N##_CT, fastpq_mlkem##N##_keygen,              \
    (void *)fastpq_mlkem##N##_keygen_prepared, fastpq_mlkem##N##_encaps, fastpq_mlkem##N##_decaps, (void *)fastpq_mlkem##N##_prepare_ek, \
    (void *)fastpq_mlkem##N##_prepare_dk, (void *)fastpq_mlkem##N##_encaps_prepared, (void *)fastpq_mlkem##N##_decaps_prepared};
KEM(512, 2) KEM(768, 3) KEM(1024, 4)
#define OPEN(K) (64 + 576 * (K) * ((K) + 1)) /* the public part of a precomputed key; z and s follow */
#define HIDDEN(K) (64 + 1024 * (K))

/* ML-DSA */
typedef struct {
  size_t k, l, eta, tilde, bits, omega, pk, sk, sig, key;
  int32_t beta, gamma2;
  int (*keygen)(unsigned, u8 *, u8 *, const u8 *), (*keygen_prepared)(unsigned, u8 *, void *, const u8 *), (*prepare_sk)(unsigned, void *, const u8 *);
  int (*sign)(unsigned, u8 *, const u8 *, const u8 *, size_t, const u8 *, size_t, const u8 *), (*sign_mu)(unsigned, u8 *, const u8 *, const u8 *, const u8 *);
  int (*sign_prepared)(u8 *, const void *, const u8 *, size_t, const u8 *, size_t, const u8 *), (*sign_prepared_mu)(u8 *, const void *, const u8 *, const u8 *);
  dsa_mask_ntt_f *mask_ntt;
  dsa_commit_row_f *commit_row;
} dsa;
#define DSA_SET(N, K, L, ETA, TILDE, LOG, OMEGA, BETA, PARTS)                                                         \
  static const dsa dsa##N = {K, L, ETA, TILDE, LOG + 1, OMEGA, FASTPQ_MLDSA##N##_PK, FASTPQ_MLDSA##N##_SK, FASTPQ_MLDSA##N##_SIG,       \
    sizeof(fastpq_mldsa##N##_signer), BETA, (DSA_Q - 1) / PARTS, fastpq_mldsa##N##_keygen, (void *)fastpq_mldsa##N##_keygen_prepared,   \
    (void *)fastpq_mldsa##N##_prepare_sk, fastpq_mldsa##N##_sign, fastpq_mldsa##N##_sign_mu, (void *)fastpq_mldsa##N##_sign_prepared,   \
    (void *)fastpq_mldsa##N##_sign_prepared_mu, fastpq_dsa_mask_ntt##LOG##_portable, fastpq_dsa_commit_row##N##_portable};
DSA_SET(44, 4, 4, 2, 32, 17, 80, 78, 88) DSA_SET(65, 6, 5, 4, 48, 19, 55, 196, 32) DSA_SET(87, 8, 7, 2, 64, 19, 75, 120, 32)
#define MATRIX(K, L) (128 + (K) * (1024 * (L) + 64)) /* in a precomputed key s1, s2 and t0 begin here, and K is at 32 */
#define WINDOWS(K, L) (832 * ((K) + (L)) + 1600 * (K))

/* A private key as a signer reads it. It need not belong to a public key: no step of signing relates t0 to A s1 + s2. */
typedef struct { u8 rho[32], key[32], tr[64], rnd[32], mu[64]; int8_t s[256 * 15]; int16_t t0[256 * 8]; } parts;
static void encode(const dsa *d, u8 *sk, const parts *p) {
  memcpy(sk, p->rho, 128);
  pack(pack(sk + 128, d->eta, -1, p->s, 1, 256 * (d->l + d->k), d->eta == 2 ? 3 : 4), 4096, -1, p->t0, 2, 256 * d->k, 13);
}
static void any(const dsa *d, parts *p, const u8 *seed, uint32_t number, int margin) { /* s1, s2 and t0 */
  uint16_t r[256 * 23];
  draw((u8 *)r, sizeof r, seed, number);
  for (int i = 0; i < 256 * 15; i++) p->s[i] = (int8_t)(r[i] % (2 * d->eta + 1) - d->eta);
  for (int i = 0; i < 256 * 8; i++) p->t0[i] = (int16_t)(r[256 * 15 + i] % (8192 - 2 * margin) - 4095 + margin);
}
/* work: rnd, mu (or 8 bytes of context and 50 of message), then sk or, with o->len, K, s1, s2 and t0 of the precomputed key */
static void lay(op *o, u8 *work, u8 *secret, const parts *p) {
  const dsa *d = o->arg;
  u8 sk[FASTPQ_MLDSA87_SK];
  encode(d, sk, p);
  hide(work, secret, 0, p->rnd, 96);
  memset(secret + 32, 0, !strcmp(option, "public-message") ? 64 : strstr(o->inputs, "Message") ? 8 : 0);
  if (!o->len) {
    hide(work, secret, 128, sk, d->sk);
    memset(secret + 128, 0, 32), memset(secret + 128 + 64, 0, 64);
    return;
  }
  if (!d->prepare_sk(cpu, made, sk)) abort();
  hide(work, secret, 96, made + 32, 32), hide(work, secret, 128, made + MATRIX(d->k, d->l), WINDOWS(d->k, d->l));
  memset(made + 32, 0, 32), memset(made + MATRIX(d->k, d->l), 0, WINDOWS(d->k, d->l));
}
static void *signer(const dsa *d, u8 *out, const u8 *work) {
  u8 *key = key_at(out, d->key);
  memcpy(key + 32, work + 96, 32), memcpy(key + MATRIX(d->k, d->l), work + 128, WINDOWS(d->k, d->l));
  return key;
}
/* K, s1, s2, t0, course */
PREPARE(make_sk) {
  const dsa *d = o->arg;
  parts p = {0};
  size_t n = 256 * (d->l + d->k);
  draw(p.rho, 224, in + 32 + n + 512 * d->k, 0);
  memcpy(p.key, in, 32), memcpy(p.s, in + 32, n), memcpy(p.t0, in + 32 + n, 512 * d->k);
  lay(o, work, secret, &p);
#ifdef FASTPQ_TAINT
  record(o, work);
#endif
}

#ifdef WITHHOLD
/* What the next mark, of n bytes, is on; 0 begins a call. */
static const char *kind(size_t n) {
  static size_t rows;
  const dsa *d = recorded->arg;
  int keygen = !strncmp(recorded->name, "keygen", 6);
  rows = n ? rows + (n >= 320) : 0;
  return n >= 320 ? "row" : n == 136 ? "ball" : n > 64 ? "hints" : n > 8 ? (keygen ? "rho" : "tilde") : keygen && rows < d->k ? "count" : !tape.attempts ? "range"
         : tape.check < d->l ? "z" : tape.check < d->l + d->k ? "r0" : "omega";
}
#endif

#ifdef FASTPQ_TAINT
/* The seed, course. The first o->len bytes of the first entry of s1 are refused. */
PREPARE(make_seed) {
  size_t n = strstr(o->inputs, "Z:") ? 64 : 32;
  if (fresh(o, in + n)) draw(work, n, in + n, 0), tape.starve = o->len, record(o, work);
  hide(work, secret, 0, in, n);
}
RUN(kem_keygen) { const kem *k = o->arg; return play(), k->keygen(cpu, out, out + k->ek, work), stop(1); }
RUN(kem_keygen_prepared) { const kem *k = o->arg; return play(), k->keygen_prepared(cpu, out, out + KEY, work), stop(1); }
RUN(dsa_keygen) { const dsa *d = o->arg; return play(), stop(d->keygen(cpu, out, out + d->pk, work)); }
RUN(dsa_keygen_prepared) { const dsa *d = o->arg; return play(), stop(d->keygen_prepared(cpu, out, out + KEY, work)); }
RUN(prepare_sk) { const dsa *d = o->arg; return play(), stop(d->prepare_sk(cpu, out + KEY, work + 128)); }

/* rnd, mu or context and message, then as make_sk. The course has one attempt or, for sign_refusals, four: one is refused for z,
 * one for the low part and one for its hints, which a t0 with many large entries makes likely. */
PREPARE(make_sign) {
  const dsa *d = o->arg;
  parts p = {0};
  size_t n = 256 * (d->l + d->k), text = strstr(o->inputs, "Message") ? 58 : 64;
  const u8 *course = in + 64 + text + n + 512 * d->k;
  int refusals = !strcmp(o->name, "sign_refusals");
  draw(p.rho, 224, course, 0);
  for (uint32_t i = fresh(o, course); i; i++) {
    size_t z = 0, low = 0;
    any(d, &p, course, i, 0), draw(p.rnd, 32, course, ~i);
    for (size_t j = 0; refusals && j < 256 * d->k; j += 2) p.t0[j] = p.t0[j] < 0 ? -4095 : 4096;
    lay(o, work, secret, &p), record(o, work);
    for (size_t j = 0; j < d->l + d->k; j++) *(j < d->l ? &z : &low) += tape.refused[j];
    if (refusals ? tape.attempts == 4 && z == 1 && low == 1 : tape.attempts == 1) break;
  }
  memcpy(p.rnd, in, 32 + text), in += 32 + text;
  memcpy(p.key, in, 32), memcpy(p.s, in + 32, n), memcpy(p.t0, in + 32 + n, 512 * d->k);
  lay(o, work, secret, &p);
}
RUN(sign) { const dsa *d = o->arg; return play(), stop(d->sign(cpu, out, work + 128, work + 40, 50, work + 32, 8, work)); }
RUN(sign_mu) { const dsa *d = o->arg; return play(), stop(d->sign_mu(cpu, out, work + 128, work + 32, work)); }
RUN(sign_prepared) {
  const dsa *d = o->arg;
  void *key = signer(d, out, work);
  return play(), ct_mark(), stop(d->sign_prepared(out, key, work + 40, 50, work + 32, 8, work));
}
RUN(sign_prepared_mu) {
  const dsa *d = o->arg;
  void *key = signer(d, out, work);
  return play(), ct_mark(), stop(d->sign_prepared_mu(out, key, work + 32, work));
}

#define SEED(set, name, inputs, out, run, arg, len) {set, name, inputs ",course=32", out, 0, 64, make_seed, run, arg, len},
#define KEM_OPS(N, K, S)                                                                                              \
  SEED("mlkem" #N, "keygen", "D:32,Z:32", KEY, kem_keygen, &kem##N, 0)                                                \
  SEED("mlkem" #N, "keygen_prepared", "D:32,Z:32", KEY + OPEN(K) + HIDDEN(K), kem_keygen_prepared, &kem##N, 0)
#define SIGN(N, K, L, name, text, secrets, run, prepared)                                                             \
  {"mldsa" #N, name, "Rnd:32," text "," secrets, KEY + prepared * sizeof(fastpq_mldsa##N##_signer), 0, 128 + WINDOWS(K, L), make_sign, run, &dsa##N, prepared},
#define DSA_OPS(N, K, L, secrets, s)                                                                                  \
  SEED("mldsa" #N, "keygen", "Xi:32", KEY, dsa_keygen, &dsa##N, 0)                                                    \
  SEED("mldsa" #N, "keygen_more_blocks", "Xi:32", KEY, dsa_keygen, &dsa##N, N == 65 ? 136 : 340)                      \
  SEED("mldsa" #N, "keygen_prepared", "Xi:32", KEY + sizeof(fastpq_mldsa##N##_signer), dsa_keygen_prepared, &dsa##N, 0) \
  SIGN(N, K, L, "sign", "context:8,Message:50", secrets, sign, 0) SIGN(N, K, L, "sign_mu", "Mu:64", secrets, sign_mu, 0) \
  SIGN(N, K, L, "sign_prepared", "context:8,Message:50", secrets, sign_prepared, 1)                                   \
  SIGN(N, K, L, "sign_prepared_mu", "Mu:64", secrets, sign_prepared_mu, 1) SIGN(N, K, L, "sign_refusals", "Mu:64", secrets, sign_prepared_mu, 1)
#define HASH_OPS
#define BUILD "marked"

#else
static u8 ek[FASTPQ_MLKEM1024_EK], dk[FASTPQ_MLKEM1024_DK];
static void kem_key(op *o, const u8 *course) {
  u8 seed[64];
  if (fresh(o, course)) draw(seed, 64, course, 0), ((const kem *)o->arg)->keygen(cpu, ek, dk, seed);
}
/* m, course */
PREPARE(make_encaps) {
  const kem *k = o->arg;
  kem_key(o, in + 32), k->prepare_ek(cpu, made, ek);
  hide(work, secret, 0, in, 32), memcpy(work + 64, ek, k->ek);
}
RUN(encaps) { const kem *k = o->arg; return !k->encaps(cpu, out + 32, out, work + 64, work); }
RUN(encaps_prepared) {
  const kem *k = o->arg;
  void *key = key_at(out, OPEN(k->k));
  return ct_mark(), !k->encaps_prepared(out + 32, out, key, work);
}
/* The case, s, z, m, course. One encapsulation key; in case 0 s is the one given, so that the ciphertext is refused, and in the
 * others that of the key. work: ct, then dk or, with o->len, z and s of the precomputed key. */
enum { CT = 1600 };
PREPARE(make_decaps) {
  const kem *k = o->arg;
  const u8 *z = in + 1 + 512 * k->k;
  u8 own[sizeof dk], key[32];
  kem_key(o, z + 64);
  memcpy(own, dk, k->dk), memcpy(own + k->dk - 32, z, 32);
  if (in[0] == 0) pack(own, 0, 1, in + 1, 2, 256 * k->k, 12);
  k->encaps(cpu, work, key, ek, z + 32);
  work[0] ^= in[0] == 2, work[k->ct - 1] ^= (in[0] == 3) << 7;
  if (in[0] == 4) draw(work, k->ct, z + 32, 0);
  if (o->len) k->prepare_dk(cpu, made, own), hide(work, secret, CT, made + OPEN(k->k), HIDDEN(k->k));
  else hide(work, secret, CT, own, k->dk), memset(secret + CT + 384 * k->k, 0, k->ek + 32);
}
RUN(decaps) { const kem *k = o->arg; return !k->decaps(cpu, out, work, work + CT); }
RUN(prepare_dk) { const kem *k = o->arg; return !k->prepare_dk(cpu, out + KEY, work + CT); }
RUN(decaps_prepared) {
  const kem *k = o->arg;
  u8 *key = key_at(out, OPEN(k->k));
  memcpy(key + OPEN(k->k), work + CT, HIDDEN(k->k));
  return ct_mark(), !k->decaps_prepared(out, work, key);
}

/* The message comes in two pieces. */
RUN(hash) {
  fastpq_sha3 *h = (void *)(out + 512);
  ((void (*)(unsigned, fastpq_sha3 *))o->arg)(cpu, h);
  fastpq_sha3_absorb(h, work, 5), fastpq_sha3_absorb(h, work + 5, 495);
  return fastpq_sha3_squeeze(h, out, o->len), 0;
}
RUN(pieces) { /* more output, 1 to 20 bytes at a time */
  hash(o, out, work);
  for (size_t n = 1, at = o->len; n <= 20; at += n++) fastpq_sha3_squeeze((void *)(out + 512), out + at, n);
  return 0;
}

RUN(prepare_sk) { const dsa *d = o->arg; return !d->prepare_sk(cpu, out + KEY, work + 128); }
RUN(sign) {
  const dsa *d = o->arg;
  void *key = signer(d, out, work);
  return ct_mark(), !d->sign_prepared_mu(out, key, work + 32, work);
}
RUN(sign_encoded) { const dsa *d = o->arg; return !d->sign_mu(cpu, out, work + 128, work + 32, work); }
/* Signs; returns whether the first attempt was accepted, for s1 = 0, where z is the mask. */
static int first(const dsa *d, u8 *sig, const parts *p) {
  u8 sk[FASTPQ_MLDSA87_SK], seed[66] = {0}, mask[64];
  fastpq_sha3 h;
  encode(d, sk, p), d->sign_mu(cpu, sig, sk, p->mu, p->rnd);
  fastpq_shake256_init(0, &h), fastpq_sha3_absorb(&h, p->key, 32), fastpq_sha3_absorb(&h, p->rnd, 96), fastpq_sha3_squeeze(&h, seed, 64);
  fastpq_shake256_init(0, &h), fastpq_sha3_absorb(&h, seed, 66), fastpq_sha3_squeeze(&h, mask, 64);
  return !memcmp(mask, sig + d->tilde, 64);
}
/* Whether this mask passes both checks for every s1 and s2 in range: y and the low part of A y are another beta away from their bounds. */
static int roomy(const dsa *d, const u8 *y, const parts *p) {
  static _Alignas(64) u8 scratch[DSA_SCRATCH], w1[256], sk[FASTPQ_MLDSA87_SK];
  dsa_hat hat[7];
  dsa_low low;
  int32_t gamma1 = 1 << (d->bits - 1), room = 1;
  for (size_t i = 0; i < 256 * d->l; i++) {
    const u8 *b = y + i * d->bits / 8;
    room &= abs(gamma1 - (int32_t)((b[0] | b[1] << 8 | b[2] << 16) >> i * d->bits % 8 & (2 * gamma1 - 1))) < gamma1 - 2 * d->beta;
  }
  encode(d, sk, p), d->prepare_sk(0, made, sk);
  for (size_t j = 0; j < d->l; j++) d->mask_ntt(hat + j, y + 32 * d->bits * j, scratch);
  for (size_t i = 0; i < d->k; i++) {
    d->commit_row(w1, &low, (void *)(made + MATRIX(i, d->l)), hat, scratch);
    for (int j = 0; j < 256; j++) room &= abs(low.c[j]) < d->gamma2 - 2 * d->beta;
  }
  return room;
}
/* Inputs chosen so that the first attempt is accepted. rho, K, mu and, but for sign_challenge, rnd and hence the mask and the challenge are fixed.
 *   sign_s          s1, s2, course: t0 - s2 is fixed, and with it the hints; sign_s_encoded is the same with an encoded key
 *   sign_hints      a seed, course: s1, s2 and t0 are random, and the hints are as many, at other places
 *   sign_challenge  rnd, course: s1 = 0 and t0 = 0, so that there are no hints */
PREPARE(make_chosen) {
  static parts base;
  static u8 wanted[FASTPQ_MLDSA87_SIG];
  const dsa *d = o->arg;
  u8 sig[sizeof wanted];
  size_t n = 256 * (d->l + d->k), s = !strncmp(o->name, "sign_s", 6), hints = d->sig - d->omega - d->k;
  const u8 *course = in + (s ? n : 32);
  if (fresh(o, course)) {
    draw(base.rho, 224, course, 0);
    for (uint32_t i = 1;; i++) {
      any(d, &base, course, i, d->eta), memset(base.s, 0, n), draw(base.rnd, 32, course, ~i);
      if (first(d, wanted, &base) && roomy(d, wanted + d->tilde, &base)) break;
    }
  }
  parts p = base;
  for (uint32_t i = 0;; i++) {
    if (s) {
      memcpy(p.s, in, n);
      for (size_t j = 0; j < 256 * d->k; j++) p.t0[j] += p.s[256 * d->l + j];
      first(d, sig, &p);
      if (memcmp(sig, wanted, d->tilde) || memcmp(sig + hints, wanted + hints, d->sig - hints)) abort();
      break;
    } else if (!strcmp(o->name, "sign_hints")) {
      any(d, &p, in, i, 0), first(d, sig, &p);
      if (!memcmp(sig, wanted, d->tilde) && sig[d->sig - 1] == wanted[d->sig - 1]) break;
    } else {
      any(d, &p, course, 0, 0), memset(p.s, 0, 256 * d->l), memset(p.t0, 0, sizeof p.t0), draw(p.rnd, 32, in, i);
      if (first(d, sig, &p)) break;
    }
  }
  lay(o, work, secret, &p);
}

#define DECAPS(N, K, name, cases, S, out, run, prepared)                                                              \
  {"mlkem" #N, name, "Case:" cases ",S:" S ",Z:32,m:32,course=32", out, 0, CT + HIDDEN(K), make_decaps, run, &kem##N, prepared},
#define CASES "refused|valid|first-byte|last-byte|random-bytes"
#define KEM_OPS(N, K, S)                                                                                              \
  {"mlkem" #N, "encaps", "M:32,course=32", CT, 0, 64 + CT, make_encaps, encaps, &kem##N, 0},                          \
  {"mlkem" #N, "encaps_prepared", "M:32,course=32", KEY + OPEN(K), 0, 64 + CT, make_encaps, encaps_prepared, &kem##N, 0}, \
  DECAPS(N, K, "decaps", CASES, S, 32, decaps, 0) DECAPS(N, K, "prepare_dk", "refused|valid", S, KEY + OPEN(K) + HIDDEN(K), prepare_dk, 0) \
  DECAPS(N, K, "decaps_prepared", CASES, S, KEY + OPEN(K) + HIDDEN(K), decaps_prepared, 1)
#define CHOSEN(N, K, L, name, inputs, run, prepared)                                                                  \
  {"mldsa" #N, name, inputs ",course=32", KEY + prepared * sizeof(fastpq_mldsa##N##_signer), 0, 128 + WINDOWS(K, L), make_chosen, run, &dsa##N, prepared},
#define DSA_OPS(N, K, L, secrets, s)                                                                                  \
  CHOSEN(N, K, L, "sign_s", s, sign, 1) CHOSEN(N, K, L, "sign_s_encoded", s, sign_encoded, 0)                         \
  CHOSEN(N, K, L, "sign_hints", "Seed:32", sign, 1) CHOSEN(N, K, L, "sign_challenge", "Seed:32", sign, 1)
#define HASH(f, n) {"sha3", #f, "M:500", 768, 0, 0, 0, hash, (void *)fastpq_##f##_init, n},
#define HASH_OPS HASH(sha3_224, 28) HASH(sha3_256, 32) HASH(sha3_384, 48) HASH(sha3_512, 64) HASH(shake128, 300) HASH(shake256, 300) \
  {"sha3", "pieces", "M:500", 768, 0, 0, 0, pieces, (void *)fastpq_shake256_init, 32},
#define BUILD "plain"
#endif

#define DSA_ALL(N, K, L, S1, S2, T0)                                                                                  \
  {"mldsa" #N, "prepare_sk", "K:32,S1:" S1 ",S2:" S2 ",T0:" T0 ",course=32", KEY + sizeof(fastpq_mldsa##N##_signer), 0,               \
   128 + FASTPQ_MLDSA##N##_SK, make_sk, prepare_sk, &dsa##N, 0},                                                      \
  DSA_OPS(N, K, L, "K:32,S1:" S1 ",S2:" S2 ",T0:" T0 ",course=32", "S1:" S1 ",S2:" S2)
static const struct ct_op ops[] = {
    HASH_OPS KEM_OPS(512, 2, "1024") KEM_OPS(768, 3, "1536") KEM_OPS(1024, 4, "2048")
    DSA_ALL(44, 4, 4, "1024", "1024", "2048") DSA_ALL(65, 6, 5, "1280", "1536", "3072") DSA_ALL(87, 8, 7, "1792", "2048", "4096")};

const struct ct_lib *ct_open(const char *arg) {
  static const char *const names[] = {"portable", "avx2", "avx512y", "avx512", "neon", "sha3", "apple", "zen", "v2"};
  static char name[48];
  static struct ct_lib lib = {CT_ABI, name, sizeof ops / sizeof *ops, ops};
  cpu = fastpq_cpu();
  if (*arg) cpu = (cpu & ~255u) | (unsigned)atoi(arg);
  if ((cpu & 255) > FASTPQ_V2) return 0;
  if (strchr(arg, '+')) snprintf(option, sizeof option, "%s", strchr(arg, '+') + 1);
  snprintf(name, sizeof name, BUILD "-%s%s%s", names[cpu & 255], *option ? "+" : "", option);
  return &lib;
}
