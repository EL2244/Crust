/* Adapter for ../../code/small.  The argument chooses the bits passed to fastp_init: auto (as detected), noroutines, nopairs (no routines either) or portable.
 * The nonce is SHAKE256 of key, digest and random bytes. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include "../adapter.h"
#include "fastp.h"
#include "shake256.h"
typedef uint8_t u8;
#define A __attribute__((aligned(64)))
static fastp_curve c[2] A; static fastp_work m[1] A; static fastp_key key[2] A;
static void wipe(void *p, size_t n) { memset(p, 0, n); __asm__ volatile("" ::"r"(p) : "memory"); }
struct state { int w; size_t len; const struct bench_input *in; u8 (*sig)[132]; u8 a[66], b[132], seed[32]; int ha, hb, pt, status; };
static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n) {
  struct state *s = calloc(1, sizeof *s);
  s->w = in->len == 66, s->len = in->len, s->in = in;
  if (!strcmp(op->name, "verify_prepared")) {
    s->sig = calloc(n, 132);
    for (size_t i = 0; i < n; i++) fastp_sign(c + s->w, m, s->sig[i], in[0].d, in[i].k, in[i].digest, in->digest_len);
    fastp_prepare_key(c + s->w, m, key + s->w, in[0].Q + 1);
  }
  return s;
}
static void release(void *p) { struct state *s = p; free(s->sig), free(s); }
static size_t result(void *p, size_t j, u8 *out) {
  struct state *s = p; size_t n = 0, L = s->len; (void)j;
  if (s->ha) memcpy(out, s->a, L), n += L;
  if (s->pt) out[n++] = 4;
  if (s->hb) memcpy(out + n, s->b, 2 * L), n += 2 * L;
  if (!n) out[n++] = !s->status;
  return n;
}
static int fill(u8 *p, size_t n) {
#ifdef __APPLE__
  return arc4random_buf(p, n), 0;
#else
  return getrandom(p, n, 0) != (ssize_t)n;
#endif
}
static int draw(struct state *s, u8 *k) {
  if (fill(k, s->len)) return 1;
  if (s->w) k[0] &= 1;
  return 0;
}
static int nonce(struct state *s, u8 *k, size_t i) {
  shake256 h; if (draw(s, k)) return 1;
  shake256_init(&h); shake256_absorb(&h, s->in[i].d, s->len), shake256_absorb(&h, s->in[i].digest, s->in->digest_len);
  shake256_absorb(&h, k, 32), shake256_finish(&h), shake256_squeeze(&h, k, s->len);
  if (s->w) k[0] &= 1;
  wipe(&h, sizeof h); return 0;
}
#define RUN(name, A, B, P, ...) static int name(void *p, size_t i) { struct state *s = p; const struct bench_input *x = s->in + i; u8 k[66]; s->ha = A, s->hb = B, s->pt = P; int f = ((void)x, __VA_ARGS__); wipe(k, 66); return f; }
RUN(ecdh, 1, 0, 0, fill(s->seed, 32) || fastp_ecdh(c + s->w, m, s->a, x->k, x->P + 1, s->seed))
RUN(sign, 0, 1, 0, nonce(s, k, i) || fastp_sign(c + s->w, m, s->b, x->d, k, x->digest, x->digest_len))
RUN(verify, 0, 0, 0, s->status = fastp_verify(c + s->w, m, x->Q + 1, x->digest, x->digest_len, x->sig), 0)
RUN(keygen, 1, 1, 1, draw(s, s->a) || fastp_public_key(c + s->w, m, s->b, s->a))
RUN(verify_prepared, 0, 0, 0, s->status = fastp_verify_prepared(c + s->w, m, key + s->w, x->digest, x->digest_len, s->sig[i]), 0)
#define OP(c, n) {c, #n, "", "", 1, 1, prepare, n, result, release, 0}
#define OPS(c) OP(c, keygen), OP(c, ecdh), OP(c, sign), OP(c, verify), OP(c, verify_prepared)
const struct bench_lib *bench_open(const char *arg) {
  static const struct bench_op ops[] = {OPS("P-384"), OPS("P-521")};
  static char name[64], info[64];
  static const struct bench_lib lib = {BENCH_ABI, name, info, 10, ops};
  unsigned cpu = fastp_cpu(), want = cpu;
  if (!strcmp(arg, "noroutines")) want &= ~FASTP_TUNED;
  else if (!strcmp(arg, "nopairs")) want &= cpu & FASTP_PAIRS ? ~(FASTP_PAIRS | FASTP_TUNED) : ~0u;
  else if (!strcmp(arg, "portable")) want &= FASTP_DIT | FASTP_SB;
  if (want == cpu && strcmp(arg, "auto")) return 0;
  snprintf(name, sizeof name, "small-%s", arg), snprintf(info, sizeof info, "cpu %u of %u", want, cpu);
  return fastp_init(c, m, 384, want) || fastp_init(c + 1, m, 521, want) ? 0 : &lib;
}
