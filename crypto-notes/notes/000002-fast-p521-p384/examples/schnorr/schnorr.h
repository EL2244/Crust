/* The signature of SPEC.md on the calls of fastp.h. Functions return 0 on success and 1 on failure; then keys and
 * signatures are all zeros. With L = 66 for the size of the curve, a seed has L bytes, a public key L + 1
 * and a signature 2L + 1. The hash and the arithmetic modulo n are compiled C, on secrets too (README.md). */
#include "fastp.h"
#include "order.h"
#include "shake256.h"

#ifndef SCHNORR_BATCH_FROM
#define SCHNORR_BATCH_FROM 3 /* shorter lists are verified one by one (README.md) */
#endif

typedef struct { fastp_curve curve; fastp_extra extra; int size; } schnorr; /* only read after init */
typedef struct { uint8_t a[66], prefix[66], pk[67]; } schnorr_key;
/* The memory of a batch: this, and behind it SCHNORR_BYTES for each signature. */
typedef struct { fastp_room room; } schnorr_room;
enum { SCHNORR_BYTES = 6 * 66 + 16 };

static int schnorr_init(schnorr *s, fastp_work *w, unsigned cpu) {
  s->size = 66;
  return fastp_init(&s->curve, w, 521, cpu) || fastp_extend(&s->curve, &s->extra);
}

/* Clearing is a best effort, for optimised builds: work on secrets has its frames below the function that the caller
 * sees, which then clears that stack and the scratch registers. The calls of fastp.h clear their own. */
static void schnorr_wipe(void *p, size_t n) {
  memset(p, 0, n);
  __asm__ volatile("" : : "r"(p) : "memory");
}
#if __has_attribute(zero_call_used_regs)
__attribute__((zero_call_used_regs("all")))
#endif
__attribute__((noinline)) static void schnorr_wipe_below(void) {
  uint8_t below[4032];
  schnorr_wipe(below, sizeof below);
}

/* schnorr_keep clears an output if status is 1. */
static void schnorr_keep(void *out, size_t n, int status) {
  for (size_t i = 0; i < n; i++) ((uint8_t *)out)[i] &= (uint8_t)(status - 1);
}

/* schnorr_head writes what every hashed string begins with, and returns its length, at most 285. */
static size_t schnorr_head(uint8_t *to, uint8_t role, const uint8_t *ctx, uint8_t ctx_len) {
  memcpy(to, "\x1b" "FASTP-SCHNORR-P521-SHAKE256", 28);
  to[28] = role, to[29] = ctx_len;
  for (int i = 0; i < ctx_len; i++) to[30 + i] = ctx[i];
  return 30 + (size_t)ctx_len;
}

static void schnorr_hash(shake256 *h, uint8_t role, const uint8_t *ctx, uint8_t ctx_len) {
  uint8_t head[285];
  shake256_init(h);
  shake256_absorb(h, head, schnorr_head(head, role, ctx, ctx_len));
}

/* schnorr_nonzero puts 1 in place of 0. */
static void schnorr_nonzero(const schnorr *s, uint8_t *k) {
  uint64_t any = 0;
  for (int i = 0; i < s->size; i++) any |= k[i];
  k[s->size - 1] |= (uint8_t)((any - 1) >> 63);
}

/* schnorr_secret squeezes a nonzero scalar k and writes enc([k]G). */
static int schnorr_secret(const schnorr *s, fastp_work *w, uint8_t *k, uint8_t *point, shake256 *h) {
  uint8_t wide[98], xy[132] = {0};
  shake256_finish(h);
  shake256_squeeze(h, wide, (size_t)s->size + 32);
  order_reduce(k, wide);
  schnorr_nonzero(s, k);
  int status = fastp_public_key(&s->curve, w, xy, k);
  point[0] = 2 | (xy[2 * s->size - 1] & 1);
  memcpy(point + 1, xy, (size_t)s->size);
  return status;
}

static void schnorr_challenge(const schnorr *s, uint8_t *c, const uint8_t *R, const uint8_t *pk, const uint8_t *ctx,
    uint8_t ctx_len, const uint8_t *msg, size_t len) {
  shake256 h;
  uint8_t wide[98];
  schnorr_hash(&h, 2, ctx, ctx_len);
  shake256_absorb(&h, R, (size_t)s->size + 1);
  shake256_absorb(&h, pk, (size_t)s->size + 1);
  shake256_absorb(&h, msg, len);
  shake256_finish(&h);
  shake256_squeeze(&h, wide, (size_t)s->size + 32);
  order_reduce(c, wide);
}

__attribute__((noinline)) static int schnorr_expand(const schnorr *s, fastp_work *w, schnorr_key *key, const uint8_t *seed) {
  shake256 h;
  schnorr_hash(&h, 0, 0, 0);
  shake256_absorb(&h, seed, (size_t)s->size);
  int status = schnorr_secret(s, w, key->a, key->pk, &h);
  shake256_squeeze(&h, key->prefix, (size_t)s->size);
  schnorr_keep(key, sizeof *key, status);
  return status;
}

static int schnorr_keygen(const schnorr *s, fastp_work *w, schnorr_key *key, const uint8_t *seed) {
  int status = schnorr_expand(s, w, key, seed);
  schnorr_wipe_below();
  return status;
}

__attribute__((noinline)) static int schnorr_respond(const schnorr *s, fastp_work *w, uint8_t *sig, const schnorr_key *key,
    const uint8_t *ctx, uint8_t ctx_len, const uint8_t *msg, size_t len) {
  shake256 h;
  uint8_t r[66], c[66], R[67];
  size_t L = (size_t)s->size;
  schnorr_hash(&h, 1, ctx, ctx_len);
  shake256_absorb(&h, key->prefix, L);
  shake256_absorb(&h, key->pk, L + 1);
  shake256_absorb(&h, msg, len);
  int status = schnorr_secret(s, w, r, R, &h);
  schnorr_challenge(s, c, R, key->pk, ctx, ctx_len, msg, len);
  order_multiply_add(sig + L + 1, r, c, key->a);
  memcpy(sig, R, L + 1);
  schnorr_keep(sig, 2 * L + 1, status); /* an s without its R would give the key away */
  return status;
}

/* key, ctx and msg are read twice and must not change meanwhile: one nonce under two challenges gives the key away. */
static int schnorr_sign(const schnorr *s, fastp_work *w, uint8_t *sig, const schnorr_key *key, const uint8_t *ctx,
    uint8_t ctx_len, const uint8_t *msg, size_t len) {
  int status = schnorr_respond(s, w, sig, key, ctx, ctx_len, msg, len);
  schnorr_wipe_below();
  return status;
}

static int schnorr_verify(const schnorr *s, fastp_work *w, const uint8_t *sig, const uint8_t *pk, const uint8_t *ctx,
    uint8_t ctx_len, const uint8_t *msg, size_t len) {
  uint8_t both[2 * 67], claim[6 * 66]; /* pk and R; A, R, s and c */
  size_t L = (size_t)s->size;
  memcpy(both, pk, L + 1), memcpy(both + L + 1, sig, L + 1), memcpy(claim + 4 * L, sig + L + 1, L);
  if (fastp_decompress(&s->curve, &s->extra, w, claim, both, 2)) return 1;
  schnorr_challenge(s, claim + 5 * L, both + L + 1, both, ctx, ctx_len, msg, len);
  return fastp_check_claim(&s->curve, &s->extra, w, claim);
}

/* schnorr_challenges writes the challenges of count claims from their pairs (pk, R). Short messages of one length are
 * hashed side by side where shake256.h can. */
static void schnorr_challenges(const schnorr *s, uint8_t *claims, const uint8_t *pairs, size_t count, const uint8_t *ctx,
    uint8_t ctx_len, const uint8_t *const *msgs, const size_t *lens) {
  size_t L = (size_t)s->size, i = 0;
#ifdef SHAKE256_TARGET
  enum { LANES = SHAKE256_LANES, SHORT = 256 };
  uint8_t text[LANES][285 + 2 * 67 + SHORT + SHAKE256_RATE], wide[LANES][98], *in[LANES], *out[LANES];
  for (size_t same; i + LANES <= count; i += LANES) {
    for (same = 0; same < LANES && lens[i + same] == lens[i];) same++;
    if (same < LANES || lens[i] > SHORT) break;
    size_t n = 0;
    for (size_t j = 0; j < LANES; j++) {
      const uint8_t *pair = pairs + 2 * (L + 1) * (i + j);
      n = schnorr_head(in[j] = text[j], 2, ctx, ctx_len), out[j] = wide[j];
      memcpy(in[j] + n, pair + L + 1, L + 1), memcpy(in[j] + n + L + 1, pair, L + 1);
      if (lens[i]) memcpy(in[j] + n + 2 * L + 2, msgs[i + j], lens[i]);
    }
    shake256_many(out, L + 32, in, n + 2 * L + 2 + lens[i]);
    for (size_t j = 0; j < LANES; j++) order_reduce(claims + 6 * L * (i + j) + 5 * L, wide[j]);
  }
#endif
  for (; i < count; i++) {
    const uint8_t *pair = pairs + 2 * (L + 1) * i;
    schnorr_challenge(s, claims + 6 * L * i + 5 * L, pair + L + 1, pair, ctx, ctx_len, msgs[i], lens[i]);
  }
}

/* schnorr_verify_batch returns 0 if all m signatures are valid, as far as SPEC.md says. rnd is 32 fresh random bytes.
 * The lengths and the context must not change during the call. */
static int schnorr_verify_batch(const schnorr *s, fastp_work *w, schnorr_room *room, size_t m, const uint8_t *sigs,
    const uint8_t *pks, const uint8_t *ctx, uint8_t ctx_len, const uint8_t *const *msgs, const size_t *lens, const uint8_t *rnd) {
  size_t L = (size_t)s->size;
  if (m < SCHNORR_BATCH_FROM) {
    for (size_t i = 0; i < m; i++)
      if (schnorr_verify(s, w, sigs + (2 * L + 1) * i, pks + (L + 1) * i, ctx, ctx_len, msgs[i], lens[i])) return 1;
    return 0;
  }
  shake256 h;
  uint8_t count[8], context[255], pairs[16 * 67], points[16 * 132], *claims = (uint8_t *)(room + 1), *t = claims + 6 * L * m;
  for (int i = 0; i < 8; i++) count[i] = (uint8_t)((uint64_t)m >> (56 - 8 * i));
  if (ctx_len) memcpy(context, ctx, ctx_len);
  schnorr_hash(&h, 3, 0, 0);
  shake256_absorb(&h, rnd, 32);
  shake256_absorb(&h, count, 8);
  int failed = 0;
  for (size_t at = 0, n; at < m && !failed; at += n) { /* eight signatures have sixteen roots, which go side by side */
    uint8_t *claim = claims + 6 * L * at;
    n = m - at < 8 ? m - at : 8;
    for (size_t i = 0; i < n; i++) {
      const uint8_t *sig = sigs + (2 * L + 1) * (at + i);
      memcpy(pairs + 2 * (L + 1) * i, pks + (L + 1) * (at + i), L + 1);
      memcpy(pairs + 2 * (L + 1) * i + L + 1, sig, L + 1);
      memcpy(claim + 6 * L * i + 4 * L, sig + L + 1, L);
    }
    schnorr_challenges(s, claim, pairs, n, context, ctx_len, msgs + at, lens + at);
    failed = fastp_decompress(&s->curve, &s->extra, w, points, pairs, 2 * n);
    for (size_t i = 0; i < n; i++) {
      memcpy(claim + 6 * L * i, points + 4 * L * i, 4 * L);
      shake256_absorb(&h, pairs + 2 * (L + 1) * i, 2 * L + 2); /* pk and R, then s and c */
      shake256_absorb(&h, claim + 6 * L * i + 4 * L, 2 * L);
    }
  }
  shake256_finish(&h);
  shake256_squeeze(&h, t, 16 * m);
  schnorr_wipe(&h, sizeof h); /* the state gives rnd away */
  schnorr_wipe_below();
  return failed || fastp_check_claims(&s->curve, &s->extra, w, &room->room, claims, t, m);
}
