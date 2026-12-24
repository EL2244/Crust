/* time test|time: the scheme and its parts beside ECDSA, on messages of 32 bytes. The Makefile compiles this file once
 * for each form of the hash, with UNIT for its name, and once for the rest. */
#ifndef UNIT
#include "../../bench/ablations/verification/race.h"
#endif
#define SCHNORR_BATCH_FROM 2 /* lists of every size take the batch */
#include "schnorr.h"

typedef struct {
  const char *name;
  __typeof__(schnorr_keygen) *keygen;
  __typeof__(schnorr_sign) *sign;
  __typeof__(schnorr_verify) *verify;
  __typeof__(schnorr_verify_batch) *batch;
  __typeof__(schnorr_challenge) *challenge;
  __typeof__(schnorr_challenges) *challenges;
  __typeof__(shake256_blocks) *blocks;
} unit;
#define TEXT(x) #x
#define UNIT_OF(name) {TEXT(name), schnorr_keygen, schnorr_sign, schnorr_verify, schnorr_verify_batch, schnorr_challenge, schnorr_challenges, shake256_blocks}

#ifdef UNIT
const unit UNIT = UNIT_OF(UNIT);
#else
extern const unit plain, avx2 __attribute__((weak)), lines __attribute__((weak)), pairs __attribute__((weak));
static const unit *const units[] = {&plain, &avx2, &lines, &pairs}, *u;

/* Lists: different keys; one key; one signature twice, at two places whose points are added first; and with R = A in each as well, which is valid. */
enum { MANY = 128, KEYS = 0, ONE_KEY, TWICE_OVER, RELATED, LISTS };
static schnorr s;
static fastp_work w;
static schnorr_room *room;
static schnorr_key keys[MANY];
static uint8_t sigs[LISTS][2 * MANY * 133], pks[LISTS][2 * MANY * 67], texts[MANY][32], out[16 * 132];
static uint8_t seeds[MANY][66], points[MANY][132], ecdsa[MANY][132], both[MANY * 2 * 67], claims[MANY * 6 * 66], t[16 * MANY];
static const uint8_t *msgs[LISTS][2 * MANY];
static size_t lens[2 * MANY], L;

static void draw(uint8_t *x, size_t n) {
  while (n--) x[n] = (uint8_t)random();
}

static void inputs(void) {
  L = (size_t)s.size;
  draw(t, sizeof t);
  for (int i = 0; i < MANY; i++) {
    draw(seeds[i], 66), draw(texts[i], 32);
    schnorr_keygen(&s, &w, &keys[i], seeds[i]);
    fastp_public_key(&s.curve, &w, points[i], keys[i].a);
  }
  for (size_t i = 0; i < 2 * MANY; i++)
    for (int list = KEYS; list < LISTS; list++) {
      size_t j = list >= TWICE_OVER && i == 2 ? 1 : i % MANY;
      const schnorr_key *key = &keys[list == ONE_KEY ? 0 : j];
      uint8_t *sig = sigs[list] + (2 * L + 1) * i, c[66];
      memcpy(pks[list] + (L + 1) * i, key->pk, L + 1), msgs[list][i] = texts[j], lens[i] = 32;
      schnorr_sign(&s, &w, sig, key, 0, 0, texts[j], 32);
      if (list != RELATED) continue;
      schnorr_challenge(&s, c, key->pk, key->pk, 0, 0, texts[j], 32);
      memcpy(sig, key->pk, L + 1), order_multiply_add(sig + L + 1, key->a, c, key->a);
    }
  for (size_t i = 0; i < MANY; i++) {
    uint8_t *pair = both + 2 * (L + 1) * i, *claim = claims + 6 * L * i, *sig = sigs[KEYS] + (2 * L + 1) * i;
    fastp_sign(&s.curve, &w, ecdsa[i], keys[i].a, keys[(i + 1) % MANY].a, seeds[i], 48);
    memcpy(pair, keys[i].pk, L + 1), memcpy(pair + L + 1, sig, L + 1), memcpy(claim + 4 * L, sig + L + 1, L);
    fastp_decompress(&s.curve, &s.extra, &w, claim, pair, 2);
  }
  schnorr_challenges(&s, claims, both, MANY, 0, 0, msgs[KEYS], lens);
}

static int base(int i, long x) { return (void)x, fastp_public_key(&s.curve, &w, out, keys[i % MANY].a); }
static int ecdsa_sign(int i, long x) { return (void)x, fastp_sign(&s.curve, &w, out, keys[i % MANY].a, keys[(i + 1) % MANY].a, seeds[0], 48); }
static int keygen(int i, long x) { return (void)x, u->keygen(&s, &w, (schnorr_key *)out, seeds[i % MANY]); }
static int sign(int i, long x) { return (x < 0 ? u : units[x])->sign(&s, &w, out, &keys[i % MANY], 0, 0, texts[0], 32); }
static int response(int i, long x) { return (void)x, order_multiply_add(out, keys[0].a, keys[1].a, keys[i % MANY].a), 0; }
static int scalar(int i, long x) { return (void)x, order_reduce(out, claims + i % MANY), 0; }
static int permute(int i, long x) {
  static uint64_t state[30];
  return (void)i, units[x]->blocks(state, claims, 8), 0;
}
static int ecdsa_verify(int i, long compressed) {
  if (compressed && fastp_decompress(&s.curve, &s.extra, &w, out, keys[i % MANY].pk, 1)) return 1;
  return fastp_verify(&s.curve, &w, compressed ? out : points[i % MANY], seeds[i % MANY], 48, ecdsa[i % MANY]);
}
static int verify(int i, long list) {
  size_t j = (size_t)i % MANY;
  return u->verify(&s, &w, sigs[list] + (2 * L + 1) * j, pks[list] + (L + 1) * j, 0, 0, msgs[list][j], 32);
}
static int challenge(int i, long x) { return (void)x, u->challenge(&s, out, keys[0].pk, keys[i % MANY].pk, 0, 0, texts[0], 32), 0; }
static int roots(int i, long n) { return fastp_decompress(&s.curve, &s.extra, &w, out, both + 2 * (L + 1) * ((size_t)i * 8 % MANY), (size_t)n); }
static int claim(int i, long x) { return (void)x, fastp_check_claim(&s.curve, &s.extra, &w, claims + 6 * L * ((size_t)i % MANY)); }
static int challenges(int i, long x) { return (void)i, (void)x, u->challenges(&s, claims, both, 64, 0, 0, msgs[KEYS], lens), 0; }
static int many_claims(int i, long x) { return (void)x, fastp_check_claims(&s.curve, &s.extra, &w, &room->room, claims + 6 * L * 64 * ((size_t)i % 2), t, 64); }
static int batch(int i, long x) { /* the size, and 256 times the list */
  long list = x / 256;
  size_t m = (size_t)x % 256, j = list < TWICE_OVER ? (size_t)i * m % MANY : 0;
  return u->batch(&s, &w, room, m, sigs[list] + (2 * L + 1) * j, pks[list] + (L + 1) * j, 0, 0, msgs[list] + j, lens, seeds[i % MANY]);
}

static void enter(int detected) {
  static const char *const with[][2] = {{"signing by plain", "permutation by plain"}, {"signing by avx2", "permutation by avx2"},
      {"signing by lines", "permutation by lines"}, {"signing by pairs", "permutation by pairs"}};
  static const struct { const char *name; int m; } sizes[] = {{"one of 2", 2}, {"one of 3", 3}, {"one of 4", 4}, {"one of 6", 6},
      {"one of 8", 8}, {"one of 16", 16}, {"one of 32", 32}, {"one of 64", 64}, {"one of 128", 128}};
  const char *G = "[k]G", *E = "ECDSA verification", *V = "verification", *how = u->name;
  enter_form("signing", G, G, base, 0, 1, "fastp_public_key");
  enter_form("signing", "ECDSA signing", G, ecdsa_sign, 0, 1, "nonce and digest given");
  enter_form("signing", "key generation", G, keygen, 0, 1, how);
  enter_form("signing", "signing", G, sign, -1, 1, how);
  enter_form("signing", "r + ca", G, response, 0, 1, "part");
  enter_form("signing", "hash value modulo n", G, scalar, 0, 1, "part");
  enter_form("single", E, E, ecdsa_verify, 0, 1, "digest given");
  enter_form("single", "ECDSA with a compressed key", E, ecdsa_verify, 1, 1, "digest given");
  enter_form("single", V, E, verify, KEYS, 1, how);
  enter_form("single", "challenge", V, challenge, 0, 1, how);
  enter_form("single", "two roots", V, roots, 2, 1, "part");
  enter_form("single", "claim", V, claim, 0, 1, "part");
  enter_form("single", "R = A", V, verify, RELATED, 1, how);
  for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) enter_form("batch", sizes[i].name, V, batch, sizes[i].m, sizes[i].m, how);
  enter_form("batch", "challenges of 64", "one of 64", challenges, 0, 64, how);
  enter_form("batch", "roots of 64", "one of 64", roots, 16, 8, "part");
  enter_form("batch", "claims of 64", "one of 64", many_claims, 0, 64, "part");
  if (!detected) return;
  enter_form("batch", "64 under one key", "one of 64", batch, 256 * ONE_KEY + 64, 64, how);
  enter_form("batch", "64 with one twice", "one of 64", batch, 256 * TWICE_OVER + 64, 64, how);
  enter_form("batch", "64 with one twice and R = A", "one of 64", batch, 256 * RELATED + 64, 64, how);
  for (int i = 0; i < 4; i++)
    if (units[i]) {
      enter_form("hash", with[i][0], with[0][0], sign, i, 1, "whole call");
      enter_form("hash", with[i][1], with[0][1], permute, i, 8, "eight blocks in a row");
    }
}

int main(int argc, char **argv) {
  int test = start_race(argc, argv);
  backend list[8];
  room = malloc(sizeof *room + MANY * SCHNORR_BYTES);
  for (int i = 0, n = backends(list); i < n; i++) {
    unsigned cpu = list[i].cpu;
    u = cpu & FASTP_NARROW ? &pairs : cpu & FASTP_IFMA ? &lines : cpu & FASTP_MULX ? &avx2 : &plain;
    if (schnorr_init(&s, &w, cpu)) return 1;
    inputs();
    enter(i == 0);
    if (test) try_forms(3);
    else race(521, list[i].name, cpu);
  }
  return 0;
}
#endif
