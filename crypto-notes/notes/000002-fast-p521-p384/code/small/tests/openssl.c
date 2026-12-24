/* All of fastp.h against OpenSSL's libcrypto, on each machine that the processor runs. An input is a string of bytes
 * that chooses a call and its arguments. main makes inputs: digests of 0 to 140 bytes, then random ones (arguments:
 * [seed [steps [directory to keep them]]]). With -DFUZZ libFuzzer makes them. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include "choices.h"
#include <openssl/ec.h>
#include <openssl/ecdsa.h>
#include <openssl/obj_mac.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static fastp_curve curves[2][CHOICES];
static fastp_extra extras[2][CHOICES];
static fastp_room room;
static fastp_work work;
static fastp_key keys[CHOICES];
static uint8_t prepared[CHOICES][133]; /* the point of each key, and its size */
static fastp_peer peer;
static unsigned cpus[CHOICES];
static int machines, from, to, size, bits, taken[3][2]; /* taken: calls of each kind that were refused or not */
static EC_GROUP *groups[2], *g;
static BIGNUM *primes[2], *p;
static const BIGNUM *n;
static BN_CTX *ctx;
static const uint8_t *input, *next, *end;

#define SAME(what, ok)                                                                                                 \
  if (!(ok)) {                                                                                                         \
    printf("P-%d, cpu %u: %s differs for the input ", bits, cpus[i], what);                                            \
    for (; input < end; input++) printf("%02x", *input);                                                               \
    puts(""), fflush(stdout), abort();                                                                                 \
  }
#define EACH for (int i = from; i < to; i++)
#define C &curves[bits == 521][i], &work
#define E &curves[bits == 521][i], &extras[bits == 521][i], &work

static int byte(void) { return next < end ? *next++ : 0; }
static void put(uint8_t *b, const BIGNUM *x) { BN_bn2binpad(x, b, size); }
static int in_range(const BIGNUM *x) { return !BN_is_zero(x) && BN_cmp(x, n) < 0; }

/* number reads a number of size bytes: next to 0, n or p, any of as many bits as n, or any. */
static BIGNUM *number(void) {
  BIGNUM *x = BN_CTX_get(ctx);
  uint8_t b[66];
  int kind = byte() % 8;
  if (kind < 3) {
    BN_copy(x, kind ? kind == 1 ? n : p : BN_value_one());
    BN_add_word(x, (BN_ULONG)byte() % 8);
    if (kind) BN_sub_word(x, 6);
    else BN_sub_word(x, 1);
    return x;
  }
  for (int i = 0; i < size; i++) b[i] = (uint8_t)byte();
  if (kind < 7 && bits == 521) b[0] &= 1;
  return BN_bin2bn(b, size, x);
}

/* abscissa sets x to that of [a]G + [b]q, and fails for the point at infinity. */
static int abscissa(BIGNUM *x, BIGNUM *y, const BIGNUM *a, const EC_POINT *q, const BIGNUM *b) {
  EC_POINT *r = EC_POINT_new(g);
  int ok = EC_POINT_mul(g, r, a, q, b, ctx) && EC_POINT_get_affine_coordinates(g, r, x, y, ctx);
  EC_POINT_free(r);
  return ok;
}

/* point reads a multiple of G or a point by its x, and may then spoil it. It says whether OpenSSL takes it as q. */
static int point(uint8_t *xy, EC_POINT *q) {
  BIGNUM *x = number(), *y = BN_CTX_get(ctx);
  uint8_t sec[133] = {4};
  int kind = byte() % 16, place = byte();
  BN_zero(y);
  if (kind % 2) abscissa(x, y, x, 0, 0);
  else if (EC_POINT_set_compressed_coordinates(g, q, x, place % 2, ctx)) EC_POINT_get_affine_coordinates(g, q, 0, y, ctx);
  BIGNUM *raised = kind & 2 ? x : y;
  if (kind / 4 == 1 && BN_add(raised, raised, p) && BN_num_bytes(raised) > size) BN_sub(raised, raised, p);
  put(sec + 1, x), put(sec + 1 + size, y);
  if (kind / 4 == 2) sec[1 + place % (2 * size)] ^= (uint8_t)byte();
  memcpy(xy, sec + 1, 2 * (size_t)size);
  return EC_POINT_oct2point(g, q, sec, 1 + 2 * (size_t)size, ctx);
}

/* wrote says whether out has the count bytes of want, or zeros after a refusal, and nothing behind them. */
static int wrote(const uint8_t *out, const uint8_t *want, int count, int status, int ok) {
  static const uint8_t zeros[132];
  return status == !ok && !memcmp(out, ok ? want : zeros, (size_t)count) && out[count] == 7;
}

static int exchange(EC_POINT *q) {
  BIGNUM *d = number(), *x = BN_CTX_get(ctx), *y = BN_CTX_get(ctx);
  uint8_t secret[66], xy[132], public[132], shared[132], seed[32], out[133];
  int prepare = byte() % 4 == 0, valid = point(xy, q), ok = in_range(d);
  for (int i = 0; i < 32; i++) seed[i] = (uint8_t)byte();
  put(secret, d);
  if (ok) abscissa(x, y, d, 0, 0), put(public, x), put(public + size, y);
  if (ok && valid) abscissa(x, y, 0, q, d), put(shared, x), put(shared + size, y);
  /* xy compressed, and the claim [s]G = R + [h]q for h = d and R = [s]G − [h]q, maybe spoilt */
  uint8_t sec[67] = {(uint8_t)(byte() % 5)}, lifted[133], claim[2][6 * 66];
  BIGNUM *s = number();
  EC_POINT *r = EC_POINT_new(g);
  memcpy(sec + 1, xy, (size_t)size);
  int lifts = sec[0] > 1 && EC_POINT_oct2point(g, r, sec, 1 + (size_t)size, ctx) &&
              EC_POINT_point2oct(g, r, POINT_CONVERSION_UNCOMPRESSED, lifted, 133, ctx);
  int spoil = byte(), holds = valid && BN_cmp(s, n) < 0 && BN_cmp(d, n) < 0;
  memset(claim, 0, sizeof claim), memcpy(claim[0], xy, 2 * (size_t)size), put(claim[0] + 4 * size, s), put(claim[0] + 5 * size, d);
  if ((holds = holds && BN_sub(y, n, d) && abscissa(x, y, s, q, y))) put(claim[0] + 2 * size, x), put(claim[0] + 3 * size, y);
  if (spoil < 64) claim[0][2 * size + spoil * 3 % (3 * size)] ^= 4, holds = 0;
  memcpy(claim[0] + 6 * size, claim[0], 6 * (size_t)size);
  EC_POINT_free(r);
  EACH {
    memset(out, 7, sizeof out);
    SAME("ecdh", wrote(out, shared, size, fastp_ecdh(C, out, secret, xy, seed), ok && valid));
    SAME("ecdh without a seed", wrote(out, shared, size, fastp_ecdh(C, out, secret, xy, 0), 0));
    if (prepare) {
      SAME("prepare_peer", fastp_prepare_peer(C, &peer, xy, seed) == !valid);
      SAME("ecdh_prepared", wrote(out, shared, size, fastp_ecdh_prepared(C, out, secret, &peer), ok && valid));
    }
    SAME("multiply", wrote(out, shared, 2 * size, fastp_multiply(E, out, secret, xy, seed), ok && valid));
    SAME("check_point", fastp_check_point(C, xy) == !valid);
    SAME("decompress", wrote(out, lifted + 1, 2 * size, fastp_decompress(E, out, sec, 1), lifts));
    SAME("check_claim", fastp_check_claim(E, claim[0]) == !holds);
    SAME("check_claims", fastp_check_claims(E, &room, claim[0], seed, 1) == !holds);
    SAME("public_key", wrote(out, public, 2 * size, fastp_public_key(C, out, secret), ok));
  }
  return ok && valid;
}

/* sign puts OpenSSL's signature for the key d and the nonce k in rs, if there is one. */
static int sign(uint8_t *rs, const BIGNUM *d, const BIGNUM *k, const uint8_t *digest, int length) {
  BIGNUM *r = BN_CTX_get(ctx), *inverse = BN_CTX_get(ctx);
  if (!in_range(d) || !in_range(k)) return 0;
  abscissa(r, 0, k, 0, 0), BN_nnmod(r, r, n, ctx), BN_mod_inverse(inverse, k, n, ctx);
  EC_KEY *private = EC_KEY_new();
  EC_KEY_set_group(private, g), EC_KEY_set_private_key(private, d);
  ECDSA_SIG *s = ECDSA_do_sign_ex(digest, length, inverse, r, private); /* refuses s = 0 */
  if (s) put(rs, ECDSA_SIG_get0_r(s)), put(rs + size, ECDSA_SIG_get0_s(s));
  ECDSA_SIG_free(s), EC_KEY_free(private);
  return s != 0;
}

/* digest_of writes a digest of size bytes that stands for e. */
static int digest_of(uint8_t *digest, BIGNUM *e) { return BN_lshift(e, e, 8 * size - bits), put(digest, e), size; }

static int signing(uint8_t *digest, int length) {
  BIGNUM *d = number(), *k = number(), *e = BN_CTX_get(ctx);
  uint8_t secret[66], nonce[66], want[132], out[133];
  if (byte() % 16 == 0 && abscissa(e, 0, k, 0, 0)) /* e = −r·d, so that s is zero */
    BN_mod_mul(e, e, d, n, ctx), BN_sub(e, n, e), length = digest_of(digest, e);
  int ok = sign(want, d, k, digest, length);
  put(secret, d), put(nonce, k);
  EACH {
    memset(out, 7, sizeof out);
    SAME("sign", wrote(out, want, 2 * size, fastp_sign(C, out, secret, nonce, digest, (size_t)length), ok));
  }
  return ok;
}

/* The signature is made with a key, or for the sum [u]G + [v]Q with the digest that suits, or read; then maybe spoilt. */
static int verifying(EC_POINT *q, uint8_t *digest, int length) {
  BIGNUM *u = number(), *v = number(), *r = BN_new(), *s = BN_new();
  uint8_t xy[132], rs[132];
  int kind = byte(), place = byte(), valid;
  put(rs, u), put(rs + size, v);
  if (kind % 4 < 2 && sign(rs, u, v, digest, length)) {
    valid = EC_POINT_mul(g, q, u, 0, 0, ctx) && abscissa(r, s, u, 0, 0);
    put(xy, r), put(xy + size, s);
  } else if ((valid = point(xy, q)) && kind % 4 == 2 && in_range(v) && abscissa(r, 0, u, q, v)) {
    BN_nnmod(r, r, n, ctx), BN_mod_inverse(s, v, n, ctx), BN_mod_mul(s, s, r, n, ctx), BN_mod_mul(u, u, s, n, ctx);
    put(rs, r), put(rs + size, s), length = digest_of(digest, u);
  }
  BN_bin2bn(rs, size, r), BN_bin2bn(rs + size, size, s);
  BIGNUM *half = place % 2 ? r : s;
  if (kind / 4 % 8 == 1 && BN_cmp(half, n) < 0) BN_sub(half, n, half);
  if (kind / 4 % 8 == 2 && BN_add(half, half, n) && BN_num_bytes(half) > size) BN_sub(half, half, n);
  put(rs, r), put(rs + size, s);
  if (kind / 4 % 8 == 3) rs[place % (2 * size)] ^= (uint8_t)(1 << byte() % 8);
  if (kind / 4 % 8 == 4) digest[length ? place % length : 0] ^= (uint8_t)(1 << byte() % 8);
  ECDSA_SIG *signature = ECDSA_SIG_new();
  EC_KEY *public = EC_KEY_new();
  ECDSA_SIG_set0(signature, BN_bin2bn(rs, size, r), BN_bin2bn(rs + size, size, s));
  int ok = valid && EC_KEY_set_group(public, g) && EC_KEY_set_public_key(public, q) &&
           ECDSA_do_verify(digest, length, signature, public) == 1;
  ECDSA_SIG_free(signature), EC_KEY_free(public);
  EACH {
    SAME("verify", fastp_verify(C, xy, digest, (size_t)length, rs) == !ok);
    SAME("verify_even", fastp_verify_even(E, xy, digest, (size_t)length, rs) == !ok);
    if (kind < 128) continue;
    if (prepared[i][132] != size || memcmp(prepared[i], xy, 2 * (size_t)size)) {
      memcpy(prepared[i], xy, 2 * (size_t)size), prepared[i][132] = (uint8_t)size;
      SAME("prepare_key", fastp_prepare_key(C, &keys[i], xy) == !valid);
    }
    SAME("verify_prepared", fastp_verify_prepared(C, &keys[i], digest, (size_t)length, rs) == !ok);
  }
  return ok;
}

static void start(void) {
  machines = choices(cpus);
  ctx = BN_CTX_new(), to = machines;
  for (int wide = 0; wide < 2; wide++) {
    EACH fastp_init(&curves[wide][i], &work, wide ? 521 : 384, cpus[i]), fastp_extend(&curves[wide][i], &extras[wide][i]);
    EC_GROUP *named = EC_GROUP_new_by_curve_name(wide ? NID_secp521r1 : NID_secp384r1);
    BIGNUM *a = BN_new(), *b = BN_new();
    EC_GROUP_get_curve(named, primes[wide] = BN_new(), a, b, ctx);
    groups[wide] = EC_GROUP_new_curve_GFp(primes[wide], a, b, ctx); /* the arithmetic for any prime */
    EC_POINT *base = EC_POINT_new(groups[wide]);
    EC_POINT_get_affine_coordinates(named, EC_GROUP_get0_generator(named), a, b, ctx);
    EC_POINT_set_affine_coordinates(groups[wide], base, a, b, ctx);
    EC_GROUP_set_generator(groups[wide], base, EC_GROUP_get0_order(named), BN_value_one());
    EC_POINT_free(base), EC_GROUP_free(named), BN_free(a), BN_free(b);
  }
}

/* The first byte chooses the curve and the call, the second the length of the digest, which follows. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t count) {
  if (!ctx) start();
  next = input = data, end = data + count;
  int first = byte(), wide = first % 2, call = first / 2 % 3, length = byte() % 141;
  uint8_t digest[140];
#ifdef FUZZ /* one machine for each input, which is quicker */
  from = first / 6 % machines, to = from + 1;
#endif
  for (int i = 0; i < 140; i++) digest[i] = (uint8_t)(call && i < length ? byte() : 0xa5);
  bits = wide ? 521 : 384, size = wide ? 66 : 48, g = groups[wide], p = primes[wide], n = EC_GROUP_get0_order(g);
  EC_POINT *q = EC_POINT_new(g);
  BN_CTX_start(ctx);
  taken[call][call == 0 ? exchange(q) : call == 1 ? signing(digest, length) : verifying(q, digest, length)]++;
  BN_CTX_end(ctx);
  EC_POINT_free(q);
  return 0;
}

#ifndef FUZZ
int main(int argc, char **argv) {
  unsigned seed = argc > 1 ? (unsigned)atoi(argv[1]) : (unsigned)time(0);
  int steps = argc > 2 ? atoi(argv[2]) : 600;
  printf("seed %u\n", seed);
  srand(seed);
  for (int i = -8 * 141; i < steps; i++) {
    uint8_t b[400];
    for (int j = 0, runs = rand() % 3, x = rand(); j < 400; j++) b[j] = (uint8_t)(x = rand() % (runs * 8 + 1) ? x : rand());
    b[0] = (uint8_t)rand(), b[1] = (uint8_t)rand();
    if (i < 0) { /* each length: signed, and verified with a prepared key as signed and with a bit of digest or signature changed */
      int length = -i % 141, kind = (-i - 1) / 141, wide = kind % 2, at = 2 + length, size = wide ? 66 : 48;
      b[0] = (uint8_t)(wide + (kind < 2 ? 2 : 4)), b[1] = (uint8_t)length;
      memset(b + at, 3, (size_t)size + 2); /* one key, and a nonce in range */
      b[at + 1] = b[at + 2 + size] = 0, b[at + 3 + size] = 1;
      b[at + 2 + 2 * size] = kind < 4 ? 128 + 1 : kind < 6 ? 128 + 16 : 128 + 12;
      if (kind / 2 == 2) b[at + 3 + 2 * size] %= 48; /* a byte that counts */
    }
    LLVMFuzzerTestOneInput(b, sizeof b);
    if (argc > 3 && i >= 0) { /* seeds for libFuzzer */
      char name[200];
      snprintf(name, sizeof name, "%s/%d", argv[3], i);
      FILE *f = fopen(name, "wb");
      if (!f || fwrite(b, sizeof b, 1, f) != 1 || fclose(f)) return 2;
    }
  }
  printf("%d machines; taken and refused: ecdh %d, %d; sign %d, %d; verify %d, %d\n", machines, taken[0][1], taken[0][0],
         taken[1][1], taken[1][0], taken[2][1], taken[2][0]);
  return taken[0][1] < steps / 40 || taken[0][0] < steps / 40 || taken[1][1] < 282 || taken[1][0] < steps / 100 ||
         taken[2][1] < 282 || taken[2][0] < 560;
}
#endif
