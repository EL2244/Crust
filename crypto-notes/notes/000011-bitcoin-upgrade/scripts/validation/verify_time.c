// How long a P-521 Schnorr verification takes, done in four ways, beside a Taproot check (Chapter 6, Appendix E).
//
// Keys and signatures are those of ../schnorr/schnorr.py. A time covers decoding the key and signature, hashing
// the challenge and checking sG = R + eP. The Taproot check is libsecp256k1's: parse the key, then verify.
// A portable SHA-256 compression is timed too, since published benchmarks count in compressions.
//
//   gcc -O3 verify_time.c -lcrypto -lgmp -o verify_time && ./verify_time ../schnorr/vectors.out     the tests
//   gcc -O3 -DTAPROOT verify_time.c $(pkg-config --cflags --libs libsecp256k1) -lcrypto -lgmp -o verify_time
//   ./verify_time                                                                                   the timings
#undef NDEBUG
#include <assert.h>
#include <gmp.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef TAPROOT
#include <secp256k1_schnorrsig.h>
#endif

// Field elements, in nine limbs of 58 bits. Inputs to mul and sqr have limbs below 2^61.

typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef struct { u64 v[9]; } fe;
#define MASK ((1ULL << 58) - 1)
#define LIMBS(i) _Pragma("GCC unroll 9") for (int i = 0; i < 9; i++)
static const fe ZERO, ONE = {{1}};
static fe B;
static mpz_t prime, order, scratch;

static inline fe fold(fe r, u128 carry) {  // 2^522 = 2
  carry = 2 * carry + r.v[0];
  r.v[0] = carry & MASK;
  r.v[1] += carry >> 58;
  return r;
}

static __attribute__((noinline)) void mul(fe *o, const fe *a, const fe *b) {
  fe r; u64 twice[9]; u128 c = 0;
  LIMBS(i) twice[i] = 2 * b->v[i];
  LIMBS(k) {
    LIMBS(i) c += (u128)a->v[i] * (i <= k ? b->v[k - i] : twice[k + 9 - i]);
    r.v[k] = c & MASK; c >>= 58;
  }
  *o = fold(r, c);
}

static __attribute__((noinline)) void sqr(fe *o, const fe *a) {
  fe r; u128 c = 0;
  LIMBS(k) {
    LIMBS(i) {
      int j = (k + 9 - i) % 9;
      if (i <= j) c += (u128)(a->v[i] << (i < j)) * (a->v[j] << (i > k));
    }
    r.v[k] = c & MASK; c >>= 58;
  }
  *o = fold(r, c);
}

// o = m a - n b, for m and n up to 8. The result is below three times the prime.
static inline void lin(fe *o, int m, const fe *a, int n, const fe *b) {
  u64 t[9];
  LIMBS(i) t[i] = m * a->v[i] + 16 * (MASK - !i) - n * b->v[i];
  LIMBS(i) o->v[i] = (t[i] & MASK) + (i ? t[i - 1] >> 58 : 2 * (t[8] >> 58));
}
#define sub(o, a, b) lin(o, 1, a, 1, b)

static mpz_ptr to_integer(const fe *a) {
  mpz_set_ui(scratch, 0);
  for (int i = 8; i >= 0; i--) { mpz_mul_2exp(scratch, scratch, 58); mpz_add_ui(scratch, scratch, a->v[i]); }
  mpz_mod(scratch, scratch, prime);
  return scratch;
}
static fe from_integer(mpz_t z) { fe r = ZERO; mpz_export(r.v, 0, -1, 8, 0, 6, z); return r; }
static int is_odd(const fe *a) { return mpz_tstbit(to_integer(a), 0); }
static int is_zero(const fe *a) { return ((a->v[0] + 2) & MASK) <= 2 && !mpz_size(to_integer(a)); }  // after lin
static int equal(const fe *a, const fe *b) { fe d; sub(&d, a, b); return is_zero(&d); }

// Points, in Jacobian coordinates.

typedef struct { enum { IDENTITY, AFFINE, JACOBIAN } form; fe x, y, z; } point;

static void dbl(point *p) {
  if (p->form == IDENTITY) return;
  fe d, g, b, a, t;
  sqr(&d, &p->z); sqr(&g, &p->y); mul(&b, &p->x, &g);
  sub(&a, &p->x, &d);
  LIMBS(i) t.v[i] = 3 * (p->x.v[i] + d.v[i]);
  mul(&a, &a, &t);
  LIMBS(i) t.v[i] = 2 * p->y.v[i];
  mul(&p->z, &p->z, &t);
  sqr(&t, &a); lin(&p->x, 1, &t, 8, &b);
  lin(&t, 4, &b, 1, &p->x); mul(&t, &t, &a); sqr(&g, &g); lin(&p->y, 1, &t, 8, &g);
  p->form = JACOBIAN;
}

static void add(point *p, const point *q, int negate) {
  if (q->form == IDENTITY) return;
  fe y = q->y, u = p->x, s = p->y, h, r, t, h3;
  if (negate) sub(&y, &ZERO, &y);
  if (p->form == IDENTITY) { *p = *q; p->y = y; return; }
  sqr(&t, &p->z); mul(&h, &q->x, &t); mul(&t, &t, &p->z); mul(&r, &y, &t);
  if (q->form == JACOBIAN) { sqr(&t, &q->z); mul(&u, &u, &t); mul(&t, &t, &q->z); mul(&s, &s, &t); }
  sub(&h, &h, &u); sub(&r, &r, &s);
  if (is_zero(&h)) {
    if (is_zero(&r)) dbl(p); else p->form = IDENTITY;
    return;
  }
  if (q->form == JACOBIAN) mul(&p->z, &p->z, &q->z);
  mul(&p->z, &p->z, &h);
  sqr(&t, &h); mul(&h3, &t, &h); mul(&u, &u, &t);
  sqr(&t, &r); sub(&t, &t, &h3); lin(&p->x, 1, &t, 2, &u);
  sub(&t, &u, &p->x); mul(&t, &t, &r); mul(&s, &s, &h3); sub(&p->y, &t, &s);
  p->form = JACOBIAN;
}

static void normalize(point *p) {
  mpz_invert(scratch, to_integer(&p->z), prime);
  fe inverse = from_integer(scratch), t;
  sqr(&t, &inverse); mul(&p->x, &p->x, &t); mul(&t, &t, &inverse); mul(&p->y, &p->y, &t);
  p->z = ONE; p->form = AFFINE;
}

// A point as it is sent: x and the parity of y.
typedef struct { fe x; int odd; } encoded;

// The negative of an encoded point. Returns 0 if no point has this x.
static int decode_negated(point *p, const encoded *in) {
  fe c, y, check;
  sqr(&c, &in->x); mul(&c, &c, &in->x);
  LIMBS(i) c.v[i] += B.v[i];
  lin(&c, 1, &c, 3, &in->x);
  y = c;
  for (int i = 0; i < 519; i++) sqr(&y, &y);
  sqr(&check, &y);
  if (!equal(&check, &c)) return 0;
  if (is_odd(&y) == in->odd) sub(&y, &ZERO, &y);
  *p = (point){AFFINE, in->x, y, ONE};
  return 1;
}

static void odd_multiples(point *table, int n, point p) {
  table[0] = p;
  dbl(&p);
  for (int i = 1; i < n; i++) { table[i] = table[i - 1]; add(table + i, &p, 0); }
}

static int bit(mpz_t k, int i) { return mpz_getlimbn(k, i / 64) >> i % 64 & 1; }

// Signed odd digits of width w, for len bits of k.
static void recode(int *digits, mpz_t k, int from, int len, int w) {
  for (int i = 0, carry = 0; i < len || carry;) {
    if ((i < len && bit(k, from + i)) == carry) { i++; continue; }
    int d = carry;
    for (int j = 0; j < w && i + j < len; j++) d += bit(k, from + i + j) << j;
    carry = d >> (w - 1) & 1;
    digits[i] = mpz_sgn(k) * (d - (carry << w));
    i += w;
  }
}

enum { HALF = 261, DIGITS = 540, G_WIDTH = 13, G_COUNT = 1 << (G_WIDTH - 2) };
static point g_table[2][G_COUNT];  // odd multiples of G and of 2^HALF G

// sG plus up to two multiples k[j] p[j]. All terms share their doublings.
static point combine(mpz_t s, int n, mpz_ptr *k, point *p) {
  int digits[4][DIGITS] = {0};
  point own[2][8], *table[] = {g_table[0], g_table[1], own[0], own[1]}, sum = {IDENTITY};
  for (int j = 0; j < 2; j++) recode(digits[j], s, j * HALF, HALF, G_WIDTH);
  for (int j = 0; j < n; j++) {
    odd_multiples(own[j], 8, p[j]);
    recode(digits[2 + j], k[j], 0, mpz_sizeinbase(k[j], 2), 5);
  }
  for (int i = DIGITS - 1; i >= 0; i--) {
    dbl(&sum);
    for (int j = 0; j < 2 + n; j++)
      if (digits[j][i]) add(&sum, table[j] + abs(digits[j][i]) / 2, digits[j][i] < 0);
  }
  return sum;
}

// Parsing, and the challenge.

typedef unsigned char byte;
typedef struct { byte key[67], message[32], signature[133]; size_t key_size, signature_size; } input;
typedef struct { encoded key, nonce; mpz_t s, e, multiplier; } signature;  // the multiplier is for batches

static void tagged_hash(byte *out, const char *tag, const byte *nonce, const input *in) {
  byte data[64 + 66 + 66 + 32];
  SHA256((const byte *)tag, strlen(tag), data);
  memcpy(data + 32, data, 32); memcpy(data + 64, nonce, 66); memcpy(data + 130, in->key, 66);
  memcpy(data + 196, in->message, 32);
  SHA256(data, sizeof data, out);
}

// One hash, or for a wide challenge three, joined and cut to 521 bits as in hash_to_scalar.
static void challenge(mpz_t e, const input *in, int wide) {
  byte hash[96];
  if (!wide) tagged_hash(hash, "P521/challenge", in->signature, in);
  else for (int i = 0; i < 3; i++)
    tagged_hash(hash + 32 * i, (const char *[]){"P521/challenge/0", "P521/challenge/1", "P521/challenge/2"}[i], in->signature, in);
  mpz_import(e, wide ? 96 : 32, 1, 1, 0, 0, hash);
  mpz_tdiv_r_2exp(e, e, 521); mpz_mod(e, e, order);
}

static int parse_point(encoded *out, const byte *data) {
  mpz_import(scratch, 66, 1, 1, 0, 0, data);
  out->odd = mpz_tstbit(scratch, 521);
  mpz_clrbit(scratch, 521);
  if (mpz_cmp(scratch, prime) >= 0) return 0;
  out->x = from_integer(scratch);
  return 1;
}

static int parse(signature *g, const input *in, int wide) {
  if (in->key_size != 66 || in->signature_size != 132) return 0;
  if (!parse_point(&g->key, in->key) || !parse_point(&g->nonce, in->signature)) return 0;
  mpz_import(g->s, 66, 1, 1, 0, 0, in->signature + 66);
  if (mpz_cmp(g->s, order) >= 0) return 0;
  challenge(g->e, in, wide);
  return 1;
}

// The verifiers.

static int plain(signature *g) {
  point p;
  if (!decode_negated(&p, &g->key)) return 0;
  point r = combine(g->s, 1, (mpz_ptr[]){g->e}, &p);
  if (r.form == IDENTITY) return 0;
  normalize(&r);
  return equal(&r.x, &g->nonce.x) && is_odd(&r.y) == g->nonce.odd;
}

// Antipa et al.: scale the equation by a half-size v for which u = v e is half-size too.
static mpz_t u, v, u_old, v_old, total;
static void find_scale(mpz_t e) {
  mpz_set(u_old, order); mpz_set_ui(v_old, 0); mpz_set(u, e); mpz_set_ui(v, 1);
  while (mpz_sizeinbase(u, 2) > HALF) {
    mpz_tdiv_qr(scratch, u_old, u_old, u);
    mpz_submul(v_old, scratch, v);
    mpz_swap(u, u_old); mpz_swap(v, v_old);
  }
}

static int half_size(signature *g) {
  find_scale(g->e);
  mpz_mul(total, v, g->s); mpz_mod(total, total, order);
  point p[2];
  if (!decode_negated(p, &g->key) || !decode_negated(p + 1, &g->nonce)) return 0;
  return combine(total, 2, (mpz_ptr[]){u, v}, p).form == IDENTITY;
}

// One random combination of n equations, summed by Pippenger's method.
enum { BATCH = 1000, WINDOW = 8, BUCKETS = 1 << (WINDOW - 1), WINDOWS = 521 / WINDOW + 1 };
static int batch(signature *g, int n) {
  static point p[2 * BATCH];
  static int digits[2 * BATCH][WINDOWS];
  mpz_set_ui(total, 0);
  for (int i = 0; i < 2 * n; i++) {
    signature *h = g + i / 2;
    if (!decode_negated(p + i, i % 2 ? &h->key : &h->nonce)) return 0;
    if (i % 2) { mpz_mul(u, h->multiplier, h->e); mpz_mod(u, u, order); }
    else { mpz_set(u, h->multiplier); mpz_addmul(total, u, h->s); }
    for (int w = 0, carry = 0; w < WINDOWS; w++) {
      int d = carry;
      for (int j = 0; j < WINDOW; j++) d += bit(u, w * WINDOW + j) << j;
      carry = d > BUCKETS;
      digits[i][w] = d - (carry << WINDOW);
    }
  }
  point sum = {IDENTITY};
  for (int w = WINDOWS - 1; w >= 0; w--) {
    point bucket[BUCKETS + 1] = {0}, running = {IDENTITY};
    for (int j = 0; j < WINDOW; j++) dbl(&sum);
    for (int i = 0; i < 2 * n; i++)
      if (digits[i][w]) add(bucket + abs(digits[i][w]), p + i, digits[i][w] < 0);
    for (int d = BUCKETS; d > 0; d--) { add(&running, bucket + d, 0); add(&sum, &running, 0); }
  }
  mpz_mod(total, total, order);
  point base = combine(total, 0, 0, 0);
  add(&sum, &base, 0);
  return sum.form == IDENTITY;
}

// The yardstick.

static uint32_t K[64], state[8], block[16];
#define ROTR(x, n) ((x) >> (n) | (x) << (32 - (n)))
static __attribute__((noinline)) void compress(void) {
  uint32_t w[16], a = state[0], b = state[1], c = state[2], d = state[3], e = state[4], f = state[5], g = state[6], h = state[7];
#pragma GCC unroll 64
  for (int i = 0; i < 64; i++) {
    if (i < 16) w[i] = block[i];
    else {
      uint32_t x = w[(i + 1) % 16], y = w[(i + 14) % 16];
      w[i % 16] += w[(i + 9) % 16] + (ROTR(x, 7) ^ ROTR(x, 18) ^ x >> 3) + (ROTR(y, 17) ^ ROTR(y, 19) ^ y >> 10);
    }
    uint32_t t1 = h + (ROTR(e, 6) ^ ROTR(e, 11) ^ ROTR(e, 25)) + (g ^ (e & (f ^ g))) + K[i] + w[i % 16];
    uint32_t t2 = (ROTR(a, 2) ^ ROTR(a, 13) ^ ROTR(a, 22)) + ((a & b) | (c & (a | b)));
    h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
  }
  state[0] += a; state[1] += b; state[2] += c; state[3] += d; state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void set_up_sha256(void) {
  mpz_set_ui(u, 1);
  for (int i = 0; i < 64; i++) {
    mpz_nextprime(u, u);
    mpz_mul_2exp(v, u, 96); mpz_root(v, v, 3); K[i] = mpz_get_ui(v);
    if (i < 8) { mpz_mul_2exp(v, u, 64); mpz_sqrt(v, v); state[i] = mpz_get_ui(v); }
  }
  block[0] = 0x80000000;
  compress();
  byte empty[32];  // the hash of the empty string
  SHA256(empty, 0, empty);
  for (int i = 0; i < 32; i++) assert(empty[i] == (byte)(state[i / 4] >> (24 - i % 4 * 8)));
}

// Test signatures and timing.

static EC_GROUP *group;
static mpz_ptr from_bignum(mpz_t z, const BIGNUM *b) {
  char *hex = BN_bn2hex(b);
  mpz_set_str(z, hex, 16);
  OPENSSL_free(hex);
  return z;
}

static gmp_randstate_t rng;
static void put(byte *out, mpz_t z) {
  memset(out, 0, 66);
  mpz_export(out + 66 - (mpz_sizeinbase(z, 2) + 7) / 8, 0, 1, 1, 0, 0, z);
}

// A secret, and its point as OpenSSL computes it.
static void key_pair(mpz_t secret, byte *out) {
  BIGNUM *k = 0, *x = BN_new(), *y = BN_new();
  EC_POINT *p = EC_POINT_new(group);
  char hex[140];
  mpz_urandomm(secret, rng, order);
  BN_hex2bn(&k, mpz_get_str(hex, 16, secret));
  EC_POINT_mul(group, p, k, 0, 0, 0);
  EC_POINT_get_affine_coordinates(group, p, x, y, 0);
  from_bignum(scratch, x);
  if (BN_is_odd(y)) mpz_setbit(scratch, 521);
  put(out, scratch);
  BN_free(k); BN_free(x); BN_free(y); EC_POINT_free(p);
}

enum { HONEST, NONCE_IS_KEY, WRONG_PARITY };
static void sign(input *in, int wide, int kind) {
  mpz_t d, k, e;
  mpz_inits(d, k, e, NULL);
  for (int i = 0; i < 32; i++) in->message[i] = gmp_urandomb_ui(rng, 8);
  in->key_size = 66, in->signature_size = 132;
  key_pair(d, in->key);
  if (kind == NONCE_IS_KEY) { mpz_set(k, d); memcpy(in->signature, in->key, 66); }
  else key_pair(k, in->signature);
  if (kind == WRONG_PARITY) in->signature[0] ^= 2;
  challenge(e, in, wide);
  mpz_addmul(k, e, d); mpz_mod(k, k, order);
  put(in->signature + 66, k);
  mpz_clears(d, k, e, NULL);
}

static signature parsed[BATCH];
static int batch_of(const input *in, int n, int wide) {
  for (int i = 0; i < n; i++) {
    if (!parse(parsed + i, in + i, wide)) return 0;
    mpz_urandomb(parsed[i].multiplier, rng, 256);
  }
  return batch(parsed, n);
}

// The verdict of all three verifiers, which must agree.
static int verdict(const input *in, int wide) {
  int ok = parse(parsed, in, wide), a = ok && plain(parsed), b = ok && half_size(parsed), c = batch_of(in, 1, wide);
  assert(a == b && b == c);
  return a;
}

static size_t read_hex(byte *out, size_t room, const char *hex) {
  size_t n = 0;
  while (n < room && sscanf(hex + 2 * n, "%2hhx", out + n) == 1) n++;
  return n;
}

static input wide[BATCH], narrow[BATCH];  // with 521-bit and 256-bit challenges

static void test(const char *vectors) {
  FILE *file = fopen(vectors, "r");
  assert(file);
  char line[400], title[400] = "", name[20], hex[300];
  int count[2] = {0};
  input in;
  while (fgets(line, sizeof line, file)) {
    if (*line != ' ') { strcpy(title, line); continue; }
    assert(sscanf(line, "%19s %299s", name, hex) == 2);
    if (!strcmp(name, "key")) in.key_size = read_hex(in.key, 67, hex);
    if (!strcmp(name, "message")) assert(read_hex(in.message, 32, hex) == 32);
    if (strcmp(name, "signature")) continue;
    in.signature_size = read_hex(in.signature, 133, hex);
    int valid = !strncmp(title, "Valid", 5);
    assert(verdict(&in, 0) == valid);
    count[valid]++;
  }
  assert(count[0] && count[1]);
  printf("Vectors of schnorr.py: %d valid ones accepted, %d invalid ones rejected\n", count[1], count[0]);

  for (unsigned x = 1; x <= 100; x++) {  // x decodes if and only if x^3 - 3x + b is a square
    point p;
    mpz_add_ui(u, to_integer(&B), x * x * x); mpz_sub_ui(u, u, 3 * x);
    assert(decode_negated(&p, &(encoded){{{x}}, 0}) == (mpz_legendre(u, prime) == 1));
  }

  for (int i = 0; i < 521; i++) {  // 2^i is not zero, and x + p is x
    fe x = ZERO, y;
    x.v[i / 58] = 1ULL << i % 58;
    LIMBS(j) y.v[j] = x.v[j] + (MASK >> (j == 8));
    assert(!equal(&x, &ZERO) && !equal(&ZERO, &x) && equal(&x, &y) && equal(&y, &x));
  }

  in = (input){0};  // schnorr.py's hash_to_scalar("challenge", bytes(164))
  challenge(u, &in, 1);
  mpz_set_str(v, "11a833ccb43d81adc383bf8877ce9f3bc88e0271445a2ff1b15169ee23695e25cb"
                 "f67bafb69430816a93f8ae113731f6d1357b9db3130f11c25baf29ad550b26af6", 16);
  assert(!mpz_cmp(u, v));

  // With s = ed the sum is the identity. The nonce is set to the coordinates that the sum is left holding.
  signature *g = parsed;
  key_pair(u, in.key);
  assert(parse_point(&g->key, in.key));
  mpz_urandomm(g->e, rng, order);
  mpz_mul(g->s, g->e, u); mpz_mod(g->s, g->s, order);
  point key, left;
  assert(decode_negated(&key, &g->key));
  left = combine(g->s, 1, (mpz_ptr[]){g->e}, &key);
  assert(left.form == IDENTITY);
  normalize(&left);
  g->nonce = (encoded){from_integer(to_integer(&left.x)), is_odd(&left.y)};
  assert(!plain(g) && !half_size(g));
  puts("The wide challenge matches schnorr.py, and a sum at infinity is rejected");

  int changed = 0;
  for (int w = 0; w < 2; w++) {
    input *all = w ? wide : narrow;
    for (int i = 0; i < 200; i++) assert(verdict(all + i, w) && !verdict(all + i, !w));
    for (int i = 0; i < 66 + 32 + 132; i++, changed++) {  // one bit of each byte
      in = all[i];
      *(i < 66 ? in.key + i : i < 98 ? in.message + i - 66 : in.signature + i - 98) ^= 1 << i % 8;
      assert(!verdict(&in, w));
    }
    for (int i = 0; i < 4; i++, changed++) {  // a byte too many or too few
      in = all[0];
      *(i % 2 ? &in.key_size : &in.signature_size) += i < 2 ? 1 : -1;
      assert(!parse(parsed, &in, w));
    }
    for (int i = 0; i < 6; i++) {  // each number at its bound, and one below
      in = all[0];
      mpz_sub_ui(total, i < 4 ? prime : order, i % 2);
      put(i < 2 ? in.key : i < 4 ? in.signature : in.signature + 66, total);
      assert(parse(parsed, &in, w) == i % 2);
    }
    for (int i = 0; i < 20; i++) { sign(&in, w, NONCE_IS_KEY); assert(verdict(&in, w)); }  // R = P, so equal points meet
    for (int i = 0; i < 20; i++, changed++) { sign(&in, w, WRONG_PARITY); assert(!verdict(&in, w)); }
    assert(batch_of(all, BATCH, w));
    for (int j = 0; j < 300; j++) {  // each of the multipliers' 256 bits is set about half the time
      int set = 0;
      for (int i = 0; i < BATCH; i++) set += mpz_tstbit(parsed[i].multiplier, j);
      assert(j < 256 ? abs(2 * set - BATCH) < BATCH / 4 : !set);
    }
    all[7].signature[131] ^= 1;
    assert(!batch_of(all, BATCH, w));
    all[7].signature[131] ^= 1;
    int up = 0, down = 0;  // s + 1 in one signature and s - 1 in another cancel without the multipliers
    while (all[up].signature[131] & 1) up++;
    while (!(all[down].signature[131] & 1)) down++;
    all[up].signature[131] ^= 1, all[down].signature[131] ^= 1;
    assert(!batch_of(all, BATCH, w));
    all[up].signature[131] ^= 1, all[down].signature[131] ^= 1;
  }
  printf("Signatures made with OpenSSL's points: 440 accepted, %d altered ones rejected\n", changed);
  printf("Batches of %d: two accepted, four with altered signatures rejected\n", BATCH);
}

#ifdef TAPROOT
static secp256k1_context *context;
static struct { byte key[32], message[32], signature[64]; } taproot[BATCH];

static void make_taproot(void) {
  context = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
  for (int i = 0; i < BATCH; i++) {
    byte secret[32];
    secp256k1_keypair pair;
    secp256k1_xonly_pubkey public;
    for (int j = 0; j < 32; j++) secret[j] = gmp_urandomb_ui(rng, 8), taproot[i].message[j] = gmp_urandomb_ui(rng, 8);
    assert(secp256k1_keypair_create(context, &pair, secret) && secp256k1_keypair_xonly_pub(context, &public, NULL, &pair)
           && secp256k1_xonly_pubkey_serialize(context, taproot[i].key, &public)
           && secp256k1_schnorrsig_sign32(context, taproot[i].signature, taproot[i].message, &pair, NULL));
  }
}

static int check_taproot(int i) {
  secp256k1_xonly_pubkey public;
  return secp256k1_xonly_pubkey_parse(context, &public, taproot[i].key)
         && secp256k1_schnorrsig_verify(context, taproot[i].signature, taproot[i].message, 32, &public);
}

static double microseconds(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}

static int rising(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
#endif

int main(int argc, char **argv) {
  mpz_inits(prime, order, scratch, u, v, u_old, v_old, total, NULL);
  set_up_sha256();
  group = EC_GROUP_new_by_curve_name(NID_secp521r1);
  BIGNUM *x = BN_new(), *y = BN_new();
  EC_GROUP_get_curve(group, x, 0, y, 0);
  from_bignum(prime, x);
  from_bignum(order, EC_GROUP_get0_order(group));
  B = from_integer(from_bignum(u, y));
  EC_POINT_get_affine_coordinates(group, EC_GROUP_get0_generator(group), x, y, 0);
  point base = {AFFINE, from_integer(from_bignum(u, x)), from_integer(from_bignum(v, y)), ONE};
  BN_free(x); BN_free(y);
  for (int j = 0; j < 2; j++) {
    odd_multiples(g_table[j], G_COUNT, base);
    for (int i = 0; i < G_COUNT; i++) normalize(g_table[j] + i);
    for (int i = 0; i < HALF; i++) dbl(&base);
  }

  gmp_randinit_default(rng);
  for (int i = 0; i < BATCH; i++) {
    mpz_inits(parsed[i].s, parsed[i].e, parsed[i].multiplier, NULL);
    sign(wide + i, 1, HONEST);
    sign(narrow + i, 0, HONEST);
  }
  if (argc > 1) { test(argv[1]); return 0; }

#ifndef TAPROOT
  fputs("The timings need -DTAPROOT and libsecp256k1.\n", stderr);
  return 1;
#else
  // The methods take turns, each on all 1,000 signatures, so that its tables are in the cache for most of a round.
  make_taproot();
  enum { SERIES = 3, EACH = 41, ROUNDS = SERIES * EACH, ROWS = 7 };
  static struct { const char *name; int count; double time[ROUNDS], fastest[SERIES]; } row[] = {
      {"Taproot check", BATCH}, {"521-bit challenge", BATCH}, {"521-bit challenge, half-size scalars", BATCH},
      {"256-bit challenge", BATCH}, {"521-bit challenge, batch of 1000", BATCH},
      {"Finding the half-size scalars", BATCH}, {"SHA-256 compression", 100000}};
  for (int round = 0; round < ROUNDS; round++)
    for (int j = 0; j < ROWS; j++) {
      double start = microseconds();
      if (j == 4) assert(batch_of(wide, BATCH, 1));
      else for (int i = 0; i < row[j].count; i++) {
        if (j == 0) assert(check_taproot(i));
        if (j == 1) assert(parse(parsed, wide + i, 1) && plain(parsed));
        if (j == 2) assert(parse(parsed, wide + i, 1) && half_size(parsed));
        if (j == 3) assert(parse(parsed, narrow + i, 0) && plain(parsed));
        if (j == 5) find_scale(parsed[i].e);  // as the batch left them
        if (j == 6) compress();
      }
      row[j].time[round] = (microseconds() - start) / row[j].count;
    }
  printf("Microseconds each in %d rounds, and the fastest time over that of a Taproot check in each third of them\n", ROUNDS);
  printf("%-38s %9s %9s\n", "", "fastest", "median");
  for (int j = 0; j < ROWS; j++) {
    for (int k = 0; k < SERIES; k++) {
      qsort(row[j].time + k * EACH, EACH, sizeof(double), rising);
      row[j].fastest[k] = row[j].time[k * EACH];
    }
    qsort(row[j].time, ROUNDS, sizeof(double), rising);
    printf("%-38s %9.4g %9.4g", row[j].name, row[j].time[0], row[j].time[ROUNDS / 2]);
    for (int k = 0; k < SERIES; k++) printf(" %9.3g", row[j].fastest[k] / row[0].fastest[k]);
    puts("");
  }
#endif
}
