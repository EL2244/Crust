// The ordinary trial Dec and the two-stage trial Dec* for one account, in portable C.
//   ./trial test     checks ML-KEM-1024 against OpenSSL, and Dec* against Dec
//   ./trial time     times both trials on ciphertexts for somebody else
// With TRIALS_ONLY the file has no tests and needs no OpenSSL.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifndef TRIALS_ONLY
#include <openssl/core_names.h>
#include <openssl/evp.h>
#endif

typedef uint8_t u8;
enum { Q = 3329, K = 4, G = 8, CT = 1568, C = CT + 32 + 16 };

// Keccak
static uint64_t rol(uint64_t x, int n) { return x << n | x >> (-n & 63); }
static void keccak(uint64_t a[25]) {
  static const uint64_t rc[24] = {
    1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080,
    0x80000001, 0x8000000080008008};
  static const int rho[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  for (int r = 0; r < 24; r++) {
    uint64_t b[25], c[5];
    _Pragma("unroll") for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    _Pragma("unroll") for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i / 5;
      b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[i] ^ c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1), rho[i]);
    }
    _Pragma("unroll") for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i - x;
      a[i] = b[i] ^ (~b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
    }
    a[0] ^= rc[r];
  }
}
static void sponge(u8 *out, size_t n, size_t rate, u8 pad, const u8 *in, size_t len) {
  uint64_t a[25] = {0};
  u8 *s = (u8 *)a;
  for (; len >= rate; in += rate, len -= rate) {
    for (size_t i = 0; i < rate; i++) s[i] ^= in[i];
    keccak(a);
  }
  for (size_t i = 0; i < len; i++) s[i] ^= in[i];
  s[len] ^= pad;
  s[rate - 1] ^= 0x80;
  for (;; out += rate, n -= rate) {
    keccak(a);
    memcpy(out, s, n < rate ? n : rate);
    if (n <= rate) return;
  }
}
static void shake256(u8 *out, size_t n, const u8 *in, size_t len) { sponge(out, n, 136, 0x1f, in, len); }

// Polynomials modulo q. The transforms are those of FIPS 203, with products by public constants in the manner of Shoup.
typedef struct { int16_t c[256]; } Poly;
// A public z with |z| < q/2 comes with w, the integer nearest 2^16 z / q. Then times(a, z, w) is a z modulo q,
// above -q |a| / 2^17 and below q (1 + |a| / 2^17).
static int16_t times(int16_t a, int16_t z, int16_t w) { return a * z - Q * (int16_t)(a * w >> 16); }
static int16_t fold(int16_t a) { return times(a, 1, 20); }  // of size below 1.16 q
static int16_t lift(int16_t x) {  // for x >= -5 q; 40318 / 2^27 stands for 1/q, exactly below 2^16
  uint16_t u = x + 5 * Q;
  return u - Q * (uint16_t)((uint16_t)(u * 40318u >> 16) >> 11);
}
typedef struct { int16_t z[256], w[256]; } Roots;
static Roots layer[7], gammas;  // layer[l]: 128 roots for ntt, then 128 for intt; gammas: 1, gamma_0, 1, gamma_1, ...
static void put(Roots *t, int i, int z) {  // z in [0, q)
  int up = z > Q / 2;
  t->z[i] = z - up * Q, t->w[i] = (z * 65536 + Q / 2) / Q - up * 65536;
}
static void tables(void) {
  int zeta[128];  // 17^BitRev7(i)
  for (int e = 0, z = 1; e < 128; e++, z = z * 17 % Q) {
    int i = 0;
    for (int b = 0; b < 7; b++) i |= (e >> b & 1) << (6 - b);
    zeta[i] = z, put(&gammas, 2 * i, 1), put(&gammas, 2 * i + 1, z * z % Q * 17 % Q);
  }
  for (int l = 0; l < 7; l++)
    for (int i = 0, n = 1 << l; i < 128; i++)
      put(&layer[l], i, zeta[n + i % n]), put(&layer[l], 128 + i, zeta[2 * n - 1 - i % n] * (l == 4 ? 3303 : 1) % Q);
}
// Every pass of ntt pairs x[i] with x[i + 128] and rotates the eight bits of the index left, so eight passes restore
// the order. A layer takes a size B to at most 1.026 B + q: from q to below 8.8 q. The result is below 1.16 q.
static void ntt(Poly *p) {
  int16_t t[256];
  _Pragma("unroll") for (int l = 0; l < 8; l++) {
    int16_t *x = l & 1 ? t : p->c, *y = l & 1 ? p->c : t;
    for (int i = 0; i < 128; i++) {
      int16_t a = x[i], b = x[i + 128];
      if (l < 7) b = times(b, layer[l].z[i], layer[l].w[i]);
      y[2 * i] = l < 7 ? a + b : fold(a), y[2 * i + 1] = l < 7 ? a - b : fold(b);
    }
  }
}
// The passes in reverse. Sums double: 1.05 q grows to 8.4 q by l = 4, where all words take the factor 1/128 = 3303 = -26
// and fall below 1.22 q; that grows to 9.76 q < 2^15 by l = 1, where all fall below 1.25 q. The result is below 2.5 q.
static void intt(Poly *p) {
  int16_t t[256];
  _Pragma("unroll") for (int l = 7; l >= 0; l--) {
    int16_t *x = l & 1 ? p->c : t, *y = l & 1 ? t : p->c;
    for (int i = 0; i < 128; i++) {
      int16_t a = x[2 * i], b = x[2 * i + 1], s = a + b;
      y[i] = l == 7 ? a : l == 4 ? times(s, -26, -512) : l == 1 ? fold(s) : s;
      y[i + 128] = l == 7 ? b : times(b - a, layer[l].z[128 + i], layer[l].w[128 + i]);
    }
  }
}
// x is below 8 * 4096 * 1.16 q < 2^27. Its high part counts 4096 = 767 each; the sum is below 8260, its fold below 1.05 q.
static int16_t narrow(int32_t x) { return fold(times(x >> 12, 767, 15099) + (x & 4095)); }
static void dot(Poly *o, const Poly *a, const Poly *b) {
  int32_t even[128] = {0}, odd[128] = {0};
  for (int r = 0; r < K; r++) {
    const int16_t *x = a[r].c, *y = b[r].c;
    int16_t g[256];
    for (int i = 0; i < 256; i++) g[i] = times(y[i], gammas.z[i], gammas.w[i]);
    for (int i = 0; i < 128; i++)
      even[i] += x[2 * i] * g[2 * i] + x[2 * i + 1] * g[2 * i + 1], odd[i] += x[2 * i] * y[2 * i + 1] + x[2 * i + 1] * y[2 * i];
  }
  for (int i = 0; i < 128; i++) o->c[2 * i] = narrow(even[i]), o->c[2 * i + 1] = narrow(odd[i]);
}
static void noise(Poly *p, const u8 seed[32], u8 n) {
  u8 in[33], b[128];
  memcpy(in, seed, 32), in[32] = n;
  shake256(b, 128, in, 33);
  for (int i = 0; i < 256; i++) {
    int x = b[i / 2] >> 4 * (i & 1);
    p->c[i] = (x & 1) + (x >> 1 & 1) - (x >> 2 & 1) - (x >> 3 & 1);
  }
}
static void pack(u8 *out, const int16_t *f, int d) {
  uint32_t acc = 0;
  for (int i = 0, n = 0; i < 256; i++)
    for (acc |= (uint32_t)f[i] << n, n += d; n >= 8; n -= 8, acc >>= 8) *out++ = acc;
}
static void compress(u8 *out, const Poly *p, int d) {
  int16_t f[256];  // 2580335 / 2^33 stands for 1/q, exactly on this range
  for (int i = 0; i < 256; i++) f[i] = ((((uint64_t)lift(p->c[i]) << d) + Q / 2) * 2580335 >> 33) & ((1 << d) - 1);
  pack(out, f, d);
}
static void decompress(Poly *p, const u8 *in, int d) {
  uint32_t acc = 0;
  for (int i = 0, n = 0; i < 256; i++, acc >>= d, n -= d) {
    for (; n < d; n += 8) acc |= (uint32_t)*in++ << n;
    p->c[i] = ((acc & ((1 << d) - 1)) * Q + (1 << (d - 1))) >> d;
  }
}

// ML-KEM-1024 (FIPS 203), with the matrix kept expanded
typedef struct { Poly at[K][K], t[K]; u8 h[32]; } Public;
typedef struct { Poly s[K]; u8 z[32]; } Secret;
static void keygen(Public *pk, Secret *sk, u8 ek[CT], const u8 seed[64]) {
  u8 in[34], g[64], b[5 * 168];
  Poly row[K], e;
  memcpy(in, seed, 32), in[32] = K;
  sponge(g, 64, 72, 6, in, 33);
  memcpy(sk->z, seed + 32, 32), memcpy(in, g, 32);
  for (int i = 0; i < K; i++) noise(&sk->s[i], g + 32, i), ntt(&sk->s[i]);
  for (int i = 0; i < K; i++) {
    for (int j = 0; j < K; j++) {
      in[32] = j, in[33] = i;
      sponge(b, sizeof b, 168, 0x1f, in, 34);
      for (int n = 0, x = 0; n < 256; x += 3) {
        int u = b[x] | (b[x + 1] & 15) << 8, v = b[x + 1] >> 4 | b[x + 2] << 4;
        if (u < Q) row[j].c[n++] = u;
        if (v < Q && n < 256) row[j].c[n++] = v;
      }
      pk->at[j][i] = row[j];
    }
    dot(&pk->t[i], row, sk->s), noise(&e, g + 32, K + i), ntt(&e);
    for (int n = 0; n < 256; n++) pk->t[i].c[n] = lift(pk->t[i].c[n] + e.c[n]);
    pack(ek + 384 * i, pk->t[i].c, 12);
  }
  memcpy(ek + 384 * K, g, 32);
  sponge(pk->h, 32, 136, 6, ek, CT);
}
static void encrypt(u8 ct[CT], const Public *pk, const u8 m[32], const u8 r[32]) {
  Poly y[K], u, e;
  for (int i = 0; i < K; i++) noise(&y[i], r, i), ntt(&y[i]);
  for (int i = 0; i <= K; i++) {
    dot(&u, i < K ? pk->at[i] : pk->t, y), intt(&u), noise(&e, r, K + i);
    for (int n = 0; n < 256; n++) u.c[n] += e.c[n];
    if (i == K)
      for (int n = 0; n < 256; n++) u.c[n] += -(m[n / 8] >> n % 8 & 1) & (Q + 1) / 2;
    compress(ct + 352 * i, &u, i < K ? 11 : 5);
  }
}
typedef struct { Poly u[K], v; } Parsed;  // the part of decryption that needs no key
static void parse(Parsed *p, const u8 ct[CT]) {
  for (int i = 0; i < K; i++) decompress(&p->u[i], ct + 352 * i, 11), ntt(&p->u[i]);
  decompress(&p->v, ct + 352 * K, 5);
}
static void decrypt(u8 m[32], const Secret *sk, const Parsed *p) {
  Poly w;
  dot(&w, sk->s, p->u), intt(&w);
  for (int n = 0; n < 256; n++) w.c[n] = p->v.c[n] - w.c[n];
  compress(m, &w, 1);
}
static void derive(u8 kr[64], const u8 m[32], const u8 h[32]) {
  u8 in[64];
  memcpy(in, m, 32), memcpy(in + 32, h, 32);
  sponge(kr, 64, 72, 6, in, 64);
}
static u8 same(const u8 *a, const u8 *b, size_t n) {  // 0xff if equal, else 0
  uint32_t d = 0;
  for (size_t i = 0; i < n; i++) d |= a[i] ^ b[i];
  return (d - 1) >> 8;
}
static void pick(void *to, const void *from, size_t n, u8 mask) {
  u8 *a = to;
  const u8 *b = from;
  __asm__("" : "+r"(mask));
  for (size_t i = 0; i < n; i++) a[i] ^= mask & (a[i] ^ b[i]);
}
static void encaps(u8 key[32], u8 ct[CT], const Public *pk, const u8 m[32]) {
  u8 kr[64];
  derive(kr, m, pk->h), encrypt(ct, pk, m, kr + 32), memcpy(key, kr, 32);
}
static void decaps(u8 key[32], const Public *pk, const Secret *sk, const u8 ct[CT]) {
  Parsed p;
  u8 m[32], good[32], again[CT], in[32 + CT];
  parse(&p, ct), decrypt(m, sk, &p), encaps(good, again, pk, m);
  memcpy(in, sk->z, 32), memcpy(in + 32, ct, CT);
  shake256(key, 32, in, sizeof in);
  pick(key, good, 32, same(again, ct, CT));
}

// The wrapper. SHAKE256 under a one-byte tag stands for its hashes.
typedef struct { u8 dt[32]; Public pk[G]; Secret sk[G]; } Account;
static void hash(u8 *out, size_t n, u8 tag, const u8 *a, size_t la, const u8 *b, size_t lb) {
  u8 in[120] = {tag};
  memcpy(in + 1, a, la), memcpy(in + 1 + la, b, lb);
  shake256(out, n, in, 1 + la + lb);
}
static void account(Account *w, const u8 dt[32]) {
  u8 seed[64], ek[CT];
  memcpy(w->dt, dt, 32);
  for (u8 j = 0; j < G; j++) hash(seed, 64, 'k', dt, 32, &j, 1), keygen(&w->pk[j], &w->sk[j], ek, seed);
}
static u8 scope(const u8 dt[32], const u8 d[16]) { u8 s; hash(&s, 1, 's', dt, 32, d, 16); return s % G; }
static void coin(u8 m[32], const u8 dt[32], const u8 mu[32], const u8 ad[32], const u8 d[16]) {
  u8 rest[80];
  memcpy(rest, ad, 32), memcpy(rest + 32, d, 16);
  hash(rest + 48, 32, 't', dt, 32, d, 16);  // the address's tag sg
  hash(m, 32, 'c', mu, 32, rest, 80);
}
static void mask(u8 *out, const u8 *in, size_t n, u8 tag, const u8 key[32], const u8 ad[32]) {
  u8 pad[32];
  hash(pad, n, tag, key, 32, ad, 32);
  for (size_t i = 0; i < n; i++) out[i] = in[i] ^ pad[i];
}
static void enc(u8 c[C], const Account *w, int j, const u8 d[16], const u8 mu[32], const u8 ad[32]) {
  u8 m[32], key[32];
  coin(m, w->dt, mu, ad, d), encaps(key, c, &w->pk[j], m);
  mask(c + CT, mu, 32, 'w', key, ad), mask(c + CT + 32, d, 16, 'x', mu, ad);
}
typedef struct { u8 mu[32], d[16], m[32]; } Unwound;
static void unwind(Unwound *o, const u8 dt[32], const u8 key[32], const u8 c[C], const u8 ad[32]) {
  mask(o->mu, c + CT, 32, 'w', key, ad), mask(o->d, c + CT + 32, 16, 'x', o->mu, ad);
  coin(o->m, dt, o->mu, ad, o->d);
}

// Both trials return 0xff and write (mu, d) if they accept, and otherwise return 0 and write zeros.
static u8 dec(u8 out[48], const Account *w, const u8 c[C], const u8 ad[32]) {
  u8 found = 0;
  memset(out, 0, 48);
  for (u8 j = 0; j < G; j++) {
    Unwound o;
    u8 key[32], key2[32], ct[CT];
    decaps(key, &w->pk[j], &w->sk[j], c), unwind(&o, w->dt, key, c, ad), encaps(key2, ct, &w->pk[j], o.m);
    u8 s = scope(w->dt, o.d), ok = same(&s, &j, 1) & same(key, key2, 32) & same(ct, c, CT) & ~found;
    pick(out, &o, 48, ok), found |= ok;
  }
  return found;
}
static u8 staged(u8 out[48], const Account *w, const u8 c[C], const u8 ad[32]) {
  static Public pk;
  Parsed p;
  Unwound sel = {0};
  u8 passed = 0, index = 0, kr[64], r[32] = {0}, ct[CT];
  parse(&p, c), pk = w->pk[0];
  for (u8 j = 0; j < G; j++) {
    Unwound o;
    u8 m[32];
    decrypt(m, &w->sk[j], &p), derive(kr, m, w->pk[j].h), unwind(&o, w->dt, kr, c, ad);
    u8 pass = same(m, o.m, 32) & ~passed;
    pick(&sel, &o, sizeof o, pass), pick(r, kr + 32, 32, pass), pick(&index, &j, 1, pass);
    pick(&pk, &w->pk[j], sizeof pk, pass), passed |= pass;
  }
  encrypt(ct, &pk, sel.m, r);
  u8 s = scope(w->dt, sel.d), ok = passed & same(&s, &index, 1) & same(ct, c, CT);
  memset(out, 0, 48), pick(out, &sel, 48, ok);
  return ok;
}

static void fill(u8 *p, size_t n) { while (n--) *p++ = rand(); }
static void sample(u8 c[C], u8 ad[32], const Account *w, const Account *other, int kind) {
  u8 d[16], mu[32];
  fill(d, 16), fill(mu, 32), fill(ad, 32);
  if (kind == 4) w = other;
  enc(c, w, (scope(w->dt, d) + (kind == 3)) % G, d, mu, ad);
  if (kind == 1) c[rand() % CT] ^= 1 << rand() % 8;
  if (kind == 2) c[CT + rand() % 48] ^= 1 << rand() % 8;
  if (kind == 5) memset(mu, 0, 32), encrypt(c, &w->pk[0], mu, mu);  // what stage 2 computes if no key passes
}

#ifndef TRIALS_ONLY
static const char *kinds[] = {"valid", "one bit of ct flipped", "one bit of w or x flipped", "another key of the account", "another account",
                              "the dummy's ciphertext"};
static int against_openssl(void) {
  static Public pk;
  Secret sk;
  u8 seed[64], m[32], ek[CT], ek2[CT], ct[CT], ct2[CT], key[32], key2[32], bad[32], bad2[32];
  size_t n = CT, nk = 32;
  EVP_PKEY *k = 0;
  fill(seed, 64), fill(m, 32);
  keygen(&pk, &sk, ek, seed), encaps(key, ct, &pk, m);
  OSSL_PARAM ps[] = {OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ML_KEM_SEED, seed, 64), OSSL_PARAM_END};
  OSSL_PARAM pm[] = {OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_IKME, m, 32), OSSL_PARAM_END};
  EVP_PKEY_CTX *x = EVP_PKEY_CTX_new_from_name(0, "ML-KEM-1024", 0);
  EVP_PKEY_keygen_init(x), EVP_PKEY_CTX_set_params(x, ps), EVP_PKEY_generate(x, &k);
  EVP_PKEY_get_raw_public_key(k, ek2, &n), EVP_PKEY_CTX_free(x);
  x = EVP_PKEY_CTX_new(k, 0);
  EVP_PKEY_encapsulate_init(x, pm), EVP_PKEY_encapsulate(x, ct2, &n, key2, &nk);
  int ok = !memcmp(ek, ek2, CT) && !memcmp(ct, ct2, CT) && !memcmp(key, key2, 32);
  decaps(key2, &pk, &sk, ct), ok &= !memcmp(key, key2, 32);
  ct[rand() % CT] ^= 1;  // both must return the same rejection key
  decaps(bad, &pk, &sk, ct), EVP_PKEY_decapsulate_init(x, 0), EVP_PKEY_decapsulate(x, bad2, &nk, ct, CT);
  EVP_PKEY_CTX_free(x), EVP_PKEY_free(k);
  return ok && !memcmp(bad, bad2, 32);
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

int main(int argc, char **argv) {
  static Account w, other;
  u8 dt[32], c[C], ad[32], a[48], b[48];
  const char *mode = argc > 1 ? argv[1] : "test";
  tables();
  do fill(dt, 32); while (scope(dt, (u8[16]){0}));  // so that only the pass bit refuses the dummy's ciphertext
  account(&w, dt), fill(dt, 32), account(&other, dt);
  if (!strcmp(mode, "test")) {
    int n = 0;
    for (int i = 0; i < 200; i++) n += against_openssl();
    printf("ML-KEM-1024 agrees with OpenSSL on %d of 200 keys\n", n);
    for (int kind = 0; kind < 6; kind++) {
      int agree = 0, accepted = 0;
      for (int i = 0; i < 200; i++) {
        sample(c, ad, &w, &other, kind);
        u8 x = dec(a, &w, c, ad), y = staged(b, &w, c, ad);
        agree += x == y && !memcmp(a, b, 48), accepted += y & 1;
      }
      printf("%s: the trials agree on %d of 200, and accept %d\n", kinds[kind], agree, accepted);
      if (agree != 200 || accepted != (kind ? 0 : 200)) return 1;
    }
    return n != 200;
  } else {
    sample(c, ad, &w, &other, 4);
    for (int which = 0; which < 2; which++) {
      double best = 1e9;
      for (int run = 0; run < 20; run++) {
        double t = now();
        for (int i = 0; i < 200; i++) ad[0] += 1 + ((which ? staged : dec)(a, &w, c, ad) & 1);
        t = now() - t;
        if (t < best) best = t;
      }
      printf("%s: %.0f us per cell\n", which ? "Dec*" : "Dec", best * 1e6 / 200);
    }
  }
}
#endif
