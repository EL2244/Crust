/* ML-DSA with changed keys and signatures. A changed signature is almost always invalid for the same reason, a wrong commitment hash.
 * Because the commitment does not depend on the challenge under t1 = 0, this file can compute the hash for any z and any bytes of hints,
 * as a verifier without checks would. That leaves the decision to the checks. */
#define CORPUS "tests/fuzz/dsa.txt"
#include "fuzz.h"
enum { Q = 8380417 };
typedef struct { int k, l, eta, beta, omega, tilde, bits, gamma2; } parameters;

/* FIPS 204, Algorithms 41 and 42, the latter for back = 1 */
static void ntt(int64_t *w, int back) {
  static int64_t zeta[256];
  if (!zeta[0])
    for (int i = 0, z = 1; i < 256; i++, z = (int)(z * 1753ll % Q))
      zeta[(i * 0x0202020202ull & 0x010884422010ull) % 1023] = z; /* bit reversal, as in Anderson's Bit Twiddling Hacks */
  for (int step = 0, m = back ? 256 : 0; step < 8; step++)
    for (int n = back ? 1 << step : 128 >> step, start = 0; start < 256; start += 2 * n)
      for (int64_t z = zeta[back ? --m : ++m], j = start; j < start + n; j++) {
        int64_t a = w[j], b = back ? w[j + n] : z * w[j + n] % Q;
        w[j] = (a + b) % Q, w[j + n] = back ? (b - a + Q) * z % Q : (a - b + Q) % Q;
      }
  for (int j = 0; back && j < 256; j++)
    w[j] = w[j] * 8347681 % Q;
}

/* The commitment hash for UseHint(h, A z) */
static void commit(parameters P, uint8_t *sig, const uint8_t *rho, const uint8_t *mu) {
  static int64_t z[7][256], w[256];
  uint8_t w1[1024] = {0}, stream[1008], *h = sig + P.tilde + 32 * P.bits * P.l;
  int m = (Q - 1) / (2 * P.gamma2);
  for (int j = 0; j < P.l; ntt(z[j++], 0))
    for (int i = 0; i < 256; i++)
      z[j][i] = (Q + (1 << (P.bits - 1)) - get(sig + P.tilde, 256 * j + i, P.bits)) % Q;
  for (int r = 0, next = 0; r < P.k; r++) {
    uint8_t hint[256] = {0};
    memset(w, 0, sizeof w);
    for (int j = 0; j < P.l; j++) {
      hash(SHAKE128, stream, 1008, rho, 32, (uint8_t[]){j, r}, 2);
      for (int i = 0, at = 0, a; i < 256; at++)
        if ((a = get(stream, at, 24) & 0x7fffff) < Q)
          w[i] = (w[i] + a * z[j][i]) % Q, i++;
    }
    ntt(w, 1);
    for (; next < h[P.omega + r] && next < P.omega + P.k; next++)
      hint[h[next]] = 1;
    for (int i = 0; i < 256; i++) { /* Algorithms 36 and 40 */
      int low = w[i] % (2 * P.gamma2), high;
      low -= low > P.gamma2 ? 2 * P.gamma2 : 0;
      high = (w[i] - low) / (2 * P.gamma2);
      if (high == m)
        high = 0, low--;
      set(w1, 256 * r + i, m == 44 ? 6 : 4, hint[i] ? (high + (low > 0 ? 1 : m - 1)) % m : high);
    }
  }
  hash(SHAKE256, sig, P.tilde, mu, 64, w1, (m == 44 ? 192 : 128) * P.k);
}

/* Half of the inputs get other hints, often the maximum possible number; one count may be off by one. */
static void hints(parameters P, uint8_t *h) {
  int first = number(1), count = 0;
  for (int r = 0; first & 1 && r < P.k; r++)
    count += number(1) % 64, h[P.omega + r] = count = count < P.omega ? count : P.omega;
  for (int i = 0; first & 1 && i < P.omega; i++)
    h[i] = i < count ? first / 2 + i : 0;
  made[changes++] = OTHER + (h[P.omega + P.k - 1] == P.omega) + (h[P.omega + P.k - 2] == P.omega);
  first = number(1), h[P.omega + first / 3 % P.k] += (first + 1) % 3 - 1;
}

/* Whether z is near the mask of one of the first 1024 attempts, after which this library gives up */
static int early(parameters P, const uint8_t *sig, const uint8_t *sk, const uint8_t *mu, const uint8_t *rnd) {
  uint8_t seed[128], y[40];
  memcpy(seed, sk + 32, 32), memcpy(seed + 32, rnd, 32), hash(SHAKE256, seed, 64, seed, 64, mu, 64);
  for (int n = 0, near; n < 1024; n++) {
    hash(SHAKE256, y, 40, seed, 64, (uint8_t[]){n * P.l, n * P.l >> 8}, 2);
    for (near = 0; near < 16 && abs((int)get(y, near, P.bits) - (int)get(sig + P.tilde, near, P.bits)) < 256;)
      near++;
    if (near == 16)
      return 1;
  }
  return 0;
}

/* The challenge of an attempt does not depend on s1, s2 or t0. Sets the coefficients of one of them that enter a chosen coefficient of the
 * product with the challenge of sig, so that it comes as close to a chosen value as their range permits. */
static void aim(parameters P, uint8_t *sk, const part *parts, const uint8_t *sig) {
  uint8_t stream[272];
  int c[256] = {0}, which = number(1) % 2 + 1, tau = P.beta / P.eta, sign = number(1) & 1 ? 1 : -1, value = P.gamma2 + number(1) % 5 - 2;
  part x = parts[which];
  int at = number(2) % x.count, j = at % 256, most = which == 1 ? P.eta : 4096;
  hash(SHAKE256, stream, 272, sig, P.tilde, 0, 0);
  for (int i = 256 - tau, next = 8, k; i < 256; i++) { /* Algorithm 29 */
    while ((k = stream[next++]) > i)
      ;
    c[i] = c[k], c[k] = 1 - 2 * (int)get(stream, i + tau - 256, 1);
  }
  value = number(1) & 1 ? value : Q;
  for (int i = 0; i < 256; i++) {
    int s = sign * c[i] * (j < i ? -1 : 1), a = most - (which == 2 && s < 0);
    if (!s)
      continue;
    a = a < value ? a : value, value -= a;
    set(sk + x.at, at - j + (j - i + 256) % 256, x.bits, most - s * a);
  }
  made[changes++] = OTHER + 4 * which + 2 * (sign > 0) + !value;
}

/* mu, plus whether it is defined */
static int digest(uint8_t mu[64], in tr, int domain, in c, size_t cn, in m, size_t n) {
  uint8_t start[66 + 258];
  memcpy(start, tr, 64), start[64] = (uint8_t)domain, start[65] = (uint8_t)cn, memcpy(start + 66, c, cn);
  hash(SHAKE256, mu, 64, start, 66 + cn, m, n);
  return result(cn < 256 && (domain == 0 || domain == 1), mu, 64, 0, 0);
}

#define DSA(N, K, L, ETA, BETA, OMEGA, BITS, GAMMA2)                                                                    \
  static void dsa##N(void) {                                                                                            \
    enum { PK = FASTPQ_MLDSA##N##_PK, SK = FASTPQ_MLDSA##N##_SK, SIG = FASTPQ_MLDSA##N##_SIG, H = SIG - OMEGA - K };    \
    enum { S = ETA == 2 ? 3 : 4, TILDE = H - 32 * BITS * L, GAMMA1 = 1 << (BITS - 1) };                                 \
    static const parameters P = {K, L, ETA, BETA, OMEGA, TILDE, BITS, GAMMA2};                                          \
    static const part of_sk[] = {{0, 128, 8, {0, 1, 128, 255}, 0}, {128, 256 * (K + L), S, {0, ETA, 7, 2 * ETA}, 0},    \
                                 {128 + 32 * S * (K + L), 256 * K, 13, {0, 1, 4096, 8191}, 0}};                         \
    static const part of_pk[] = {{0, 32, 8, {0, 1, 128, 255}, 0}, {32, 256 * K, 10, {0, 1, 512, 1023}, 0}};             \
    static const part of_sig[] = {{0, TILDE, 8, {0, 1, 128, 255}, 0},                                                   \
                                  {TILDE, 256 * L, BITS, {BETA, 0, GAMMA1, 2 * GAMMA1 - BETA}, 0},                      \
                                  {H, OMEGA + K, 8, {0, 1, 128, 255}, 0},                                               \
                                  {H + OMEGA, K, 8, {0, OMEGA - K + 2, OMEGA, 255}, 0}};                                \
    uint8_t seed[32], rnd[32], pk[PK], sk[SK], sig[SIG], tr[64], mu[64], m[1024], c[258], *a, *b;                       \
    fastpq_mldsa##N##_signer *s;                                                                                        \
    fastpq_mldsa##N##_verifier *v;                                                                                      \
    unsigned mode = number(1), domain = mode & 7 ? 0 : number(4) >> (mode >> 3 & 31);                                   \
    size_t n = number(2) % 1024, cn = number(2) % 258;                                                                  \
    text(seed, 32), text(rnd, 32), text(m, n), text(c, cn);                                                             \
    CHECK(DSA_KEYGEN(N, pk, sk, seed) == 1), result(1, pk, PK, sk, SK);                                                 \
    if (mode & 64)                                                                                                      \
      EACH CHECK(fastpq_mldsa##N##_keygen(cpu, a = OUT(0, PK), b = OUT(1, SK), IN(2, seed, 32)) && !memcmp(a, pk, PK) && !memcmp(b, sk, SK)); \
    int changed = mode & 64 && change(sk, of_sk, 3, 0), formed = digest(mu, sk + 64, (int)domain, c, cn, m, n), fits = 1; \
    for (size_t i = 0; i < 256 * (K + L); i++)                                                                          \
      fits &= get(sk + 128, i, S) <= 2 * ETA;                                                                           \
    if (fits && mode & 64 && number(1) % 4 == 1 && DSA_SIGN(N, sig, sk, mu, rnd))                                       \
      aim(P, sk, of_sk, sig), changed = 1;                                                                              \
    int ok = fits && DSA_SIGN(N, sig, sk, mu, rnd) && (!changed || early(P, sig, sk, mu, rnd));                         \
    CHECK(result(ok, sig, SIG, 0, 0) || changed);                                                                       \
    EACH {                                                                                                              \
      GIVES(fastpq_mldsa_mu(cpu, a = OUT(0, 64), IN(1, sk + 64, 64), (int)domain, IN(2, c, cn), cn, IN(3, m, n), n), formed, a, mu, 64); \
      if (!(mode & 64))                                                                                                 \
        continue;                                                                                                       \
      GIVES(fastpq_mldsa##N##_sign_mu(cpu, a = OUT(0, SIG), IN(1, sk, SK), IN(2, mu, 64), IN(3, rnd, 32)), ok, a, sig, SIG); \
      if (changed)                                                                                                      \
        PREPARES(fastpq_mldsa##N##_prepare_sk(cpu, KEY(4, s), IN(1, sk, SK)), fits, 4);                                 \
      else                                                                                                              \
        PREPARES(fastpq_mldsa##N##_keygen_prepared(cpu, b = OUT(5, PK), KEY(4, s), IN(1, seed, 32)) && !memcmp(b, pk, PK), 1, 4); \
      GIVES(fastpq_mldsa##N##_sign_prepared_mu(a = OUT(0, SIG), s, IN(2, mu, 64), IN(3, rnd, 32)), ok, a, sig, SIG);    \
      if (domain)                                                                                                       \
        continue;                                                                                                       \
      GIVES(fastpq_mldsa##N##_sign(cpu, a = OUT(0, SIG), IN(1, sk, SK), IN(2, m, n), n, IN(3, c, cn), cn, IN(6, rnd, 32)), ok && formed, a, sig, SIG); \
      GIVES(fastpq_mldsa##N##_sign_prepared(a = OUT(0, SIG), s, IN(2, m, n), n, IN(3, c, cn), cn, IN(6, rnd, 32)), ok && formed, a, sig, SIG); \
    }                                                                                                                   \
    if (!ok) {                                                                                                          \
      changes = fits ? 0 : changes; /* giving up is slow, so the corpus needs it once */                                \
      outcome(K / 2 - 2, (unsigned)fits);                                                                               \
      return;                                                                                                           \
    }                                                                                                                   \
    if (mode & 128)                                                                                                     \
      memset(pk + 32, 0, PK - 32), hints(P, sig + H);                                                                   \
    change(pk, of_pk, 2, 1), change(sig, of_sig, 4, 2);                                                                 \
    hash(SHAKE256, tr, 64, pk, PK, 0, 0), digest(mu, tr, (int)domain, c, cn, m, n);                                     \
    if (mode & 128)                                                                                                     \
      commit(P, sig, pk, mu);                                                                                           \
    if (number(1) % 4 == 1)                                                                                             \
      change(sig, of_sig, 1, 3);                                                                                        \
    int valid = DSA_VERIFY(N, pk, sig, mu);                                                                             \
    EACH {                                                                                                              \
      PREPARES(fastpq_mldsa##N##_prepare_pk(cpu, KEY(0, v), IN(1, pk, PK)), 1, 0);                                      \
      CHECK(fastpq_mldsa##N##_verify_mu(cpu, IN(1, pk, PK), IN(2, sig, SIG), IN(3, mu, 64)) == valid);                  \
      CHECK(fastpq_mldsa##N##_verify_prepared_mu(v, IN(2, sig, SIG), IN(3, mu, 64)) == valid);                          \
      if (domain)                                                                                                       \
        continue;                                                                                                       \
      CHECK(fastpq_mldsa##N##_verify(cpu, IN(1, pk, PK), IN(2, sig, SIG), IN(3, m, n), n, IN(4, c, cn), cn) == (valid && formed)); \
      CHECK(fastpq_mldsa##N##_verify_prepared(v, IN(2, sig, SIG), IN(3, m, n), n, IN(4, c, cn), cn) == (valid && formed)); \
    }                                                                                                                   \
    outcome(K / 2 - 2, 2 + valid + (mode >> 6 & 2));                                                                    \
  }
DSA(44, 4, 4, 2, 78, 80, 18, (Q - 1) / 88) DSA(65, 6, 5, 4, 196, 55, 20, (Q - 1) / 32) DSA(87, 8, 7, 2, 120, 75, 20, (Q - 1) / 32)

static void run(void) { (void (*[])(void)){dsa44, dsa65, dsa87}[number(1) % 3](); }
