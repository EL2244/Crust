/* Five forms of a small circuit over shared values modulo q that decides all tests of FIPS 204 before z opens, run in the clear beside a plain pass on the same nonce.
   exact_small_runs.py writes constants.h from _exact_constants.json, builds this file and reads its lines. It needs a little-endian machine.
   Use: MODE X N SEED FAULT [FILE]. The modes stand at the end of this file.
   A shared value is held as its true value. Branches of the circuit read only what open(), mul_open() and tests on them return.

   The circuit. A value is a bit, a product or an inner product. At each coefficient e is c s1 or c s2, and e0 is c t0. W is the window, 2^14 or 2^15.
   A residue test opens rho^2 (1 + 4 eps) phi for a fresh rho, a bit eps and a form phi that is never 0, and gives the shared bit "phi is a square". A public one has no eps
   and shows its result. A zero test opens its input times a fresh value. Ge(Y, theta) climbs the bits of Y from the lowest set bit of a public theta, by products on one bit
   and residue tests on several, as the rules in _exact_constants.json say.
   1. Bits b0 to b19 give U and y = U - gamma1 + 1. With a = U + 1 - 2^20 b19 the test on z fails exactly if |a + e| <= 196. Only a near coefficient, with b9 to b18 equal to b19, can fail.
   2. Put x = (q - 1)/2 - 16 w, which is 16 (gamma2 - LowBits(w)) + HighBits(w). Draw a slot R under q, a digit u under 16 and a mask m under W.
   3. Open D = x + u - 15 - R, and form wrap = Ge(R, q - D).
   4. A residue test gives the borrow neg of (R mod 16) - u - wrap. Put E = (R mod 16) - u - wrap + 16 neg.
   5. On a message open E, put w1 = (D + E + 15) mod 16, and hash. This is HighBits(w), but for some u where LowBits(w) = gamma2, and such a coefficient fails here and in FIPS 204.
   6. Test z, by placing, sorting or arcs.
   7. Open O = x + u - w1 + 16 e + 16 m. Compare V = O - 16 m with B1 = -3137, B2 = 3152 and the end B3 for hints, on the bits of m where O does not decide. V fails on [B1, B2).
   8. If all pass with at most 55 hints, open z.
   Placing builds the near coefficients into places that stay secret.
   P1. Draw b9 to b19 until they are not all equal.
   P2. 164 bits X give nu_j = [X < count_j] for j up to 41, where count_j is the binomial tail of the number of near coefficients.
   P3. Draw 45 places, drop repeats by zero tests and keep 41, or void the attempt.
   P4. One-hot vectors a_j (times nu_j) and b_j name place j. Their inner product over j marks a place as near, and sets b9 to b18 of U to b19 there.
   P5. Form powers of a mask zeta_j, and a nonzero r times further powers.
   P6. After the challenge select a' + e at place j, with a' = (U mod 512) + 1 - 512 b19, or 512 if nu_j = 0, and open it under zeta_j as o_j.
   P7. One inner product opens r sum_j I(o_j - zeta_j), where the polynomial I is 1 on [-196, 196] and 0 on the rest of [-707, 708].
   Sorting and arc tests are explained where they stand. Arcs on the low part take the place of u, m and step 7. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
typedef int64_t i64;
typedef uint32_t u32;
typedef uint8_t u8;
#include "constants.h"
#define Q 8380417
#define G1 524288
#define G2 261888
#define BETA 196

/* Planted faults. Each changes one line of the circuit, and a run with it must show mismatches. */
#define FAULTS(F) \
  F(NONE) F(B1_UP) F(B2_DOWN) F(B3_UP) F(B3_DOWN) F(NO_CELL_ZERO) F(NO_SHIFT) \
  F(WRAP_SKIPS_BITS) F(WRAP_OFF_BY_ONE) F(BORROW_NO_WRAP) F(STEP_SWAPPED) F(NO_BIT_SEVEN) F(Z_SHIFTED) F(PLACE_NO_COUNT) \
  F(SORT_NO_PARITY) F(NARROW_KEEPS_SLOT) F(NARROW_CORNERS) F(ARC_STARTS_EARLY) F(ARC_STARTS_LATE) F(ARC_ENDS_LATE) F(ARC_ENDS_EARLY) \
  F(ARC_SMALL_WEIGHT) F(ARC_DROPS_BLOCK) F(ZERO_FROM_THREE_BITS) F(HINT_UP) F(HINT_DOWN) F(PACK_23)
#define AS_NAME(x) x,
#define AS_TEXT(x) #x,
enum { FAULTS(AS_NAME) NFAULTS };
static const char *fault_name[] = {FAULTS(AS_TEXT)};
static int fault;
static void stop(const char *why) {
  fprintf(stderr, "%s\n", why);
  exit(2);
}

/* ---- 1. FIPS 204 in the clear */
static u64 rs[4];
static inline u64 rotl(u64 x, int k) { return x << k | x >> (64 - k); }
/* xoshiro256**, for all draws of the circuit, for messages and for seeds of keys */
static inline u64 rnd(void) {
  u64 r = rotl(rs[1] * 5, 7) * 9, t = rs[1] << 17;
  rs[2] ^= rs[0];
  rs[3] ^= rs[1];
  rs[1] ^= rs[2];
  rs[0] ^= rs[3];
  rs[2] ^= t;
  rs[3] = rotl(rs[3], 45);
  return r;
}
static inline u32 uniform_q(void) {
  for (;;) {
    u32 v = rnd() >> 41;
    if (v < Q) return v;
  }
}
static inline u32 md(i64 x) {
  x %= Q;
  return x < 0 ? x + Q : x;
}
static inline u32 mm(u64 a, u64 b) { return a * b % Q; }
static inline int cen(u32 x) { return x > Q / 2 ? (int)x - Q : (int)x; }
static u32 pw(u32 a, u64 e) {
  u32 r = 1;
  for (; e; e >>= 1, a = mm(a, a))
    if (e & 1) r = mm(r, a);
  return r;
}
/* Decompose */
static inline int high(u32 r, int *low) {
  int r0 = r % (2 * G2), r1;
  if (r0 > G2) r0 -= 2 * G2;
  if ((i64)r - r0 == Q - 1) {
    r1 = 0;
    r0--;
  } else r1 = (r - r0) / (2 * G2);
  if (low) *low = r0;
  return r1;
}
static inline int use_hint(int h, u32 r) {
  int r0, r1 = high(r, &r0);
  return !h ? r1 : r0 > 0 ? (r1 + 1) & 15 : (r1 + 15) & 15;
}
/* Keccak-f[1600], FIPS 202 sections 3.2 to 3.4. Lane (x, y) is s[x + 5 y]. */
#define EACH(i) _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++)
static void keccak(u64 *s) {
  static const unsigned char rho[5][5] = { /* [y][x] */
    {0, 1, 62, 28, 27}, {36, 44, 6, 55, 20}, {3, 10, 43, 25, 39}, {41, 45, 15, 21, 8}, {18, 2, 61, 56, 14}};
  static const u64 rc[24] = {
    0x0000000000000001u, 0x0000000000008082u, 0x800000000000808au, 0x8000000080008000u,
    0x000000000000808bu, 0x0000000080000001u, 0x8000000080008081u, 0x8000000000008009u,
    0x000000000000008au, 0x0000000000000088u, 0x0000000080008009u, 0x000000008000000au,
    0x000000008000808bu, 0x800000000000008bu, 0x8000000000008089u, 0x8000000000008003u,
    0x8000000000008002u, 0x8000000000000080u, 0x000000000000800au, 0x800000008000000au,
    0x8000000080008081u, 0x8000000000008080u, 0x0000000080000001u, 0x8000000080008008u,
  };
  for (int i = 0; i < 24; i++) {
    u64 b[25], c[5], d[5];
    EACH(x) c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
    EACH(x) d[x] = c[(x + 4) % 5] ^ (c[(x + 1) % 5] << 1 | c[(x + 1) % 5] >> 63);
    EACH(y) EACH(x) { /* theta, rho, pi */
      int u = (x + 3 * y) % 5, n = rho[x][u];
      u64 v = s[u + 5 * x] ^ d[u];
      b[x + 5 * y] = v << n | v >> (-n & 63);
    }
    EACH(y) EACH(x) s[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]); /* chi */
    s[0] ^= rc[i]; /* iota */
  }
}
#undef EACH
/* SHAKE256 at rate 136 and SHAKE128 at rate 168 */
static void shake(int rate, u8 *out, int on, const u8 *in, int n) {
  u64 s[25] = {0};
  u8 *p = (u8 *)s;
  int k = 0;
  for (int i = 0; i < n; i++) {
    p[k++] ^= in[i];
    if (k == rate) {
      keccak(s);
      k = 0;
    }
  }
  p[k] ^= 0x1f;
  p[rate - 1] ^= 0x80;
  keccak(s);
  k = 0;
  for (int i = 0; i < on; i++) {
    if (k == rate) {
      keccak(s);
      k = 0;
    }
    out[i] = p[k++];
  }
}
static void hash_w1(u8 *ct, const u8 *mu, const u8 *w1) {
  u8 in[64 + 768];
  memcpy(in, mu, 64);
  for (int i = 0; i < 768; i++) in[64 + i] = w1[2 * i] | w1[2 * i + 1] << 4;
  shake(136, ct, 48, in, 832);
}
static void sample_in_ball(int8_t *c, const u8 *ct) {
  u8 st[408];
  shake(136, st, 408, ct, 48);
  u64 sg;
  memcpy(&sg, st, 8);
  memset(c, 0, 256);
  int p = 8;
  for (int i = 207; i < 256; i++) {
    int j;
    do {
      if (p == 408) stop("SampleInBall ran out.");
      j = st[p++];
    } while (j > i);
    c[i] = c[j];
    c[j] = 1 - 2 * (sg & 1);
    sg >>= 1;
  }
}
static u32 zt[256];
static void ntt(u32 *a) {
  int k = 0;
  for (int l = 128; l; l >>= 1)
    for (int s = 0; s < 256; s += 2 * l) {
      u32 z = zt[++k];
      for (int j = s; j < s + l; j++) {
        u32 t = mm(z, a[j + l]);
        a[j + l] = a[j] >= t ? a[j] - t : a[j] + Q - t;
        a[j] = a[j] + t >= Q ? a[j] + t - Q : a[j] + t;
      }
    }
}
static void intt(u32 *a) {
  int k = 256;
  for (int l = 1; l < 256; l <<= 1)
    for (int s = 0; s < 256; s += 2 * l) {
      u32 z = Q - zt[--k];
      for (int j = s; j < s + l; j++) {
        u32 t = a[j], u = a[j + l];
        a[j] = t + u >= Q ? t + u - Q : t + u;
        a[j + l] = mm(z, t >= u ? t - u : t + Q - u);
      }
    }
  for (int j = 0; j < 256; j++) a[j] = mm(a[j], 8347681);
}
static u32 Ah[6][5][256], s1h[5][256], s2h[6][256], t0h[6][256], t1h[6][256];
static void times_A(u32 *out, const int *y) {
  static u32 yh[5][256];
  for (int j = 0; j < 5; j++) {
    for (int k = 0; k < 256; k++) yh[j][k] = md(y[256 * j + k]);
    ntt(yh[j]);
  }
  for (int i = 0; i < 6; i++) {
    for (int k = 0; k < 256; k++) {
      u64 s = 0;
      for (int j = 0; j < 5; j++) s += (u64)Ah[i][j][k] * yh[j][k];
      out[256 * i + k] = s % Q;
    }
    intt(out + 256 * i);
  }
}
static void pack(u8 *out, const int *v, int n, int width) {
  memset(out, 0, n * width / 8);
  for (int i = 0; i < n * width; i++) out[i / 8] |= (v[i / width] >> i % width & 1) << i % 8;
}
/* KeyGen_internal from a seed of 32 bytes. t1h holds t1 times 2^13. */
static void keygen(const u8 *seed, u8 *pk) {
  static int s[2816], t1[1536];
  static u32 t[1536];
  u8 in[66], h[128], st[1344];
  memcpy(in, seed, 32);
  in[32] = 6;
  in[33] = 5;
  shake(136, h, 128, in, 34);
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 5; j++) {
      memcpy(in, h, 32);
      in[32] = j;
      in[33] = i;
      shake(168, st, 1344, in, 34);
      for (int k = 0, p = 0; k < 256; p += 3) {
        if (p == 1344) stop("ExpandA ran out.");
        u32 v = st[p] | st[p + 1] << 8 | (st[p + 2] & 127) << 16;
        if (v < Q) Ah[i][j][k++] = v;
      }
    }
  for (int r = 0; r < 11; r++) {
    memcpy(in, h + 32, 64);
    in[64] = r;
    in[65] = 0;
    shake(136, st, 816, in, 66);
    for (int k = 0, p = 0; k < 256; p++) {
      if (p == 1632) stop("ExpandS ran out.");
      int b = st[p / 2] >> 4 * (p & 1) & 15;
      if (b < 9) s[256 * r + k++] = 4 - b;
    }
  }
  for (int i = 0; i < 1280; i++) s1h[i >> 8][i & 255] = md(s[i]);
  for (int j = 0; j < 5; j++) ntt(s1h[j]);
  times_A(t, s);
  for (int i = 0; i < 1536; i++) {
    u32 e = md(s[1280 + i]);
    int v = (t[i] + e) % Q, lo = v & 8191;
    if (lo > 4096) lo -= 8192;
    s2h[i >> 8][i & 255] = e;
    t0h[i >> 8][i & 255] = md(lo);
    t1h[i >> 8][i & 255] = md(v - lo);
    t1[i] = (v - lo) >> 13;
  }
  for (int i = 0; i < 6; i++) {
    ntt(s2h[i]);
    ntt(t0h[i]);
    ntt(t1h[i]);
  }
  memcpy(pk, h, 32);
  pack(pk + 32, t1, 1536, 10);
}
static void sig_encode(u8 *sig, const u8 *ct, const int *z, const u8 *h) {
  static int v[1280];
  int n = 0;
  memcpy(sig, ct, 48);
  for (int i = 0; i < 1280; i++) v[i] = G1 - z[i];
  pack(sig + 48, v, 1280, 20);
  memset(sig + 3248, 0, 61);
  for (int i = 0; i < 6; i++) {
    for (int k = 0; k < 256; k++)
      if (h[256 * i + k]) sig[3248 + n++] = k;
    sig[3248 + 55 + i] = n;
  }
}
/* e1 = c s1, e2 = c s2 and e0 = c t0, all centred */
typedef struct {
  u8 ct[48];
  u32 ch[256];
  int e1[1280], e2[1536], e0[1536];
} chal;
static void times_c(int *o, const u32 *ch, const u32 *s) {
  u32 t[256];
  for (int k = 0; k < 256; k++) t[k] = mm(ch[k], s[k]);
  intt(t);
  for (int k = 0; k < 256; k++) o[k] = cen(t[k]);
}
static void expand_c(u32 *ch, const u8 *ct) {
  int8_t c[256];
  sample_in_ball(c, ct);
  for (int k = 0; k < 256; k++) ch[k] = md(c[k]);
  ntt(ch);
}
static void challenge(chal *c, const u8 *mu, const u8 *w1) {
  hash_w1(c->ct, mu, w1);
  expand_c(c->ch, c->ct);
  for (int j = 0; j < 5; j++) times_c(c->e1 + 256 * j, c->ch, s1h[j]);
  for (int j = 0; j < 6; j++) {
    times_c(c->e2 + 256 * j, c->ch, s2h[j]);
    times_c(c->e0 + 256 * j, c->ch, t0h[j]);
  }
}
static int verify(const u8 *mu, const u8 *ct, const int *z, const u8 *h) {
  static u32 w[1536];
  u32 ch[256];
  int t[256], n = 0;
  u8 w1[1536], c2[48];
  for (int i = 0; i < 1280; i++)
    if (abs(z[i]) >= G1 - BETA) return 0;
  times_A(w, z);
  expand_c(ch, ct);
  for (int j = 0; j < 6; j++) {
    times_c(t, ch, t1h[j]);
    for (int k = 0; k < 256; k++) {
      int i = 256 * j + k;
      w1[i] = use_hint(h[i], md((i64)w[i] - t[k]));
      n += h[i];
    }
  }
  hash_w1(c2, mu, w1);
  return n <= 55 && !memcmp(ct, c2, 48);
}
/* The standard's tests on one coefficient. Low part: 0 passes, 1 passes with a hint, 2 fails. Response: 1 fails. */
static int ref_low(u32 w, int e, int e0) {
  int r0, r1 = high(md((i64)w - e), &r0);
  if (abs(r0) >= G2 - BETA) return 2;
  return high(md((i64)w - e + e0), 0) != r1;
}
static inline int ref_z(int y, int e) { return abs(y + e) >= G1 - BETA; }

/* ---- 2. The box and the tools
   A value carries the round r at which it is ready, and the round m if no product follows the message: there a late factor
   opens under a mask, and a product that opens whole takes a second round. Rounds after the message count from BASE. */
#define BASE 100
typedef struct {
  u32 v;
  u8 r, m;
} sv;
typedef struct {
  u32 val;
  u8 r, m;
} num; /* a number whose bits are shared */
static struct {
  long values, late;
} n_; /* bits, products and inner products; openings after the message */
static int after, top_ahead, top_r, top_m;
static long reruns, zero_forms, remasks, three_blocks, four_blocks, zero_masks, no_plan, bad_digits;
static u8 *residue;
static inline int mx(int a, int b) { return a > b ? a : b; }
static inline sv cst(i64 k) {
  sv x = {md(k), 0, 0};
  return x;
}
/* x waits for the opened value t */
static inline sv when(sv x, sv t) {
  x.r = mx(x.r, t.r);
  x.m = mx(x.m, t.m);
  return x;
}
static inline num when_num(num x, sv t) {
  x.r = mx(x.r, t.r);
  x.m = mx(x.m, t.m);
  return x;
}
/* a public number that is computed from the opened value t */
static inline sv pub(u32 v, sv t) {
  t.v = v;
  return t;
}
static inline sv add(sv a, sv b) {
  u32 s = a.v + b.v;
  sv x = {s >= Q ? s - Q : s, mx(a.r, b.r), mx(a.m, b.m)};
  return x;
}
static inline sv sub(sv a, sv b) {
  sv x = {a.v >= b.v ? a.v - b.v : a.v + Q - b.v, mx(a.r, b.r), mx(a.m, b.m)};
  return x;
}
static inline sv scale(sv a, i64 k) {
  a.v = mm(a.v, md(k));
  return a;
}
static inline sv addk(sv a, i64 k) {
  a.v = md((i64)a.v + k);
  return a;
}
static inline sv one_minus(sv a) { return sub(cst(1), a); }
static inline sv bit_of(num n, int i) {
  sv x = {n.val >> i & 1, n.r, n.m};
  return x;
}
/* the number on len bits from lo, and the count of ones among them: both are linear in the bits */
static inline sv field(num n, int lo, int len) {
  sv x = {md(n.val >> lo & ((1u << len) - 1)), n.r, n.m};
  return x;
}
static inline sv ones(num n, int lo, int len) {
  sv x = {__builtin_popcount(n.val >> lo & ((1u << len) - 1)), n.r, n.m};
  return x;
}
static inline num shift(num n, int k) {
  n.val >>= k;
  return n;
}
static inline sv stamp(u32 v, int r, int m, int whole) {
  sv x;
  x.v = v;
  if (after) {
    x.r = mx(r, BASE) + 1;
    x.m = mx(m, BASE) + 1 + whole;
    top_r = mx(top_r, x.r);
    top_m = mx(top_m, x.m);
    n_.late++;
  } else {
    x.r = x.m = r + 1;
    top_ahead = mx(top_ahead, x.r);
  }
  return x;
}
static inline sv fresh(void) {
  sv x = {uniform_q(), 0, 0};
  return x;
}
static inline num bits(int n) {
  n_.values += n;
  num x = {rnd() >> (64 - n), 1, 1};
  top_ahead = mx(top_ahead, 1);
  return x;
}
static inline sv mul(sv a, sv b) {
  n_.values++;
  return stamp(mm(a.v, b.v), mx(a.r, b.r), mx(a.m, b.m), 0);
}
static inline sv mul_open(sv a, sv b) {
  n_.values++;
  return stamp(mm(a.v, b.v), mx(a.r, b.r), mx(a.m, b.m), 1);
}
static inline sv open(sv a) { return stamp(a.v, a.r, a.m, 0); }
static sv inner(const sv *a, const sv *b, int n, int whole) {
  u64 s = 0;
  int r = 0, m = 0;
  n_.values++;
  for (int i = 0; i < n; i++) {
    s += (u64)a[i].v * b[i].v;
    r = mx(r, mx(a[i].r, b[i].r));
    m = mx(m, mx(a[i].m, b[i].m));
    if ((i & 255) == 255) s %= Q;
  }
  return stamp(s % Q, r, m, whole);
}
static inline sv xor01(sv a, sv b) { return sub(add(a, b), scale(mul(a, b), 2)); }
/* Masks and slots are made before the message. Here they are drawn at need, so no pool has a cap and no spare runs out. */
#define AHEAD(...) \
  do { \
    int was = after; \
    after = 0; \
    __VA_ARGS__; \
    after = was; \
  } while (0)
static sv residue_test(sv f) {
  for (int k = 0;; k++) {
    sv eps, mask;
    AHEAD(eps = bit_of(bits(1), 0); sv t = fresh(); mask = mul(mul(t, t), addk(scale(eps, NON_RESIDUE - 1), 1)));
    sv g = mul_open(mask, f);
    if (g.v) return when(residue[g.v] ? one_minus(eps) : eps, g);
    reruns++;
    f = when(f, g);
    if (k == 2) {
      zero_forms++;
      return when(cst(0), g);
    }
  }
}
static sv public_test(sv f) {
  for (int k = 0;; k++) {
    sv mask;
    AHEAD(sv t = fresh(); mask = mul(t, t));
    sv g = mul_open(mask, f);
    if (g.v) {
      g.v = residue[g.v];
      return g;
    }
    reruns++;
    f = when(f, g);
    if (k == 2) {
      zero_forms++;
      return g;
    }
  }
}
static sv zero_test(sv x) { return mul_open(fresh(), x); }
/* Runs at edges put chosen numbers into the next draws. */
static i64 force_slot = -1, force_u = -1, force_m = -1, force_o = -1, force_narrow = -1;
/* A slot as in A.3 of specs/gyre.md: 23 bits whose number lies under q */
static num slot(void) {
  num v;
  AHEAD(for (;;) {
    v = bits(23);
    if (force_slot >= 0) v.val = force_slot;
    sv a = fresh(), s = ones(v, 13, 10), s2 = add(s, sub(cst(13), ones(v, 0, 13)));
    sv g = mul_open(mul(a, addk(s, 296)), mul(a, addk(s2, 941781)));
    if (g.v && !residue[g.v]) {
      v = when_num(v, g);
      break;
    }
  });
  force_slot = -1;
  return v;
}
static sv nonzero(void) {
  sv r;
  AHEAD(for (;;) {
    r = fresh();
    sv g = zero_test(r);
    if (g.v) {
      r = when(r, g);
      break;
    }
  });
  return r;
}
/* Ge. A line takes values under T + U, and the comparison holds from T up. reach: the bits that one residue test covers from bit i; best: the cheapest plan, with a product at a tie. */
static int reach(u32 t, int i, int n) {
  int T = 1, U = 1, k = 0;
  while (i + k + 2 < n) {
    int a = t >> (i + k) & 1;
    if (T + U + (a ? U : T) > 16) break;
    if (a) T += U;
    else U += T;
    k++;
  }
  return i + 2 > n ? 0 : k + 2;
}
static int best(u32 t, int i, int n, int left, u8 *out) {
  if (i == n) return 0;
  if (!left) return 999;
  u8 o1[8], o2[8];
  int k = reach(t, i, n), a = 1 + best(t, i + 1, n, left - 1, o1), b = k ? 4 + best(t, i + k, n, left - 1, o2) : 9999;
  out[0] = a <= b ? 1 : k;
  memcpy(out + 1, a <= b ? o1 : o2, left - 1);
  return a <= b ? a : b;
}
static sv step_product(sv g, sv b, int t) {
  sv p = mul(b, g);
  return t ? p : sub(add(b, g), p);
}
static sv line(sv g, num n, u32 t, int i, int len, int *Tp, int *Up) {
  int T = 1, U = 1;
  sv x = g;
  for (int j = i; j < i + len; j++) {
    if (t >> j & 1) {
      x = add(x, scale(bit_of(n, j), U));
      T += U;
    } else {
      x = add(x, scale(bit_of(n, j), T));
      U += T;
    }
  }
  *Tp = T;
  *Up = U;
  return x;
}
static sv step_test(sv g, num n, u32 t, int i, int k) {
  int T, U, j = i + k - 2;
  sv x = line(g, n, t, i, k - 2, &T, &U);
  int ops = t >> j & 3;
  if (fault == STEP_SWAPPED && (ops == 1 || ops == 2)) ops ^= 3;
  const u32 *c = STEP[T][U][ops];
  return residue_test(add(add(addk(x, c[0]), scale(bit_of(n, j), c[1])), scale(bit_of(n, j + 1), c[2])));
}
static sv ge(num n, int len, sv theta, int steps) {
  u32 t = theta.v;
  if (!t) return when(cst(1), theta);
  n = when_num(n, theta);
  int i = __builtin_ctz(t);
  sv g = bit_of(n, i++);
  u8 plan[8];
  if (best(t, i, len, steps, plan) >= 999) {
    no_plan++;
    return g;
  }
  for (int s = 0; i < len; s++) {
    int k = plan[s];
    g = k == 1 ? step_product(g, bit_of(n, i), t >> i & 1) : step_test(g, n, t, i, k);
    i += k;
  }
  return g;
}
/* the comparison of the low seven bits by one residue test, for theta up to 128 */
static sv ge7(num n, sv theta) {
  if (theta.v == 128) return when(cst(0), theta);
  n = when_num(n, theta);
  return step_test(theta.v & 1 ? bit_of(n, 0) : when(cst(1), theta), n, theta.v, 1, 6);
}

/* ---- 3. The low part */
static int WB; /* log2 of the window, or 0 in the forms with arcs on the low part */
typedef struct {
  num R, u, m, R2;
  sv x, D, E, o;
  int w1;
} low_t;
/* Steps 2 to 4. With arcs there is no u and no m, and four products give the borrow: wrap = 1 and R mod 16 = 0. */
static void round_ahead(low_t *a, sv w) {
  a->x = addk(scale(w, -16), (Q - 1) / 2);
  a->R = slot();
  sv v = a->x;
  if (WB) {
    a->u = bits(4);
    if (force_u >= 0) a->u.val = force_u;
    a->m = bits(WB);
    if (force_m >= 0) a->m.val = force_m;
    v = addk(add(v, field(a->u, 0, 4)), fault == NO_SHIFT ? 0 : -15);
  }
  a->D = open(sub(v, field(a->R, 0, 23)));
  sv wrap = !a->D.v                    ? when(cst(0), a->D)
            : fault == WRAP_SKIPS_BITS ? ge(shift(a->R, 7), 16, pub((Q - a->D.v + 63) / 128, a->D), 5)
                                       : ge(a->R, 23, pub(Q - a->D.v + (fault == WRAP_OFF_BY_ONE), a->D), 5);
  if (WB) {
    sv f = sub(sub(field(a->R, 0, 3), field(a->u, 0, 3)), fault == BORROW_NO_WRAP ? cst(0) : wrap);
    f = add(add(addk(f, (i64)BORROW[0] + 8), scale(bit_of(a->R, 3), BORROW[1])), scale(bit_of(a->u, 3), BORROW[2]));
    a->E = add(sub(sub(field(a->R, 0, 4), field(a->u, 0, 4)), wrap), scale(residue_test(f), 16));
  } else {
    sv lo = mul(one_minus(bit_of(a->R, 0)), one_minus(bit_of(a->R, 1))),
       hi = mul(one_minus(bit_of(a->R, 2)), fault == ZERO_FROM_THREE_BITS ? cst(1) : one_minus(bit_of(a->R, 3)));
    a->E = add(sub(field(a->R, 0, 4), wrap), scale(mul(mul(lo, hi), wrap), 16));
  }
}
/* Step 5, for up to five coefficients */
static sv open_digits(low_t *a, int n) {
  sv p = cst(0);
  for (int i = 0; i < n; i++) p = add(p, scale(a[i].E, 1 << 4 * i));
  p = open(p);
  bad_digits += p.v >> 4 * n != 0;
  for (int i = 0; i < n; i++) {
    int E = p.v >> 4 * i & 15;
    a[i].w1 = (a[i].D.v + E + (WB && fault != NO_SHIFT ? 15 : 0)) & 15;
  }
  return p;
}
/* The comparison of step 7. Under a window of 2^15 one product takes bit 7, and the public test reads the bits from 8 up. */
static sv window_ge(const low_t *a, sv theta, sv *top, int *have) {
  int i = WB - 7, T, U;
  u32 t = theta.v;
  num m = when_num(a->m, theta);
  sv g = ge7(m, pub(t & 127, theta));
  if (WB == 15 && fault != NO_BIT_SEVEN) g = step_product(g, bit_of(m, 7), t >> 7 & 1);
  if (!*have) {
    *top = mul(bit_of(m, i + 5), bit_of(m, i + 6));
    *have = 1;
  }
  sv x = line(g, m, t, i, 4, &T, &U);
  const u32 *c = TOP[t >> i & 31];
  int h = t >> (i + 5);
  i64 k[4];
  for (int j = 0; j < 4; j++) k[j] = c[j < h ? 0 : j == h ? 1 : 2];
  sv K = add(add(addk(scale(bit_of(m, i + 5), k[1] - k[0]), k[0]), scale(bit_of(m, i + 6), k[2] - k[0])), scale(*top, k[3] - k[2] - k[1] + k[0]));
  return public_test(add(add(K, x), scale(bit_of(m, i + 4), c[3])));
}
static long comparisons, compared;
/* the opened bit [V >= B] */
static sv at_least(const low_t *a, i64 O, i64 B, sv *top, int *have) {
  i64 W = 1 << WB;
  if (B <= O - 16 * (W - 1)) return pub(1, a->o);
  if (B > O) return pub(0, a->o);
  comparisons++;
  sv r = window_ge(a, pub((O - B) / 16 + 1, a->o), top, have);
  r.v = 1 - r.v;
  return r;
}
/* Step 7: 0 passes, 1 passes with a hint, 2 fails */
static sv test_window(low_t *a, sv e, int e0) {
  sv v = add(addk(add(a->x, field(a->u, 0, 4)), -a->w1), scale(e, 16));
  a->o = open(add(v, scale(field(a->m, 0, WB), 16)));
  i64 O = cen(a->o.v);
  sv top;
  int have = 0, h = 0;
  sv lo = at_least(a, O, -3137 + (fault == B1_UP), &top, &have), hi = at_least(a, O, 3152 - (fault == B2_DOWN), &top, &have), out = when(lo, hi);
  if (e0 >= 198) {
    sv b = at_least(a, O, 16 * (i64)e0 + (fault == B3_UP), &top, &have);
    h = hi.v && !b.v;
    out = when(out, b);
  }
  if (e0 <= -197) {
    sv b = at_least(a, O, 16 * (i64)e0 - 1 - (fault == B3_DOWN) + (a->w1 == 0 && fault != NO_CELL_ZERO ? 16 : 0), &top, &have);
    h = !lo.v && b.v;
    out = when(out, b);
  }
  compared += have;
  out.v = lo.v && !hi.v ? 2 : h;
  return out;
}
/* The arc test: does the number n lie in the cyclic range from n1 to n2? H = floor(n/128) names its block, which is at most top. Two to four blocks h lie
   strictly between h1 and h2, the blocks of n1 and n2. Open the product of a fresh mask, all H - h, f1 = H - h1 + weight (1 - g1) and f2 = H - h2 + weight (1 - g2),
   where g1 and g2 compare the low seven bits with those of n1 and n2. Since top < weight and top + weight < q, f1 is 0 exactly if H = h1 and g1 = 1, and f2 alike. An opened 0 says yes.
   The mask takes no zero test, so a mask of 0 (chance 1/q) says yes whatever n is, and the attempt is refused. */
static sv arc_test(num n, sv n1, sv n2, u32 top, u32 weight) {
  sv H = field(n, 7, 16), mask, mh, mhh;
  AHEAD(mask = fresh(); mh = mul(mask, H); mhh = mul(mh, H));
  zero_masks += !mask.v;
  u32 h1 = n1.v >> 7, h2 = n2.v >> 7, mid[8];
  int k = 0;
  for (u32 h = h1 == top ? 0 : h1 + 1; h != h2; h = h == top ? 0 : h + 1) {
    if (k == 4) stop("An arc has over four middle blocks.");
    mid[k++] = h;
  }
  if (k < 2) stop("An arc has under two middle blocks.");
  three_blocks += k == 3;
  four_blocks += k == 4;
  if (fault == ARC_SMALL_WEIGHT) weight = 1;
  if (fault == ARC_DROPS_BLOCK && k == 4) k = 3;
  sv g1 = ge7(n, pub(n1.v & 127, n1)), g2 = one_minus(ge7(n, pub((n2.v & 127) + 1, n2)));
  sv p = when(add(sub(mhh, scale(mh, (i64)mid[0] + mid[1])), scale(mask, mm(mid[0], mid[1]))), n1);
  if (k > 2) p = mul(p, addk(H, -(i64)mid[2]));
  sv f1 = add(addk(H, -(i64)h1), scale(one_minus(g1), weight)), f2 = add(addk(H, -(i64)h2), scale(one_minus(g2), weight));
  if (k > 3) f2 = mul(addk(H, -(i64)mid[3]), f2);
  sv out = mul_open(mul(p, f1), f2);
  out.v = !out.v;
  return out;
}
/* Arcs on the low part. v = x - w1 + 16e opens as o under a second slot R2. Failing values of v lie in [-3137, 3136], and the nearest passing ones are -3153 and 3152,
   so the arc may be widened to multiples of 16, and the test reads R2 from bit 4 up. */
static sv test_low_arc(low_t *a, sv e) {
  sv v = add(addk(a->x, -a->w1), scale(e, 16));
  if (force_o >= 0) {
    force_slot = md(force_o - v.v);
    force_o = -1;
  }
  a->R2 = slot();
  a->o = open(add(v, field(a->R2, 0, 23)));
  int from = fault == ARC_STARTS_EARLY ? 3152 : fault == ARC_STARTS_LATE ? 3120 : 3136, to = fault == ARC_ENDS_LATE ? 3153 : fault == ARC_ENDS_EARLY ? 3121 : 3137;
  return arc_test(shift(a->R2, 4), pub(md((i64)a->o.v - from) >> 4, a->o), pub(md((i64)a->o.v + to) >> 4, a->o), 4092, 1 << 13);
}
/* Its hints, once both tests on norms have passed. The hint is 1 exactly if R2 lies in the cyclic range from ta up to tb. One end is a multiple of 4096 among failing values,
   which 11 bits decide, and the other lies between the last value with a hint and the next passing one, which 19 bits decide. */
static sv hint_after_arc(const low_t *a, int e0, sv verdict) {
  i64 o = a->o.v;
  u32 tc = md(o + 2048) / 4096 * 4096, ta, tb;
  sv t = when(a->o, verdict), fine, coarse = ge(shift(a->R2, 12), 11, pub(tc >> 12, t), 3);
  if (e0 > 0) {
    int k = e0 > 197 ? e0 : 197;
    ta = md(o - 16 * (i64)k + (fault == HINT_UP ? 32 : 16)) / 16 * 16;
    tb = tc;
    fine = ge(shift(a->R2, 4), 19, pub(ta >> 4, t), 3);
    return addk(sub(fine, coarse), ta > tb);
  }
  int k = e0 + (a->w1 == 0 && fault != NO_CELL_ZERO);
  if (k > -196) k = -196;
  ta = tc;
  tb = md(o - 16 * (i64)k + (fault == HINT_DOWN ? 1 : 17)) / 16 * 16;
  fine = ge(shift(a->R2, 4), 19, pub(tb >> 4, t), 3);
  return addk(sub(coarse, fine), ta > tb);
}
static sv open_hints(const sv *h, int n, u8 *out) {
  int per = fault == PACK_23 ? 23 : 22;
  sv last = cst(0);
  for (int i = 0; i < n; i += per) {
    int k = n - i < per ? n - i : per;
    sv p = cst(0);
    for (int j = 0; j < k; j++) p = add(p, scale(h[i + j], 1 << j));
    p = open(p);
    for (int j = 0; j < k; j++) out[i + j] = p.v >> j & 1;
    last = when(last, p);
  }
  return last;
}

/* ---- 4. The response. dist is the a of step 1, and near_dist the a' of P6. Each test gives 1 for a failure. */
typedef struct {
  num b;
  sv U;
} coef;
static inline sv dist(const coef *c) { return sub(addk(c->U, 1), scale(bit_of(c->b, 19), 1 << 20)); }
static inline sv near_dist(const coef *c) { return sub(addk(field(c->b, 0, 9), 1), scale(bit_of(c->b, 19), 512)); }
static inline int is_near(u32 U) { return U < 512 || U >= (1 << 20) - 512; }
static void nonce(coef *y) {
  for (int i = 0; i < 1280; i++) {
    y[i].b = bits(20);
    y[i].U = field(y[i].b, 0, 20);
  }
}
/* Arcs: a + e opens as o under a slot R, and it fails exactly if R lies in the arc from o - 196 to o + 196. */
static sv test_z_arc(const coef *c, sv e) {
  sv x = addk(add(dist(c), e), fault == Z_SHIFTED);
  if (force_o >= 0) {
    force_slot = md(force_o - x.v);
    force_o = -1;
  }
  num R = slot();
  sv o = open(add(x, field(R, 0, 23)));
  return arc_test(R, pub(md((i64)o.v - BETA), o), pub(md((i64)o.v + BETA), o), 65472, 1 << 17);
}
/* Placing */
#define NS 41
typedef struct {
  sv a[NS][32], b[NS][40], zeta[NS][39], r_zeta[NS][38], r;
  int voided;
} place_t;
static int lead[NS], expand_I;
static const u8 *force_X;
static u32 I_coef[1416];
static u8 I_table[1416];
static void tree(const sv *lt, const sv *eq, int n, int need, sv *g, sv *e) {
  if (n == 1) {
    *g = lt[0];
    *e = eq[0];
    return;
  }
  int h = n / 2;
  sv g1, e1, g2, e2;
  tree(lt, eq, h, 1, &g1, &e1);
  tree(lt + h, eq + h, n - h, need, &g2, &e2);
  *g = add(g1, mul(e1, g2));
  if (need) *e = mul(e1, e2);
}
/* P2; X[0] is the top bit */
static void draw_count(sv *nu) {
  sv X[164], flag[11], Z[166], S[NS], lt[164], eq[164], g, e;
  u8 have[166] = {0};
  for (int i = 0; i < 164; i++) {
    X[i] = bit_of(bits(1), 0);
    if (force_X) X[i].v = force_X[i];
  }
  for (int a = 0; a < 11; a++) {
    sv c = cst(ZERO);
    for (int i = 0; i < 14; i++) c = sub(c, X[14 * a + i]);
    flag[a] = one_minus(residue_test(c));
  }
  for (int j = 0; j < NS; j++) {
    for (int k = lead[j]; k <= lead[j] + 1; k++)
      if (!have[k]) {
        have[k] = 1;
        sv c = cst(ZERO);
        for (int a = 0; a < k / 14; a++) c = sub(c, flag[a]);
        for (int i = k / 14 * 14; i < k; i++) c = sub(c, X[i]);
        Z[k] = k == 0 ? cst(1) : k == 1 ? one_minus(X[0]) : residue_test(c);
      }
    S[j] = sub(Z[lead[j]], Z[lead[j] + 1]);
  }
  for (int i = 0; i < 164; i++) {
    sv t = cst(0);
    for (int j = 0; j < NS; j++)
      if (COUNT[j][i] == '1') t = add(t, S[j]);
    sv p = mul(X[i], t);
    lt[i] = sub(t, p);
    eq[i] = add(sub(one_minus(X[i]), t), scale(p, 2));
  }
  tree(lt, eq, 164, 0, &g, &e);
  for (int j = 0; j < NS; j++) nu[j] = add(Z[lead[j] + 1], mul(S[j], g));
}
static void monomials3(num n, int at, sv *o) {
  o[0] = cst(1);
  o[1] = bit_of(n, at);
  o[2] = bit_of(n, at + 1);
  o[4] = bit_of(n, at + 2);
  o[3] = mul(o[1], o[2]);
  o[5] = mul(o[1], o[4]);
  o[6] = mul(o[2], o[4]);
  o[7] = mul(o[3], o[4]);
}
/* from products of bits to a one-hot vector, a linear map */
static void to_one_hot(sv *v, int n, int from, int count) {
  for (int b = from; b < from + count; b++)
    for (int i = 0; i < n; i++)
      if (!(i >> b & 1)) v[i] = sub(v[i], v[i | 1 << b]);
}
static void place(place_t *p, coef *y) {
  sv nu[NS], dropped = cst(0);
  num pos[45], keep[NS];
  int k = 0;
  /* P1 */
  for (int i = 0; i < 1280; i++) {
    num lo = bits(9), hi;
    sv g;
    do {
      hi = bits(11);
      g = zero_test(sub(field(hi, 0, 10), scale(bit_of(hi, 10), 1023)));
    } while (!g.v);
    y[i].b = when_num(lo, g);
    y[i].b.val |= hi.val << 9;
    y[i].U = field(y[i].b, 0, 20);
  }
  draw_count(nu);
  /* P3 */
  for (int j = 0; j < 45; j++) {
    num a;
    sv g;
    do {
      a = bits(3);
      g = mul_open(bit_of(a, 2), ones(a, 0, 2));
    } while (g.v);
    pos[j] = when_num(bits(8), g);
    pos[j].val |= a.val << 8;
  }
  for (int j = 0; j < 45; j++) {
    int dup = 0;
    for (int i = 0; i < j; i++) {
      sv g = zero_test(sub(field(pos[j], 0, 11), field(pos[i], 0, 11)));
      dup |= !g.v;
      dropped = when(dropped, g);
    }
    if (!dup && k < NS) keep[k++] = pos[j];
  }
  p->voided = k < NS;
  if (p->voided) return;
  /* P4: a place has iota on bits 0 to 2, h on bits 3 to 7 and alpha on bits 8 to 10 */
  for (int j = 0; j < NS; j++) {
    num n = when_num(keep[j], dropped);
    sv m3[8], a[64], t = fault == PLACE_NO_COUNT ? cst(1) : nu[j];
    monomials3(n, 5, m3);
    sv t2[4] = {t, mul(t, bit_of(n, 3)), mul(t, bit_of(n, 4)), mul(t, mul(bit_of(n, 3), bit_of(n, 4)))};
    for (int u = 0; u < 8; u++)
      for (int v = 0; v < 4; v++) a[4 * u + v] = u ? mul(m3[u], t2[v]) : t2[v];
    to_one_hot(a, 32, 0, 5);
    memcpy(p->a[j], a, sizeof p->a[j]);
    monomials3(n, 0, m3);
    sv al[5] = {cst(1), bit_of(n, 8), bit_of(n, 9), mul(bit_of(n, 8), bit_of(n, 9)), bit_of(n, 10)};
    for (int u = 0; u < 5; u++)
      for (int v = 0; v < 8; v++) a[8 * u + v] = !u ? m3[v] : !v ? al[u] : mul(al[u], m3[v]);
    /* alpha = 4 has its two low bits 0, so it leaves the first four rows */
    for (int v = 0; v < 8; v++) a[v] = sub(a[v], a[32 + v]);
    to_one_hot(a, 32, 3, 2);
    to_one_hot(a, 40, 0, 3);
    memcpy(p->b[j], a, sizeof p->b[j]);
  }
  for (int i = 0; i < 1280; i++) {
    sv u[NS], v[NS];
    int h = i >> 3 & 31, l = (i >> 8) * 8 + (i & 7);
    for (int j = 0; j < NS; j++) {
      u[j] = p->a[j][h];
      v[j] = p->b[j][l];
    }
    y[i].U = add(y[i].U, mul(inner(u, v, NS, 0), scale(sub(scale(bit_of(y[i].b, 19), 1023), field(y[i].b, 9, 10)), 512)));
  }
  /* P5: powers by doubling, with the four squares of zeta^38 up to zeta^608 */
  p->r = nonzero();
  for (int j = 0; j < NS; j++) {
    sv *w = p->zeta[j], *rz = p->r_zeta[j], big[5];
    w[0] = cst(1);
    w[1] = fresh();
    for (int n = 2, two = 1; n <= 38; n++) {
      if (n > 2 * two) two *= 2;
      w[n] = mul(w[two], w[n - two]);
    }
    big[0] = w[38];
    for (int b = 1; b < 5; b++) big[b] = mul(big[b - 1], big[b - 1]);
    rz[0] = p->r;
    for (int i = 1, b = 0; i < 38; i++) {
      if (i >= 2 << b && b < 4) b++;
      rz[i] = mul(rz[i - (1 << b)], big[b]);
    }
  }
}
static u32 horner(const u32 *c, int deg, u32 x) {
  u64 r = 0;
  for (int i = deg; i >= 0; i--) r = (r * x + c[i]) % Q;
  return r;
}
/* P6 and P7. With expand_I the last inner product runs on the powers of zeta. Else I(o - zeta) is read from a table of its values, which is much faster. */
static sv test_placed(const place_t *p, const coef *y, const sv *e) {
  static sv x[1280], left[NS * 38], right[NS * 38];
  static u32 t[1444];
  u64 sum = 0;
  sv late = cst(0);
  for (int i = 0; i < 1280; i++) x[i] = addk(add(near_dist(y + i), e[i]), -512 + (fault == Z_SHIFTED));
  for (int j = 0; j < NS; j++) {
    sv Y[32], col[40];
    for (int h = 0; h < 32; h++) {
      for (int l = 0; l < 40; l++) col[l] = x[(l >> 3) * 256 + 8 * h + (l & 7)];
      Y[h] = inner(p->b[j], col, 40, 0);
    }
    sv o = addk(inner(p->a[j], Y, 32, 1), 512);
    o.v = md((i64)o.v + p->zeta[j][1].v);
    late = when(late, o);
    if (expand_I) {
      memcpy(t, I_coef, sizeof I_coef);
      memset(t + 1416, 0, 28 * 4);
      /* the coefficients of I(o + X) */
      for (int i = 0; i < 1415; i++)
        for (int k = 1414; k >= i; k--) t[k] = (t[k] + (u64)o.v * t[k + 1]) % Q;
      for (int i = 0; i < 38; i++) {
        u64 s = 0;
        sv g = o;
        for (int l = 0; l < 38; l++) {
          int n = 38 * i + l;
          s += mm(n & 1 && t[n] ? Q - t[n] : t[n], p->zeta[j][l].v);
          g = when(g, p->zeta[j][l]);
        }
        g.v = s % Q;
        right[38 * j + i] = g;
        left[38 * j + i] = p->r_zeta[j][i];
      }
    } else {
      int v = cen(md((i64)o.v - p->zeta[j][1].v));
      sum += v >= -707 && v <= 708 ? I_table[v + 707] : horner(I_coef, 1415, md(v));
    }
  }
  sv out;
  if (expand_I) out = inner(left, right, NS * 38, 1);
  else {
    n_.values++;
    out = stamp(mm(sum % Q, p->r.v), late.r, late.m, 1);
  }
  out.v = out.v != 0;
  return out;
}
/* Sorting. A residue test on the sum of bits 9 to 19 flags the near coefficients, and the rank of a flagged one counts the flags before it.
   At level lv = 0 to 5, with h = 2^lv, each block of 2h cells has a switch for each column c < h. On a left content l and a right content r it sends l + beta (r - l) to cell h + c
   and the rest to cell c. With S flags in all cells before the right half, beta is bit lv of S xor [c < S mod h]. Then rank j sits in cell j mod 2h of its block.
   The flags pass levels 0 to 4 ahead, which fixes each beta. After the challenge the flagged values a' + e - 512 pass all six levels. */
typedef struct {
  sv F[1280], beta[6][640], r;
} sort_t;
static sv parity(sv p, sv n) { return residue_test(addk(sub(n, p), PARITY + 1)); }
/* the parity of all bits before each group of 16 */
static void prefix(const sv *f, int n, sv *out) {
  int g = n / 16, sg = (g + 15) / 16;
  sv gp[80], sp[5], acc = cst(0);
  for (int i = 0; i < g; i++) {
    sv c = cst(0);
    for (int j = 0; j < 16; j++) c = add(c, f[16 * i + j]);
    gp[i] = parity(cst(0), c);
  }
  for (int s = 0; s < sg; s++) {
    sp[s] = s < 2 ? acc : parity(cst(0), acc);
    if (s < sg - 1) {
      sv c = cst(0);
      for (int j = 0; j < 16; j++) c = add(c, gp[16 * s + j]);
      acc = add(acc, parity(cst(0), c));
    }
  }
  for (int i = 0; i < g; i++) {
    sv c = cst(0);
    for (int j = i / 16 * 16; j < i; j++) c = add(c, gp[j]);
    out[i] = i % 16 ? parity(sp[i / 16], c) : sp[i / 16];
  }
}
static void sort_ahead(sort_t *s, const coef *y) {
  static sv f[1280], g[1280], last[640];
  sv st[80], p = cst(0);
  for (int i = 0; i < 1280; i++) s->F[i] = residue_test(addk(ones(y[i].b, 9, 11), ENDS));
  /* level 0: three products for a pair carry the parity p along a group */
  prefix(s->F, 1280, st);
  for (int j = 0; j < 640; j++) {
    if (j % 8 == 0) p = st[j / 8];
    sv x = s->F[2 * j], z = s->F[2 * j + 1], xz = mul(x, z), d = sub(add(x, z), scale(xz, 2)), t = mul(p, d);
    s->beta[0][j] = xor01(p, x);
    f[2 * j + 1] = add(xz, t);
    f[2 * j] = sub(add(x, z), f[2 * j + 1]);
    p = sub(add(p, d), scale(t, 2));
  }
  /* levels 1 to 5: U is the one-hot vector of S mod h, which is linear in the flags. Bit lv of S is the parity of C, the count of earlier half-blocks whose last cell holds a flag.
     With at most 41 flags C is at most 2 at level 4 and at most 1 at level 5. */
  for (int lv = 1; lv < 6; lv++) {
    int h = 1 << lv, nb = 1280 / h;
    sv U[32], C = cst(0), local = cst(0);
    for (int c = 0; c < h; c++) U[c] = cst(!c);
    if (lv == 1) {
      for (int k = 0; k < nb; k++) last[k] = f[k * h + h - 1];
      prefix(last, nb, st);
    }
    for (int k = 0; k < nb; k++) {
      const sv *P = f + k * h;
      if (k % 16 == 0) local = cst(0);
      if (k & 1) {
        sv be = lv == 1 ? parity(st[k / 16], local) : lv < 4 ? parity(cst(0), C) : lv == 4 ? mul(C, sub(cst(2), C)) : C, th = cst(0);
        if (fault == SORT_NO_PARITY && lv == 2) be = cst(0);
        for (int c = h - 1; c >= 0; c--) {
          sv b = c == h - 1 ? be : xor01(be, th);
          s->beta[lv][(k / 2) * h + c] = b;
          th = add(th, U[c]);
          if (lv < 5) {
            sv m = mul(b, sub(P[c], P[c - h]));
            g[k * h + c] = add(P[c - h], m);
            g[(k - 1) * h + c] = sub(P[c], m);
          }
        }
      }
      for (int c = 0; c < h; c++) U[c] = add(U[c], sub(P[(c + h - 1) % h], P[c]));
      C = add(C, P[h - 1]);
      local = add(local, P[h - 1]);
    }
    if (lv < 5) memcpy(f, g, sizeof f);
  }
  s->r = nonzero();
}
/* The test of one cell: x lies in [0, 1415] and fails on [511, 903]. It opens as o under a slot R, with a new slot while o < 1416, so that R = o - x has not wrapped.
   Then the low ten bits of R decide. Two comparisons on seven bits, g1 and g2, mark the first and last block of 128, and a row of the table reads bits 7 to 9.
   The form is affine in g1 and g2, since one of the four pairs cannot occur. */
static sv narrow(sv x) {
  for (;;) {
    if (force_narrow >= 0) {
      force_slot = md(force_narrow - x.v);
      force_narrow = -1;
    }
    num R = slot();
    sv o = open(add(x, field(R, 0, 23)));
    if (o.v < 1416 && fault != NARROW_KEEPS_SLOT) {
      remasks++;
      x = when(x, o);
      continue;
    }
    u32 n1 = (o.v + 1024 - 903) & 1023, n2 = (o.v + 1024 - 511) & 1023;
    int l1 = n1 & 127, l2 = n2 & 127, span = ((n2 >> 7) - (n1 >> 7)) & 7;
    i64 K[2][2], base, c1, c2;
    sv g1 = ge7(R, pub(l1, o)), g2 = one_minus(ge7(R, pub(l2 + 1, o)));
    for (int a = 0; a < 2; a++)
      for (int b = 0; b < 2; b++) {
        u32 pat = 0;
        for (int k = 0; k <= span; k++) pat |= (u32)(k == 0 ? a : k == span ? b : 1) << (((n1 >> 7) + k) & 7);
        K[a][b] = ROW[pat];
      }
    if ((l1 <= l2 + 1) != (fault == NARROW_CORNERS)) {
      c1 = K[1][1] - K[0][1];
      c2 = K[1][1] - K[1][0];
      base = K[1][1] - c1 - c2;
    } else {
      base = K[0][0];
      c1 = K[1][0] - base;
      c2 = K[0][1] - base;
    }
    return residue_test(add(add(addk(field(R, 7, 3), base), scale(g1, c1)), scale(g2, c2)));
  }
}
static sv test_sorted(const sort_t *s, const coef *y, const sv *e) {
  static sv v[1280], g[1280];
  sv F = cst(0);
  for (int i = 0; i < 1280; i++) v[i] = mul(s->F[i], addk(add(near_dist(y + i), e[i]), -512 + (fault == Z_SHIFTED)));
  for (int lv = 0; lv < 6; lv++) {
    int h = 1 << lv;
    for (int k = 0; k < 640 / h; k++)
      for (int c = 0; c < h; c++) {
        sv l = v[2 * k * h + c], r = v[2 * k * h + h + c], m = mul(s->beta[lv][k * h + c], sub(r, l));
        g[2 * k * h + h + c] = add(l, m);
        g[2 * k * h + c] = sub(r, m);
      }
    memcpy(v, g, sizeof v);
  }
  for (int c = 0; c < NS; c++) {
    sv x = cst(1219);
    for (int k = 0; k < 20; k++) x = add(x, v[64 * k + c]);
    F = add(F, narrow(x));
  }
  sv out = mul_open(s->r, F);
  out.v = out.v != 0;
  return out;
}

/* ---- 5. Runs */
static void setup(u64 seed) {
  static u32 M[1418], t[1416];
  int n = 0;
  for (int i = 0; i < 4; i++) {
    seed += 0x9e3779b97f4a7c15ULL;
    u64 z = seed;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ z >> 27) * 0x94d049bb133111ebULL;
    rs[i] = z ^ z >> 31;
  }
  if (!(residue = calloc(Q, 1))) stop("Out of memory.");
  for (u64 a = 1; a <= Q / 2; a++) residue[a * a % Q] = 1;
  for (int i = 0; i < 256; i++) {
    int r = 0;
    for (int b = 0; b < 8; b++) r |= (i >> b & 1) << (7 - b);
    zt[i] = pw(1753, r);
  }
  /* the polynomial I, by interpolation */
  M[0] = 1;
  for (int v = -707; v <= 708; v++) {
    u32 m = md(-v);
    M[++n] = 0;
    for (int i = n; i > 0; i--) M[i] = (M[i - 1] + (u64)M[i] * m) % Q;
    M[0] = mm(M[0], m);
  }
  for (int v = -BETA; v <= BETA; v++) {
    u32 x = md(v);
    t[1415] = M[1416];
    for (int i = 1415; i > 0; i--) t[i - 1] = (M[i] + (u64)t[i] * x) % Q;
    u32 k = pw(horner(t, 1415, x), Q - 2);
    for (int i = 0; i < 1416; i++) I_coef[i] = (I_coef[i] + (u64)k * t[i]) % Q;
  }
  for (int v = -707; v <= 708; v++) {
    u32 r = horner(I_coef, 1415, md(v));
    if (r != (abs(v) <= BETA)) stop("The polynomial I is wrong.");
    I_table[v + 707] = r;
  }
  for (int j = 0; j < NS; j++) {
    int k = 0;
    while (COUNT[j][k] == '0') k++;
    lead[j] = k;
  }
}
static void hist(const char *name, const long *h) {
  printf("%s", name);
  for (int i = 0; i < 64; i++)
    if (h[i]) printf(" %d:%ld", i, h[i]);
  printf("\n");
}
static void faults(void) {
  printf("zero_forms %ld\nbad_digits %ld\nno_plan %ld\nreruns %ld\nremasks %ld\nthree_blocks %ld\nfour_blocks %ld\n", zero_forms, bad_digits, no_plan, reruns, remasks,
         three_blocks, four_blocks);
}
/* n attempts of one form, in the order of exact_small_counts.out, with a new key after each 1,000 attempts and a new message for each attempt.
   A void attempt is made again and counted apart. The file takes each key and the first ten signatures under it. */
static void attempts(int form, long n, FILE *file) {
  static coef y[1280];
  static low_t a[1536];
  static place_t pl;
  static sort_t so;
  static chal c0, c1;
  static u32 w[1536];
  static int yv[1280], z[1280];
  static sv e1[1280], hs[1536];
  u8 seed[32], pk[1952], sig[3309], mu[64], w1[1536], v1[1536], h[1536], cls[1536];
  int placed = form == 0 || form == 3, sorted = form == 1 || form == 4, saved = 0;
  WB = form > 2 ? 0 : form == 2 ? 15 : 14;
  long voids = 0, ref_all = 0, accepted = 0, rejected = 0, bad_verdict = 0, bad_class = 0, bad_w1 = 0, moved = 0, bad_sig = 0, with_zero = 0, refused = 0, near = 0,
       late_rejected = 0, late_accepted = 0, key = -1;
  long ha[64] = {0}, hr[64] = {0}, hx[64] = {0}, hxm[64] = {0};
  for (long it = 0; it < n; it++) {
    if (it / 1000 != key) {
      key = it / 1000;
      saved = 0;
      for (int i = 0; i < 32; i++) seed[i] = rnd();
      keygen(seed, pk);
      if (file) {
        fputc('K', file);
        fwrite(seed, 1, 32, file);
        fwrite(pk, 1, 1952, file);
      }
    }
    for (int i = 0; i < 64; i++) mu[i] = rnd();
    after = 0;
    top_ahead = 0;
    long zero0 = zero_masks, values0 = n_.values, late0 = n_.late;
    if (placed) {
      place(&pl, y);
      if (pl.voided) {
        voids++;
        it--;
        n_.values = values0;
        continue;
      }
    } else {
      nonce(y);
      if (sorted) sort_ahead(&so, y);
    }
    sv ready = cst(0);
    for (int i = 0; i < 1280; i++) {
      if (y[i].U.v >> 20) stop("The nonce is out of range.");
      yv[i] = (int)y[i].U.v - G1 + 1;
      ready = when(ready, y[i].U);
      near += is_near(y[i].U.v);
    }
    times_A(w, yv);
    for (int i = 0; i < 1536; i++) round_ahead(a + i, pub(w[i], ready));
    after = 1;
    top_r = top_m = 0;
    sv got = cst(0);
    for (int i = 0; i < 1536; i += 5) got = when(got, open_digits(a + i, 1536 - i < 5 ? 1536 - i : 5));
    /* the plain pass; w1 may move only as step 5 says, up by one where LowBits(w) = gamma2 */
    int same = 1, zf = 0, rf = 0, hn = 0;
    for (int i = 0; i < 1536; i++) {
      int r0;
      w1[i] = high(w[i], &r0);
      v1[i] = a[i].w1;
      if (v1[i] != w1[i]) {
        same = 0;
        bad_w1 += !WB || r0 != G2 || v1[i] != w1[i] + 1;
      }
    }
    challenge(&c0, mu, w1);
    for (int i = 0; i < 1280; i++) zf += ref_z(yv[i], c0.e1[i]);
    for (int i = 0; i < 1536; i++) {
      int k = ref_low(w[i], c0.e2[i], c0.e0[i]);
      rf += k == 2;
      hn += k == 1;
    }
    int signs = !zf && !rf && hn <= 55;
    ref_all += signs;
    const chal *c = &c0;
    if (!same) {
      challenge(&c1, mu, v1);
      c = &c1;
      moved++;
    }
    /* steps 6 and 7; each verdict on a coefficient is held against the standard's, but for an arc test whose mask is 0 */
    sv verdict = got;
    int fail = 0, hints = 0, wrong = 0;
    for (int i = 0; i < 1280; i++) e1[i] = pub(md(c->e1[i]), got);
    if (placed || sorted) {
      sv t = placed ? test_placed(&pl, y, e1) : test_sorted(&so, y, e1);
      int r = 0;
      for (int i = 0; i < 1280; i++) r |= ref_z(yv[i], c->e1[i]);
      wrong += (int)t.v != r;
      fail |= t.v;
      verdict = when(verdict, t);
    } else
      for (int i = 0; i < 1280; i++) {
        long b = zero_masks;
        sv t = test_z_arc(y + i, e1[i]);
        if (b == zero_masks) wrong += (int)t.v != ref_z(yv[i], c->e1[i]);
        fail |= t.v;
        verdict = when(verdict, t);
      }
    for (int i = 0; i < 1536; i++) {
      long b = zero_masks;
      sv e = pub(md(c->e2[i]), got), t = WB ? test_window(a + i, e, c->e0[i]) : test_low_arc(a + i, e);
      int r = v1[i] == w1[i] ? ref_low(w[i], c->e2[i], c->e0[i]) : 2;
      cls[i] = r;
      if (WB) {
        wrong += (int)t.v != r;
        fail |= t.v == 2;
        h[i] = t.v == 1;
      } else {
        if (b == zero_masks) wrong += (int)t.v != (r == 2);
        fail |= t.v;
      }
      verdict = when(verdict, t);
    }
    ha[top_ahead]++;
    if (fail) {
      rejected++;
      hr[top_r - BASE]++;
      late_rejected += n_.late - late0;
    }
    if (!fail && !WB) {
      for (int i = 0; i < 1536; i++) hs[i] = hint_after_arc(a + i, c->e0[i], verdict);
      verdict = when(verdict, open_hints(hs, 1536, h));
      for (int i = 0; i < 1536; i++) wrong += h[i] != cls[i];
    }
    if (!fail)
      for (int i = 0; i < 1536; i++) hints += h[i];
    int ok = !fail && hints <= 55;
    bad_class += wrong;
    if (zero_masks != zero0) {
      with_zero++;
      refused += signs;
      bad_verdict += ok;
    } else bad_verdict += ok != signs;
    /* step 8 */
    if (ok) {
      accepted++;
      for (int i = 0; i < 1280; i++) z[i] = cen(open(when(add(addk(y[i].U, 1 - G1), e1[i]), verdict)).v);
      bad_sig += !same || !verify(mu, c->ct, z, h);
      hx[top_r - BASE]++;
      hxm[top_m - BASE]++;
      late_accepted += n_.late - late0;
      if (file && saved++ < 10) {
        sig_encode(sig, c->ct, z, h);
        fputc('S', file);
        fwrite(mu, 1, 64, file);
        fwrite(sig, 1, 3309, file);
      }
    }
  }
  printf("attempts %ld\nvoids %ld\nsigns %ld\naccepted %ld\nrejected %ld\nwith_zero %ld\nrefused %ld\nmoved %ld\nnear %ld\n", n, voids, ref_all, accepted, rejected,
         with_zero, refused, moved, near);
  printf("bad_verdict %ld\nbad_class %ld\nbad_w1 %ld\nbad_sig %ld\nvalues %ld\nlate_rejected %ld\nlate_accepted %ld\ncomparisons %ld\ncompared %ld\n", bad_verdict,
         bad_class, bad_w1, bad_sig, n_.values, late_rejected, late_accepted, comparisons, compared);
  hist("rounds_ahead", ha);
  hist("rounds_rejected", hr);
  hist("rounds_accepted", hx);
  hist("rounds_masks_ahead", hxm);
}
/* One coefficient of the low part, with slots, masks and openings at their ends in most cases */
static long edge_n, edge_bad, edge_moved;
static void edge_one(u32 w, int e, int e0, int u) {
  low_t a;
  u64 r = rnd();
  u32 s = md((Q - 1) / 2 - 16 * (i64)w), x = WB ? md((i64)s + u - 15) : s;
  int c = r & 7, r0, w1 = high(w, &r0);
  after = 0;
  force_u = u;
  /* D = 0, 1 or q - 1, a slot at an end, or a slot next to the value */
  force_slot = c > 5 ? (i64)-1
                     : (i64)(c == 0   ? x
                             : c == 1 ? md((i64)x - 1)
                             : c == 2 ? md((i64)x + 1)
                             : c == 3 ? 0
                             : c == 4 ? Q - 1
                                      : md((i64)x + (i64)(rnd() % 300) - 150));
  round_ahead(&a, cst(w));
  after = 1;
  sv got = open_digits(&a, 1), E = pub(md(e), got);
  int ref = ref_low(w, e, e0), out;
  long b = zero_masks;
  if (WB) out = test_window(&a, E, e0).v;
  else {
    int k = r >> 8 & 7;
    force_o = k > 2 ? (i64)-1 : (i64)(k == 0 ? md((i64)(rnd() % 7000) - 3500) : k == 1 ? md((i64)(rnd() % 40) - 20 + 16 * (i64)e0) : md((i64)(rnd() % 4200) - 2100));
    if (k == 3) force_slot = 0;
    if (k == 4) force_slot = Q - 1;
    sv t = test_low_arc(&a, E);
    out = t.v ? 2 : (int)hint_after_arc(&a, e0, t).v;
    if (b != zero_masks) return;
  }
  edge_n++;
  if (a.w1 != w1) {
    edge_moved++;
    edge_bad += !WB || r0 != G2 || a.w1 != w1 + 1 || out != 2 || ref != 2;
  } else edge_bad += out != ref;
}
static int edge_e0(u32 w, int e, u64 r) {
  static const int fixed[10] = {196, 197, 198, 199, 200704, -196, -197, -198, -199, -200704};
  int r0;
  high(md((i64)w - e), &r0);
  int d = (r & 3) == 0 ? fixed[(r >> 2) % 10] : (r & 3) == 1 ? (int)((r >> 2) % 401409) - 200704 : (r0 > 0 ? G2 - r0 : -G2 - r0) + (int)((r >> 2) % 5) - 2;
  return d > 200704 ? 200704 : d < -200704 ? -200704 : d;
}
static void edge_low(void) {
  static const int cells[4] = {0, 1, 7, 15};
  i64 W = 1 << WB;
  /* all w within 400 of an end of four cells, with each e */
  for (int ci = 0; ci < 4; ci++)
    for (int side = -1; side <= 1; side += 2)
      for (int off = -400; off <= 400; off++)
        for (int e = -BETA; e <= BETA; e++) {
          int close = abs(off) <= 2 || abs(abs(off - e) - 197) <= 1;
          for (int k = 0; k < (close && WB ? 16 : 1); k++) {
            u32 w = md(2 * (i64)G2 * cells[ci] + side * G2 + off);
            u64 r = rnd();
            force_m = (r & 3) == 0 ? 0 : (r & 3) == 1 ? W - 1 : -1;
            int e0 = edge_e0(w, e, rnd()), u = close ? k : rnd() & 15;
            edge_one(w, e, e0, u);
          }
        }
  /* at the edge of a hint */
  for (int ci = 0; ci < 4; ci++)
    for (long k = 0; k < 150000; k++) {
      int e0 = k & 1 ? (int)(rnd() % 401409) - 200704 : (k & 2 ? 200704 : -200704), e = (int)(rnd() % 393) - BETA,
          rr = (e0 > 0 ? G2 - e0 : -G2 - e0) + (int)(rnd() % 5) - 2;
      u64 r = rnd();
      force_m = (r & 3) == 0 ? 0 : (r & 3) == 1 ? W - 1 : -1;
      edge_one(md(2 * (i64)G2 * cells[ci] + rr + e), e, e0, rnd() & 15);
    }
  /* O next to the ends of its range */
  if (WB)
    for (int ci = 0; ci < 4; ci++)
      for (long k = 0; k < 100000; k++) {
        i64 m = k & 1 ? rnd() % W : (k & 2 ? W - 1 : 0);
        int e = (int)(rnd() % 393) - BETA, e0 = k & 4 ? (k & 8 ? 200704 : -200704) : (int)(rnd() % 401409) - 200704, off = (int)(rnd() % 7) - 3;
        force_m = m;
        edge_one(md(2 * (i64)G2 * cells[ci] + m + e + off), e, e0, rnd() & 15);
      }
  printf("cases %ld\nmoved %ld\nbad_low %ld\n", edge_n, edge_moved, edge_bad);
}
/* One coefficient of the response within 1,100 of an end or around the middle, with each e: the flag, the arc test, the test of a cell and the polynomial I */
static void edge_z(void) {
  long n = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0;
  for (int part = 0; part < 3; part++)
    for (int off = 0; off < 1100; off++)
      for (int e = -BETA; e <= BETA; e++) {
        coef c;
        after = 0;
        c.b = bits(20);
        c.b.val = part == 0 ? off : part == 1 ? (1 << 20) - 1 - off : (1 << 19) - 550 + off;
        c.U = field(c.b, 0, 20);
        int ref = ref_z((int)c.U.v - G1 + 1, e), k = rnd() & 7;
        sv F = residue_test(addk(ones(c.b, 9, 11), ENDS));
        b4 += (int)F.v != is_near(c.U.v);
        after = 1;
        long z0 = zero_masks;
        force_o = k < 3 ? (i64)md((i64)(rnd() % 900) - 450) : (i64)-1;
        if (k == 3) force_slot = 0;
        if (k == 4) force_slot = Q - 1;
        int t = test_z_arc(&c, cst(e)).v;
        if (z0 == zero_masks) b1 += t != ref;
        sv x = addk(mul(F, addk(near_dist(&c), e - 512 + (fault == Z_SHIFTED))), 1219);
        force_narrow = k < 2 ? (i64)(rnd() % 1416) : k == 2 ? (i64)(1416 + rnd() % 40) : k == 3 ? (i64)(Q - 1 - rnd() % 2000) : (i64)-1;
        b2 += (int)narrow(x).v != ref;
        b3 += (int)horner(I_coef, 1415, md((i64)x.v - 707)) != ref;
        n++;
      }
  printf("cases %ld\nbad_flag %ld\nbad_arc %ld\nbad_cell %ld\nbad_polynomial %ld\n", n, b4, b1, b2, b3);
}
/* The draw X next to each threshold, and then nonces with 0 to 41 near coefficients, sorted and placed */
static void edge_count(long n) {
  static coef y[1280];
  static sort_t so;
  static place_t pl;
  static sv e[1280];
  u8 X[164];
  sv nu[NS];
  long nc = 0, bc = 0, bs = 0, bp = 0;
  after = 0;
  for (int j = 0; j < NS; j++)
    for (int k = 0; k < 60; k++) {
      for (int i = 0; i < 164; i++) X[i] = COUNT[j][i] - '0';
      if (k == 1) {
        int i = 163;
        while (!X[i]) X[i--] = 1;
        X[i] = 0;
      } else if (k == 2) {
        int i = 163;
        while (X[i]) X[i--] = 0;
        X[i] = 1;
      } else if (k == 3) memset(X, j & 1, 164);
      else if (k > 3)
        for (int i = lead[j] + rnd() % (164 - lead[j]); i < 164; i++) X[i] = rnd() & 1;
      force_X = X;
      draw_count(nu);
      force_X = 0;
      for (int l = 0; l < NS; l++) {
        int c = 0;
        for (int i = 0; i < 164 && !c; i++) c = (COUNT[l][i] - '0') - X[i];
        bc += (int)nu[l].v != (c > 0);
        nc++;
      }
    }
  for (long it = 0; it < n; it++) {
    int m = it % (NS + 1), span = it & 1 ? 1280 : 64, at = rnd() % (1281 - span), ref = 0;
    after = 0;
    for (int i = 0; i < 1280; i++) {
      y[i].b = bits(20);
      y[i].b.val = 512 + rnd() % ((1 << 20) - 1024);
      e[i] = cst((int)(rnd() % 61) - 30);
    }
    for (int j = 0; j < m;) {
      int i = at + rnd() % span;
      if (!is_near(y[i].b.val)) {
        int o = 240 + rnd() % 272;
        if ((it & 2) && j == (int)(it / 7) % m) o = 160 + rnd() % 80;
        y[i].b.val = rnd() & 1 ? o : (1 << 20) - 1 - o;
        j++;
      }
    }
    for (int i = 0; i < 1280; i++) {
      y[i].U = field(y[i].b, 0, 20);
      ref |= ref_z((int)y[i].U.v - G1 + 1, cen(e[i].v));
    }
    sort_ahead(&so, y);
    after = 1;
    bs += (int)test_sorted(&so, y, e).v != ref;
    /* X just under threshold m gives m near coefficients */
    for (int i = 0; i < 164; i++) X[i] = m ? COUNT[m - 1][i] - '0' : 1;
    if (m) {
      int i = 163;
      while (!X[i]) X[i--] = 1;
      X[i] = 0;
    }
    force_X = X;
    after = 0;
    do place(&pl, y);
    while (pl.voided);
    force_X = 0;
    int nn = 0, rf = 0;
    for (int i = 0; i < 1280; i++) {
      nn += is_near(y[i].U.v);
      if (it & 2) e[i] = cst(y[i].U.v < 512 ? 196 : -196);
      rf |= ref_z((int)y[i].U.v - G1 + 1, cen(e[i].v));
    }
    after = 1;
    bp += nn != m || (int)test_placed(&pl, y, e).v != rf;
  }
  printf("cases %ld\nbad_count %ld\nbad_sorted %ld\nbad_placed %ld\n", nc + 2 * n, bc, bs, bp);
}
/* Comparisons on each threshold: at the threshold, next to it and with each bit flipped. strict counts the cases that tell >= from >. */
static void compare(void) {
  static const int len[3] = {23, 19, 11}, steps[3] = {5, 3, 3};
  static const u32 top[3] = {Q - 1, 523776, 2046};
  long n = 0, b = 0, strict = 0;
  after = 0;
  for (int k = 0; k < 3; k++)
    for (u32 t = 0; t <= top[k]; t++)
      for (int j = -3; j < len[k]; j++) {
        i64 v = j < 0 ? (i64)t + j + 2 : t ^ 1u << j;
        if (v < 0 || v >= 1 << len[k]) continue;
        num N = {v, 1, 1};
        int g = ge(N, len[k], cst(t), steps[k]).v;
        b += g != (v >= t);
        strict += g != (v > t);
        n++;
      }
  for (u32 t = 0; t <= 128; t++)
    for (u32 v = 0; v < 128; v++) {
      num N = {v | (rnd() << 7 & 0x7fff80), 1, 1};
      b += (int)ge7(N, cst(t)).v != (v >= t);
      n++;
    }
  for (WB = 14; WB <= 15; WB++) {
    low_t a;
    after = 1;
    for (u32 t = 1; t < 1u << WB; t++)
      for (int j = -3; j < WB; j++) {
        i64 v = j < 0 ? (i64)t + j + 2 : t ^ 1u << j;
        if (v < 0 || v >= 1 << WB) continue;
        num N = {v, 1, 1};
        a.m = N;
        sv top;
        int have = 0;
        b += (int)window_ge(&a, cst(t), &top, &have).v != (v >= t);
        n++;
      }
  }
  printf("cases %ld\nbad_comparison %ld\nstrict %ld\n", n, b, strict);
}
static void packed_hints(long n) {
  static sv h[1536];
  u8 out[1536];
  long b = 0;
  after = 1;
  for (long it = 0; it < n; it++) {
    for (int i = 0; i < 1536; i++) h[i] = cst(it == 0 ? 1 : it & 1 ? rnd() & 1 : (rnd() & 15) != 0);
    open_hints(h, 1536, out);
    for (int i = 0; i < 1536; i++) b += out[i] != h[i].v;
  }
  printf("cases %ld\nbad_bits %ld\n", n, b);
}
int main(int ac, char **av) {
  if (ac < 6) stop("Use: MODE X N SEED FAULT [FILE]");
  const char *mode = av[1];
  int x = atoi(av[2]);
  long n = atol(av[3]);
  while (fault < NFAULTS && strcmp(av[5], fault_name[fault])) fault++;
  if (fault == NFAULTS) stop("No such fault.");
  setup(atoll(av[4]));
  expand_I = !strcmp(mode, "expanded");
  if ((expand_I || !strcmp(mode, "attempts")) && (x < 0 || x > 4) || !strcmp(mode, "low") && x && x != 14 && x != 15) stop("Bad X.");
  if (expand_I || !strcmp(mode, "attempts")) {
    FILE *file = ac > 6 ? fopen(av[6], "wb") : 0;
    attempts(x, n, file);
    if (file) fclose(file);
  } else if (!strcmp(mode, "low")) {
    WB = x;
    edge_low();
  } else if (!strcmp(mode, "response")) edge_z();
  else if (!strcmp(mode, "count")) edge_count(n);
  else if (!strcmp(mode, "compare")) compare();
  else if (!strcmp(mode, "hints")) packed_hints(n);
  else stop("No such mode.");
  faults();
  return 0;
}
