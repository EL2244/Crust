// Integer routines: a ChaCha20 stream, an exact discrete Gaussian sampler, ring products and the Klein table kernel.
// The Gaussian sampler is that of Canonne, Kamath and Steinke, The Discrete Gaussian for Differential Privacy,
// arXiv:2004.00010. "Qn" means a fixed-point number with n fractional bits.
#include <stdint.h>
#include <string.h>

typedef int64_t i64;
typedef uint64_t u64;
typedef __int128 i128;
typedef unsigned __int128 u128;

/* ---- ChaCha20, used as a stream of 64-bit words ---- */

static uint32_t state[16], block[16];
static int used = 8;

#define ROT(x, n) ((x << n) | (x >> (32 - n)))
#define QUARTER(a, b, c, d) \
  a += b; d ^= a; d = ROT(d, 16); c += d; b ^= c; b = ROT(b, 12); \
  a += b; d ^= a; d = ROT(d, 8);  c += d; b ^= c; b = ROT(b, 7);

static void refill(void) {
  uint32_t *x = block;
  memcpy(x, state, 64);
  for (int i = 0; i < 10; i++) {
    QUARTER(x[0], x[4], x[8], x[12]) QUARTER(x[1], x[5], x[9], x[13])
    QUARTER(x[2], x[6], x[10], x[14]) QUARTER(x[3], x[7], x[11], x[15])
    QUARTER(x[0], x[5], x[10], x[15]) QUARTER(x[1], x[6], x[11], x[12])
    QUARTER(x[2], x[7], x[8], x[13]) QUARTER(x[3], x[4], x[9], x[14])
  }
  for (int i = 0; i < 16; i++) x[i] += state[i];
  if (!++state[12]) state[13]++;
  used = 0;
}

void seed(const char *key) {
  memcpy(state, "expand 32-byte k", 16);
  memcpy(state + 4, key, 32);
  memset(state + 12, 0, 16);
  used = 8;
}

u64 next64(void) {
  u64 r;
  if (used == 8) refill();
  memcpy(&r, block + 2 * used++, 8);
  return r;
}

void rnd(u64 *out, int n) {
  while (n--) *out++ = next64();
}

/* ---- exact samplers ---- */

// Uniform on [0, n), by rejection.
static u128 below(u128 n) {
  if (n <= 1) return 0;
  if (!(n >> 64)) {
    u64 mask = ~0ULL >> __builtin_clzll((u64)n - 1), r;
    do r = next64() & mask; while (r >= (u64)n);
    return r;
  }
  u64 mask = ~0ULL >> __builtin_clzll((u64)(n >> 64));
  u128 r;
  do {
    r = (u128)(next64() & mask) << 64;
    r |= next64();
  } while (r >= n);
  return r;
}

// Bernoulli(exp(-num/den)) for num <= den, and then for any num.
static int bernoulli_exp1(u128 num, u128 den) {
  u64 k = 1;
  while (below(den * k) < num) k++;
  return k & 1;
}

static int bernoulli_exp(u128 num, u128 den) {
  for (; num > den; num -= den)
    if (!bernoulli_exp1(1, 1)) return 0;
  return bernoulli_exp1(num, den);
}

// count samples with weight exp(-x^2 / 2s^2), where s^2 = num/den.
void dg(i64 *out, int count, u64 num, u64 den) {
  u64 t = 1;  // becomes floor(s) + 1
  while ((u128)t * t * den <= num) t *= 2;
  u64 lo = t / 2;
  while (t - lo > 1) {
    u64 mid = (t + lo) / 2;
    if ((u128)mid * mid * den <= num) lo = mid; else t = mid;
  }
  for (int i = 0; i < count; i++)
    for (;;) {
      u64 u = below(t), v = 0;
      if (!bernoulli_exp1(u, t)) continue;
      while (bernoulli_exp1(1, 1)) v++;
      int minus = next64() & 1;
      if (minus && !u && !v) continue;
      u64 y = u + t * v;
      i128 e = (i128)y * t * den - num;
      if (bernoulli_exp((u128)(e * e), (u128)2 * num * den * t * t)) {
        out[i] = minus ? -(i64)y : (i64)y;
        break;
      }
    }
}

/* ---- ring products ---- */

// out[r] = sum over l of a[r][l] * b[l] in Z[X]/(X^d + 1), for r < rows and l < n.
void mv(i64 *out, const i64 *a, const i64 *b, int rows, int n, int d) {
  i64 e[512];
  memset(out, 0, 8 * rows * d);
  for (int l = 0; l < n; l++) {
    for (int i = 0; i < d; i++) {
      e[i] = -b[l * d + i];
      e[d + i] = b[l * d + i];
    }
    for (int r = 0; r < rows; r++) {
      const i64 *x = a + (r * n + l) * d;
      i64 *y = out + r * d;
      for (int i = 0; i < d; i++) {
        i64 c = x[i];
        const i64 *p = e + d - i;
        for (int j = 0; j < d; j++) y[j] += c * p[j];
      }
    }
  }
}

/* ---- the Klein table kernel; kernel_error.py bounds its error ---- */

typedef struct { u64 w[4]; } u256;

static u64 coarse[256], fine[256];  // 2^(31 - i/2^8) and 2^(31 - i/2^16), rounded

void tables(const u64 *a, const u64 *b) {
  memcpy(coarse, a, sizeof coarse);
  memcpy(fine, b, sizeof fine);
}

static void add(u256 *a, const u256 *b) {
  u128 carry = 0;
  for (int i = 0; i < 4; i++) {
    carry += (u128)a->w[i] + b->w[i];
    a->w[i] = carry;
    carry >>= 64;
  }
}

static int less(const u256 *a, const u256 *b) {
  for (int i = 3; i >= 0; i--)
    if (a->w[i] != b->w[i]) return a->w[i] < b->w[i];
  return 0;
}

// About 2^(223 - c u^2), for c and u in Q56. Returns 0, with weight 0, once c u^2 reaches 185.
static int weight(u256 *out, i64 c, i128 u) {
  u128 a = (u128)(u < 0 ? -u : u) >> 16;      // Q40
  u128 e = ((a * a >> 32) * (u128)c) >> 88;   // Q16
  memset(out, 0, sizeof *out);
  if (e >= (185 << 16)) return 0;
  u64 m = coarse[(e >> 8) & 255] * fine[e & 255] >> 31;
  int shift = 192 - (int)(e >> 16);
  u128 z = (u128)m << (shift & 63);
  out->w[shift >> 6] = z;
  if (shift >> 6 < 3) out->w[(shift >> 6) + 1] = z >> 64;
  return 1;
}

// One run of the kernel from a point whose inner products with the basis are t (Q44).
// R (Q52) maps t to Gram-Schmidt coordinates, L (Q56) holds the coordinates of the basis vectors, and
// c[i] (Q56) is b_i^2 log2(e) / 2. If draw is set, k is sampled; otherwise it is given.
// Writes the chosen weight and the total weight of each step, and returns 0 if k has mass 0.
int klein(i64 *k, u256 *chosen, u256 *total, const i64 *t, const i64 *R, const i64 *L, const i64 *c, int d, int draw) {
  const i128 one = (i128)1 << 56;
  i128 x[128];
  for (int i = 0; i < d; i++) {
    i128 s = 0;
    for (int m = 0; m <= i; m++) s += (i128)R[i * d + m] * t[m];
    x[i] = s >> 40;
  }
  for (int i = d - 1; i >= 0; i--) {
    i64 centre = -(i64)((x[i] + one / 2) >> 56);  // entry o of the window stands for centre + o - 64
    i128 u = x[i] + centre * one;
    u256 w[128], *W = total + i;
    int lo = 64, hi = 64;
    memset(W, 0, sizeof *W);
    while (hi < 128 && weight(w + hi, c[i], u + (hi - 64) * one)) add(W, w + hi++);
    while (lo > 0 && weight(w + lo - 1, c[i], u + (lo - 65) * one)) add(W, w + --lo);
    if (draw) {
      u256 r, sum = {{0}};
      u64 mask = ~0ULL >> __builtin_clzll(W->w[3]);
      do {
        rnd(r.w, 4);
        r.w[3] &= mask;
      } while (!less(&r, W));
      int o = lo;
      for (add(&sum, w + o); !less(&r, &sum); add(&sum, w + o)) o++;
      k[i] = centre + o - 64;
    }
    i64 o = k[i] - centre + 64;
    if (o < lo || o >= hi) return 0;
    chosen[i] = w[o];
    for (int l = 0; l < i; l++) x[l] += (i128)k[i] * L[i * d + l];
  }
  return 1;
}
