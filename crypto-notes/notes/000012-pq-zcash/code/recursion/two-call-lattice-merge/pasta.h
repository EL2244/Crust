// Late openings over the Pallas base field F_p: the algebra S = R/a for a = (p, X^8 - omega),
// whose elements are eight field elements, and short representatives in R.
#pragma once
#include <cmath>

#include "pasta_basis.h"
#include "wire.h"

struct Fp {  // in Montgomery form
  u64 limb[4] = {0, 0, 0, 0};
  bool operator==(const Fp& o) const { return !memcmp(limb, o.limb, 32); }
};
constexpr u64 PASTA[4] = {0x992d30ed00000001, 0x224698fc094cf91b, 0, 0x4000000000000000};
constexpr u64 PASTA_INVERSE = 0x992d30ecffffffff;  // -1/p modulo 2^64

static bool below_p(const u64* x) {
  for (int i = 3; i >= 0; i--)
    if (x[i] != PASTA[i]) return x[i] < PASTA[i];
  return false;
}
INLINE Fp operator-(const Fp& a, const Fp& b) {
  Fp r;
  unsigned long long borrow = 0, carry = 0;
  for (int i = 0; i < 4; i++) r.limb[i] = __builtin_subcll(a.limb[i], b.limb[i], borrow, &borrow);
  for (int i = 0; i < 4; i++) r.limb[i] = __builtin_addcll(r.limb[i], PASTA[i] & -borrow, carry, &carry);
  return r;
}
INLINE Fp minus_p_once(const u64* x) {  // from [0, 2p) to [0, p)
  return Fp{{x[0], x[1], x[2], x[3]}} - Fp{{PASTA[0], PASTA[1], PASTA[2], PASTA[3]}};
}
INLINE Fp operator+(const Fp& a, const Fp& b) {
  u64 r[4];
  unsigned long long carry = 0;
  for (int i = 0; i < 4; i++) r[i] = __builtin_addcll(a.limb[i], b.limb[i], carry, &carry);
  return minus_p_once(r);
}
INLINE Fp operator*(const Fp& a, const Fp& b) {  // a b / 2^256, for a below 2^256 and b below p
  u64 t[6] = {0};
  UNROLL for (int i = 0; i < 4; i++) {
    u128 c = 0;
    UNROLL for (int j = 0; j < 4; j++) c += (u128)a.limb[i] * b.limb[j] + t[j], t[j] = c, c >>= 64;
    c += t[4], t[4] = c, t[5] = c >> 64;
    u64 m = t[0] * PASTA_INVERSE;
    c = ((u128)m * PASTA[0] + t[0]) >> 64;
    UNROLL for (int j = 1; j < 4; j++) c += (u128)m * PASTA[j] + t[j], t[j - 1] = c, c >>= 64;
    c += t[4], t[3] = c, t[4] = t[5] + (c >> 64);
  }
  return minus_p_once(t);
}

struct Pasta {
  Fp r2, r3, omega;      // 2^512 and 2^768 as plain integers turn plain integers into Montgomery form
  u64 power[32][5];      // omega^t as a plain integer, in limbs of 52 bits
  Fp offset;             // 2^40 times the sum of the powers
  i32 byte_weight[32][32];  // a short representative of 256^i
  double star[32][32];   // Gram-Schmidt vectors, each divided by its squared norm

  Fp from_plain(const u64* x) const { return Fp{{x[0], x[1], x[2], x[3]}} * r2; }
  Fp to_plain(const Fp& x) const { return x * Fp{{1, 0, 0, 0}}; }

  Pasta() {
    Fp x{{1, 0, 0, 0}};
    for (int i = 0; i < 512; i++) x = x + x;
    r2 = x, r3 = r2 * r2;
    omega = from_plain((const u64*)PASTA_OMEGA);
    u64 one[4] = {1}, shift[4] = {1ULL << 40};
    Fp w = from_plain(one);
    for (int t = 0; t < 32; t++, w = w * omega) {
      u64 plain[5] = {0};
      memcpy(plain, to_plain(w).limb, 32);
      for (int l = 0; l < 5; l++)
        power[t][l] = (u64)(((u128)plain[52 * l / 64 + 1] << 64 | plain[52 * l / 64]) >> 52 * l % 64) & MASK52;
      offset = offset + w * from_plain(shift);
    }
    double full[32][32];
    for (int i = 0; i < 32; i++) {
      for (int l = 0; l < 32; l++) full[i][l] = PASTA_BASIS[i][l];
      for (int j = 0; j < i; j++) {
        double mu = 0;
        for (int l = 0; l < 32; l++) mu += PASTA_BASIS[i][l] * star[j][l];
        for (int l = 0; l < 32; l++) full[i][l] -= mu * full[j][l];
      }
      double square = 0;
      for (double y : full[i]) square += y * y;
      for (int l = 0; l < 32; l++) star[i][l] = full[i][l] / square;
    }
    for (int i = 0; i < 32; i++) {
      for (int l = 0; l < 32; l++) byte_weight[i][l] = i ? 256 * byte_weight[i - 1][l] : l == 0;
      round_off(byte_weight[i]);
    }
  }

  // Babai's nearest plane. Rounding errors could only lengthen x, never change its class.
  void round_off(i32* x) const {
    for (int i = 31; i >= 0; i--) {
      double mu = 0;
      for (int l = 0; l < 32; l++) mu += x[l] * star[i][l];
      i32 m = std::lrint(mu);
      for (int l = 0; l < 32; l++) x[l] -= m * PASTA_BASIS[i][l];
    }
  }

  // A short polynomial g in Y = X^8 with g(omega) = x
  void represent(const Fp& x, i32 g[32]) const {
    Fp plain = to_plain(x);
    for (int l = 0; l < 32; l++) g[l] = 0;
    for (int i = 0; i < 32; i++)
      for (int l = 0; l < 32; l++) g[l] += ((const u8*)plain.limb)[i] * byte_weight[i][l];
    round_off(g);
  }

  // x modulo a, eight field elements per ring element, for coefficients below 2^40
  std::vector<Fp> reduce(const Vec& x) const {
    std::vector<Fp> out(8 * x.n);
    for (int g = 0; g < x.groups(); g++)
      for (int j = 0; j < 8; j++) {
        V s[6] = {ZERO, ZERO, ZERO, ZERO, ZERO, ZERO};
        for (int t = 0; t < 32; t++) {
          V a = add(load8(&x.at(8 * g, 8 * t + j)), splat(1ULL << 40));
          UNROLL for (int l = 0; l < 5; l++)
            s[l] = mul_lo(s[l], a, splat(power[t][l])), s[l + 1] = mul_hi(s[l + 1], a, splat(power[t][l]));
        }
        for (int lane = 0; lane < 8 && 8 * g + lane < x.n; lane++) {
          u64 wide[8] = {0};  // the sum of s[l] 2^(52 l), below 2^302
          u128 carry = 0;
          for (int l = 0; l < 6; l++) {
            carry += (u64)s[l][lane];
            u128 placed = (carry & MASK52) << 52 * l % 64;
            wide[52 * l / 64] |= placed, wide[52 * l / 64 + 1] |= placed >> 64;
            carry >>= 52;
          }
          out[8 * (8 * g + lane) + j] = from_plain(wide) + Fp{{wide[4]}} * r3 - offset;
        }
      }
    return out;
  }

  // The sum of a_i b_i in S over vectors of elements of S
  std::vector<Fp> inner(const std::vector<Fp>& a, const std::vector<Fp>& b) const {
    Fp sum[16];
    for (size_t e = 0; e < a.size(); e += 8)
      for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) sum[i + j] = sum[i + j] + a[e + i] * b[e + j];
    std::vector<Fp> out(8);
    for (int j = 0; j < 8; j++) out[j] = sum[j] + sum[j + 8] * omega;
    return out;
  }
};
static const Pasta PALLAS;

// The claim e^T (M mod a) = u' with e = (1, r, r^2, ...). It lies on the side opposite to the
// parent's, like every claim that a merge settles.
struct LateOpening {
  Fp point;
  std::vector<Fp> values;  // u'

  std::vector<Fp> weights(int n) const {
    u64 one[4] = {1};
    std::vector<Fp> e(n, PALLAS.from_plain(one));
    for (int a = 1; a < n; a++) e[a] = e[a - 1] * point;
    return e;
  }
  Vec lifted_weights(int n) const {  // e as short elements of R
    Vec out(n);
    out.zero();
    std::vector<Fp> e = weights(n);
    for (int a = 0; a < n; a++) {
      i32 g[32];
      PALLAS.represent(e[a], g);
      for (int t = 0; t < 32; t++) out.at(a, 8 * t) = g[t];
    }
    return out;
  }
  // e^T v = u' psi in S, given psi modulo a
  bool check(const Vec& v, const std::vector<Fp>& psi) const {
    std::vector<Fp> e = weights(v.n), reduced_v = PALLAS.reduce(v), left(8);
    for (int a = 0; a < v.n; a++)
      for (int j = 0; j < 8; j++) left[j] = left[j] + e[a] * reduced_v[8 * a + j];
    return left == PALLAS.inner(values, psi);
  }
};

static void put_field(Bytes& out, const Fp& x) { put(out, PALLAS.to_plain(x)); }
static Fp get_field(Reader& in) {
  Fp x = in.get<Fp>();
  if (!below_p(x.limb)) in.ok = false;
  return PALLAS.from_plain(x.limb);
}
