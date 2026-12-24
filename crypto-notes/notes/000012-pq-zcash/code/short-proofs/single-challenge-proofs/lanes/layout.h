// The layout of a lane: one BLAKE3 call in 8,192 wires, with gates of degree at most 3 and two families of glue.
#pragma once
#include "../common/payment.h"
constexpr int H = 8192, MSG = 0, CUR = 512, BUS = 768, SUMS = 1024, EQUATIONS = 7936;
// Public bits of a lane: the output, the counter, switching bits and the two selectors.
enum { P_OUT = 0, P_TYPE = 256, P_LEFT = 259, P_PATH, P_BUS, P_ZERO, P_PUB, P_NF, P_SEL, P_ALL = P_SEL + 2 };
static int public_bit(const Statement& st, int j, int i) {
  Role r = role(j); int p = pub_index(j);
  if (i < P_TYPE) return p >= 0 && st.pub[p][i / 32] >> i % 32 & 1;
  if (i < P_LEFT) return r >> (i - P_TYPE) & 1;
  switch (i) {
    case P_LEFT: return r == PK || r == IN || r == CM;  // the left half is the running value
    case P_PATH: return r == PATH;                      // bit 0 of the bus says which half it is
    case P_BUS: return r == NF || r == IN;              // the right half is on the bus
    case P_ZERO: return r == PK;
    case P_PUB: return p >= 0;
    case P_NF: return r == NF;                          // pass on the left half in place of the output
    case P_SEL: return r == NF || chained(j);
    default: return r == NF || r == PK;
  }
}

struct Record : Plain {  // notes the result of every sum
  u32* at;
  u32 add3(u32 a, u32 b, u32 c) { return *at++ = a + b + c; }
  u32 add2(u32 a, u32 b) { return *at++ = a + b; }
};
typedef std::array<u32, H / 32> Lane;
static std::vector<Lane> fill_table(const Witness& w) {
  std::vector<Lane> t(CALLS);
  for (int j = 0; j < CALLS; j++) {
    u32* x = t[j].data(); Role r = role(j); u32 out[8];
    memcpy(x, w.m[j], 64); memcpy(x + CUR / 32, w.m[j] + 8 * w.dir[j], 32); memset(x + BUS / 32, 0, 32);
    if (r == NF || r == IN) memcpy(x + BUS / 32, w.m[j] + 8, 32);
    if (r == PK) memcpy(x + BUS / 32, w.m[j - 1] + 8, 32);
    if (r == PATH) x[BUS / 32] = w.dir[j];
    Record rec; rec.at = x + SUMS / 32; compress(rec, w.m[j], u32(r), out);
  }
  return t;
}

// Evaluates all constraints on wire values w and public values pb in any ring E of characteristic 2.
// Each constraint packs e equations, with the powers of Y as the basis.
template <class E> struct Constraints {
  typedef std::array<E, 32> W;
  const E* w; int e, next = SUMS, count = 0; E* dst;
  void emit(const E& x) { E& d = dst[count / e]; d = count % e ? d.timesY() + x : x; count++; }
  W constant(u32 c) { W o; for (int i = 0; i < 32; i++) o[i] = E::bit(c >> i & 1); return o; }
  W add2(const W& s, const W& j) {  // Lemma E5: the carries o + s + j must be those of s + j
    W o; E carry = w[next] + s[0] + j[0]; emit(carry);
    for (int i = 0; i < 32; i++) o[i] = w[next + i];
    for (int i = 0; i < 31; i++) { E up = o[i + 1] + s[i + 1] + j[i + 1]; emit((o[i] + j[i]) * (o[i] + s[i]) + carry + up); carry = up; }
    next += 32; return o;
  }
  W add3(const W& a, const W& b, const W& c) {
    W s, j; j[0] = E::bit(0);
    for (int i = 0; i < 32; i++) { s[i] = a[i] + b[i] + c[i]; if (i < 31) j[i + 1] = (a[i] + b[i]) * (a[i] + c[i]) + a[i]; }
    return add2(s, j);
  }
  W xor_rot(const W& a, const W& b, int n) { W o; for (int i = 0; i < 32; i++) o[i] = a[(i + n) % 32] + b[(i + n) % 32]; return o; }
  W last(const W& a, const W& b, int) { return xor_rot(a, b, 0); }
  // gates: ceil(EQUATIONS / e) values; in, out: ceil(256 / e) values for each family
  Constraints(const E* w_, const E* pb, int e_, E* gates, E* in, E* out) : w(w_), e(e_), dst(gates) {
    W m[16], o[8], type = constant(0);
    for (int i = 0; i < 512; i++) m[i / 32][i % 32] = w[MSG + i];
    for (int i = 0; i < 3; i++) type[i] = pb[P_TYPE + i];
    compress(*this, m, type, o);
    E either = pb[P_LEFT] + pb[P_PATH], right = pb[P_PATH] * w[BUS];
    for (int i = 0; i < 256; i++) {
      const E &lo = w[MSG + i], &hi = w[MSG + 256 + i];
      emit(either * (w[CUR + i] + lo) + right * (lo + hi));
      emit(pb[P_BUS] * (w[BUS + i] + hi) + pb[P_ZERO] * hi);
      emit(pb[P_PUB] * o[i / 32][i % 32] + pb[P_OUT + i]);
    }
    int per = (256 + e - 1) / e;
    for (int f = 0; f < 2; f++) {
      dst = in + f * per; count = 0; for (int i = 0; i < 256; i++) emit(w[(f ? BUS : CUR) + i]);
      dst = out + f * per; count = 0;
      for (int i = 0; i < 256; i++) { const E& y = o[i / 32][i % 32]; emit(f ? w[BUS + i] : y + pb[P_NF] * (y + w[MSG + i])); }
    }
  }
};
