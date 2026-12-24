// The lane scheme of Section B.2 in the format of Section C: keys, wallet and verifier.
#pragma once
#include <cstdio>
#include <memory>
#include "../common/format.h"
#include "../common/gauss.h"
#include "../common/pack.h"
#include "binary.h"
#include "layout.h"
typedef std::vector<int32_t> Ints;

struct Shape {  // one line of shapes.txt
  u64 l, kp, n, m0, n2, Q, d, d1, d2, v0, v1, op2, u0, u1, u2, bits[4], bits2[4], b0, b1, b20, b21, bh, rice[9];
  bool read(FILE* f) { for (u64* p = &l; p < &l + sizeof(Shape) / 8; p++) if (fscanf(f, "%lu", p) != 1) return false; return true; }
};

template <int L> struct Lanes {
  typedef Fe<L, u64> F; typedef Fe<L, U8x> F8;
  static constexpr int e = L - 1, k = CALLS, D = 128, NP = (2 * k + 9) / 8 * 8, LP = (L + 31) / 32 * 32;
  static constexpr int NG = (EQUATIONS + e - 1) / e, PER = (256 + e - 1) / e, NJ = 2 * PER;
  struct Row { alignas(64) u64 w[3][NP];  // values at the NP points beyond the lanes
    F get(int i) const { return {{w[0][i], w[1][i], w[2][i]}}; }
    void put(int i, const F& x) { for (int t = 0; t < 3; t++) w[t][i] = x.w[t]; }
    F8 get8(int b) const { F8 x; for (int t = 0; t < 3; t++) x.w[t] = *(const U8x*)&w[t][8 * b]; return x; }
    void put8(int b, const F8& x) { for (int t = 0; t < 3; t++) *(U8x*)&w[t][8 * b] = x.w[t]; } };

  Shape s; Mod mod; Ntt ntt;
  int kp, n, m0, W, VQ, VJ, V_, H2, n2, W2; u64 R[4], R2[4];
  std::unique_ptr<Key> key, key2; std::unique_ptr<Format> fmt;
  F omega, alpha[k], dz[k], pts[NP]; Row zrow, zinv; std::vector<Row> lag, interp;
  std::vector<u64> wpow; alignas(64) int16_t cosT[L / 2 + 1][LP], sinT[L / 2 + 1][LP];
  u32 cdt[2][48], accept[2 * L];
  Gauss gr0, gr1, ge0, ge1, gl0, gl1, gu0, gu1, gu2, gn0, gn1, gn2;

  // For tests. A fault makes the wallet break one check, and "off" removes checks from the verifier.
  enum Fault { NONE, LONG_Z, LONG_NU, LONG_T, LONG_Z1, LONG_NU1A, LONG_NU1B, LONG_Z2, LONG_NU2A, LONG_NU2B, FALSE_J };
  enum Check { BETA0 = 1, BETA1 = 2, RING0 = 4, RING1 = 8, GATES = 16, READ_J = 32, GLUE = 64 };
  int fault = NONE, off = 0;

  int posQ(int t) const { return t < NG ? t * VQ : NG * VQ + (t - NG) * (VJ + VQ); }  // gates first, then glue
  int posJ(int t) const { return posQ(NG + t) + VQ; }
  size_t ring_at(int i) const { return size_t(k + e) * W + size_t(i) * W2 * e * 2; }  // place in x_1

  Lanes(const Shape& sh, const u8* seed, int digest_bits, int gh, int gs)
      : s(sh), mod(Mod(sh.Q).init()), ntt(mod, D), gr0(s.v0), gr1(s.v1), ge0(s.d1 * s.d1 * s.v0), ge1(s.d1 * s.d1 * s.v1),
        gl0(4 * s.d1 * s.d1 * s.v0, 2), gl1(4 * s.d1 * s.d1 * s.v1), gu0(4 * s.u0, 2), gu1(4 * s.u1, 2), gu2(4 * s.u2, 2),
        gn0(s.u0), gn1(s.u1), gn2(s.u2) {
    center = {i64(s.Q), 1.0 / s.Q}; kp = s.kp; n = s.n; m0 = s.m0; W = n + H; n2 = s.n2;
    VQ = (2 * k + kp - 1) / kp; VJ = (k + kp - 1) / kp; V_ = VQ + 2 * VJ; H2 = posQ(NG + NJ); W2 = n2 + V_;
    for (int i = 0; i < 4; i++) R[i] = (s.Q - 1 >> s.bits[i]) + 1, R2[i] = (s.Q - 1 >> s.bits2[i]) + 1;
    Stream g(seed, 1);
    key.reset(new Key(mod, W / D, m0 / D, D, g)); key2.reset(new Key(mod, W2, H2, e, g));
    u8 ctx[32]; Sponge(24).absorb("lanes, payment of 74 calls, eta 5.39", 36).absorb(seed, 32).absorb(&s, sizeof s).finish(0x1f).squeeze(ctx, 32);
    fmt.reset(new Format(mod, ring_at(kp + 3), s.bh, digest_bits, 12, gh, gs, ctx, g));
    // points, Lagrange bases and the interpolation matrix for degree 2k
    omega = F{{3, 0, 0}}; F p = omega;
    for (int j = 0; j < k; j++) alpha[j] = p, p = p * omega;
    for (int i = 0; i < NP; i++) pts[i] = p, p = p * omega;
    for (int j = 0; j < k; j++) { dz[j] = F::bit(1); for (int i = 0; i < k; i++) if (i != j) dz[j] = dz[j] * (alpha[j] + alpha[i]); }
    lag.resize(k); interp.assign(2 * k + 1, Row{});
    for (int i = 0; i < NP; i++) {
      F z = vanish(pts[i]); zrow.put(i, z); zinv.put(i, z.inverse());
      for (int j = 0; j < k; j++) lag[j].put(i, z * (dz[j] * (pts[i] + alpha[j])).inverse());
    }
    int N = 2 * k + 1; std::vector<F> all(N + 1, F::bit(0)); all[0] = F::bit(1);
    for (int i = 0; i < N; i++) for (int c = i + 1; c >= 0; c--) all[c] = (c ? all[c - 1] : F::bit(0)) + all[c] * pts[i];
    for (int i = 0; i < N; i++) {
      std::vector<F> qt(N); F c = all[N], v = F::bit(0);
      for (int t = N - 1; t >= 0; t--) qt[t] = c, c = all[t] + c * pts[i];
      for (int t = N - 1; t >= 0; t--) v = v * pts[i] + qt[t];
      v = v.inverse(); for (int t = 0; t < N; t++) interp[t].put(i, qt[t] * v);
    }
    u64 w = mod.root(L); wpow.resize(L * L); for (int i = 0; i < L * L; i++) wpow[i] = mod.pow(w, i / L * (i % L) % L);
    // tables for the challenge sampler and the tests on embeddings
    const long double PI = acosl(-1.0L);
    for (int r = 0; r <= L / 2; r++) for (int i = 0; i < LP; i++)
      cosT[r][i] = i < L ? lrintl(32767 * cosl(2 * PI * r * i / L)) : 0, sinT[r][i] = i < L ? lrintl(32767 * sinl(2 * PI * r * i / L)) : 0;
    for (int par = 0; par < 2; par++) {
      auto wt = [&](int c) { return expl(-PI * L * c * c / (4.0L * e * e)) * (c ? 2 : 1); };
      long double total = 0; u64 run = 0;
      for (int c = par; c < 400; c += 2) total += wt(c);
      for (int i = 0; i < 48; i++) cdt[par][i] = run += i < 40 ? u64(wt(2 * i + par) / total * 0x1p31L * (1 - 0x1p-40L)) : 0;
    }
    auto f = [&](long double t) { long double a = 0; for (int i = -9; i <= 9; i++) a += expl(-PI * L * L * (i + t) * (i + t) / (e * e)); return a; };
    for (int t = 0; t < 2 * L; t++) accept[t] = u32(f(0.5L) / f(t / (2.0L * L)) * 0x1p32L * (1 - 0x1p-31L));
  }
  F vanish(const F& x) const { F z = F::bit(1); for (int j = 0; j < k; j++) z = z * (x + alpha[j]); return z; }

  // ---- the ring O modulo Q, at the e primitive roots
  void to_slots(const V* x, V* y) const {  // L coefficients in [0, Q)
    for (int r = 1; r < L; r++) {
      V lo = _mm512_setzero_si512(), hi = lo, lo2 = lo, hi2 = lo; const u64* w = &wpow[r * L]; int i = 0;
      for (; i + 1 < L; i += 2) {
        V a = splat(w[i]), b = splat(w[i + 1]);
        lo = LO(lo, x[i], a); hi = HI(hi, x[i], a); lo2 = LO(lo2, x[i + 1], b); hi2 = HI(hi2, x[i + 1], b);
      }
      lo = LO(lo, x[i], splat(w[i])); hi = HI(hi, x[i], splat(w[i]));
      y[r - 1] = mod.reduce(vadd(lo, lo2), vadd(hi, hi2));
    }
  }
  void from_slots(const V* y, V* x) const {  // e coefficients in the power basis
    V t[L], u[L]; u64 li = mod.inv(L), ls = mod.shoup(li); V sum = _mm512_setzero_si512();
    t[0] = sum; for (int r = 1; r < L; r++) t[r] = y[L - 1 - r], sum = mod.fold(vadd(sum, t[r]), mod.q);
    u[0] = sum; to_slots(t, u + 1);
    for (int i = 0; i < e; i++) x[i] = mod.fold(mod.mulc(vsub(vadd(u[i], splat(mod.q)), u[e]), li, ls), mod.q);
  }

  // ---- the challenge
  struct Challenge { F x, z; int8_t C[e][k]; std::vector<std::array<int16_t, LP>> c1, c2; std::vector<i64> power; };
  void embed(const int16_t* c, i64* out, i64 scale) const {  // adds scale |c(zeta)|^2 2^14 at each root
    for (int r = 0; r <= L / 2; r++) {
      int32_t re = 0, im = 0;
      for (int i = 0; i < LP; i++) re += c[i] * cosT[r][i], im += c[i] * sinT[r][i];
      out[r] += scale * (i64(re >> 8) * (re >> 8) + i64(im >> 8) * (im >> 8));
    }
  }
  bool expand(Sponge g, Challenge& ch) const {  // false if Check must reject
    ch.x = F::random(g); ch.z = vanish(ch.x);
    if (ch.x.zero() || ch.z.zero()) return false;
    F pre[k + 1], run = ch.z;
    for (int j = 0; j < k; j++) pre[j] = run, run = run * (dz[j] * (ch.x + alpha[j]));
    run = run.inverse();
    for (int j = k - 1; j >= 0; j--) {
      F c = (run * pre[j]).canonical(), a = F::random(g), b = F::random(g); run = run * (dz[j] * (ch.x + alpha[j]));
      for (int i = 0; i < e; i++) ch.C[i][j] = 2 * a.coef(i) - 1 + (c.coef(i) ? 0 : 2 * b.coef(i) - 1);
    }
    F p1 = run, p2 = run, wx = omega * ch.x;  // run is now 1 / Z(x)
    const double tau = 2 * 3.6 * e / sqrt(2 * M_PI) * (1 - 0x1p-10) * 32767 / 256;
    ch.c1.assign(kp + 1, {}); ch.c2.assign(kp + 1, {}); ch.power.assign(L / 2 + 1, 0);
    for (int i = 0; i <= kp; i++, p1 = p1 * ch.x, p2 = p2 * wx) {
      F cls = p1.canonical(); int16_t* c = ch.c1[i].data(); int sum, tries = 0;
      do {
        if (++tries > 16) return false;
        sum = 0;
        for (int t = 0; t < L; t++) {
          u32 u = g.next32(); int par = cls.coef(t), m = 0; __m512i x = _mm512_set1_epi32(u >> 1);
          for (int b = 0; b < 3; b++) m += __builtin_popcount(_mm512_cmpge_epu32_mask(x, _mm512_loadu_si512(cdt[par] + 16 * b)));
          if (m >= 40) return false;
          sum += c[t] = (u & 1 ? -1 : 1) * (2 * m + par);
        }
      } while (g.next32() >= accept[(sum % (2 * L) + 2 * L) % (2 * L)]);
      int shift = (sum + L / 2 + 100 * L) / L - 100; for (int t = 0; t < L; t++) c[t] -= shift;
      i64 pw[L / 2 + 1] = {0}; embed(c, pw, 1);
      for (int r = 0; r <= L / 2; r++) { if (r && pw[r] > i64(tau * tau)) return false; ch.power[r] += pw[r]; }
      F sh = p2.canonical(); if (2 * sh.weight() > L) sh = sh.complement();
      for (int t = 0, sign = 1; t < L; t++) if (sh.coef(t)) ch.c2[i][t] = sign, sign = -sign;
    }
    return true;
  }
  bool answerable(const Challenge& ch) const {  // the two tests of Section B.4, with a margin for rounding
    const double budget = 2 * M_PI / (4 * 5.39 * 5.39), unit = 32767.0 / 256 * 32767 / 256;
    i64 p2[L / 2 + 1] = {0}; for (auto& c : ch.c2) embed(c.data(), p2, 1);
    for (int r = 0; r <= L / 2; r++) if (1.0 / s.u0 + 1.004 * (ch.power[r] / unit / s.u1 + p2[r] / unit / s.u2) > budget) return false;
    static double A[k][k];
    for (int i = 0; i < k; i++) for (int j = 0; j <= i; j++) {  // Cholesky factorization of op2 I - C^T C
      int dot = 0; for (int a = 0; a < e; a++) dot += ch.C[a][i] * ch.C[a][j];
      double v = (i == j ? s.op2 - 0.01 : 0) - dot; for (int t = 0; t < j; t++) v -= A[i][t] * A[j][t];
      if (i == j) { if (v <= 1e-6) return false; A[i][i] = sqrt(v); } else A[i][j] = v / A[j][j];
    }
    return true;
  }

  // ---- rounded commitments
  u64 round_to(u64 t, u64 step, int bits) const { return u64(i64((i64(t) + i64(step / 2)) * (1.0 / step))) & ((1ULL << bits) - 1); }
  struct Center { i64 q; double inv; i64 operator()(i64 t) const { return t - (i64(t * inv + 4096.5) - 4096) * q; } } center;  // |t| < 4096 Q
  int wire_kind(int v, int i) const { return (v < k ? 0 : 2) + (i >= n); }
  int ring_kind(int v, int row) const { return (v <= kp ? 0 : 2) + (row >= n2); }
  void put_ring(Ints& x1, int v, int row, int i, u64 m) const {
    int b = s.bits2[ring_kind(v, row)], h = b / 2; int32_t* p = &x1[ring_at(v) + 2 * (row * e + i)];
    p[0] = i64(m & ((1ULL << h) - 1)) - (1 << (h - 1)); p[1] = i64(m >> h) - (1 << (b - h - 1));
  }
  u64 get_ring(const Ints& x1, int v, int row, int i) const {
    int b = s.bits2[ring_kind(v, row)], h = b / 2; const int32_t* p = &x1[ring_at(v) + 2 * (row * e + i)];
    return u64(p[0] + (1 << (h - 1))) | u64(p[1] + (1 << (b - h - 1))) << h;
  }
  template <class Out> void wire_key(const int32_t* r, int count, Out out) const {  // out(v, (A;B) r_v)
    Buf<V> x(m0), y(W), row(W / 8);
    for (int v0 = 0; v0 < count; v0 += 8) {
      for (int l = 0; l < 8; l++) for (int i = 0; i < m0; i++) ((i64*)&x[i])[l] = v0 + l < count ? r[size_t(v0 + l) * m0 + i] : 0;
      for (int i = 0; i < m0; i++) x[i] = mod.lift(x[i]);
      for (int c = 0; c < m0; c += D) ntt.fwd(&x[c]);
      key->apply(x.p, y.p);
      for (int c = 0; c < W; c += D) ntt.inv(&y[c]);
      for (int l = 0; l < 8 && v0 + l < count; l++) {
        for (int i = 0; i < W; i += 8) row[i / 8] = _mm512_i64gather_epi64(_mm512_set_epi64(56, 48, 40, 32, 24, 16, 8, 0), (u64*)&y[i] + l, 8);
        out(v0 + l, (const u64*)row.p);
      }
    }
  }
  struct Response { Ints z, z1, z2; };
  // What the masks must be close to: the key applied to the responses, less the challenged combinations.
  void predict(const Ints& x1, const Challenge& ch, const Response& rs, std::vector<i64>& P, std::vector<i64>& P2) const {
    P.resize(size_t(e) * W); P2.resize(2 * W2 * e); Buf<int32_t> sum(size_t(e) * W);
    for (int i0 = 0; i0 < W; i0 += 64) for (int part = 0; part < (i0 < n ? 2 : 1); part++) {  // sum_j C_aj T_j on 16-bit pieces, two calls at a time
      alignas(64) int16_t t[k / 2][128];
      for (int j = 0; j < k; j++) for (int i = 0; i < 64; i++) { int32_t v = x1[size_t(j) * W + i0 + i]; t[j / 2][2 * i + j % 2] = i0 >= n ? v : part ? v >> 12 : v & 4095; }
      for (int a = 0; a < e; a++) {
        V acc[4] = {};
        for (int j = 0; j < k / 2; j++) {
          V c = _mm512_set1_epi32(uint16_t(ch.C[a][2 * j]) | u32(uint16_t(ch.C[a][2 * j + 1])) << 16);
          for (int b = 0; b < 4; b++) acc[b] = _mm512_dpwssd_epi32(acc[b], c, ((V*)t[j])[b]);
        }
        V* o = (V*)&sum[size_t(a) * W + i0];
        for (int b = 0; b < 4; b++) o[b] = _mm512_add_epi32(o[b], _mm512_slli_epi32(acc[b], 12 * part));
      }
    }
    wire_key(rs.z.data(), e, [&](int a, const u64* y) {
      int total = 0; for (int j = 0; j < k; j++) total += ch.C[a][j];
      for (int kind = 0; kind < 2; kind++) {
        i64 half = i64(total) << (s.bits[kind] - 1), step = R[kind];
        const Center c = center; const int32_t* __restrict u = &sum[size_t(a) * W]; i64* __restrict o = &P[size_t(a) * W];
        for (int i = kind ? n : 0, end = kind ? W : n; i < end; i++) { i64 t = c(i64(y[i]) - step * (u[i] + half)); o[i] = t + (t < 0 ? c.q : 0); }
      }
    });
    Buf<V> x(size_t(H2) * e), y(size_t(W2) * e), lo(2 * W2 * e), hi(2 * W2 * e); V in[L], out[e], cs[2][e];
    for (int h = 0; h < 2; h++) for (int p0 = 0; p0 < H2; p0 += 8) {
      const Ints& z = h ? rs.z2 : rs.z1;
      for (int i = 0; i < L; i++) { for (int l = 0; l < 8; l++) ((i64*)&in[i])[l] = p0 + l < H2 ? z[(p0 + l) * L + i] : 0; in[i] = mod.lift(in[i]); }
      to_slots(in, out);
      for (int l = 0; l < 8 && p0 + l < H2; l++) for (int r = 0; r < e; r++) ((u64*)&x[size_t(p0 + l) * e + r])[h] = ((u64*)&out[r])[l];
    }
    key2->apply(x.p, y.p);
    for (int v0 = 0; v0 <= kp; v0 += 8) {
      for (int h = 0; h < 2; h++) {
        for (int i = 0; i < L; i++) { for (int l = 0; l < 8; l++) ((i64*)&in[i])[l] = v0 + l <= kp ? -(h ? ch.c2 : ch.c1)[v0 + l][i] : 0; in[i] = mod.lift(in[i]); }
        to_slots(in, cs[h]);
      }
      for (int row = 0; row < W2; row++) {
        for (int i = 0; i < L; i++) for (int l = 0; l < 8; l++) ((u64*)&in[i])[l] = v0 + l <= kp && i < e ? get_ring(x1, v0 + l, row, i) * R2[row >= n2] : 0;
        to_slots(in, out);
        for (int h = 0; h < 2; h++) for (int r = 0; r < e; r++) { int t = (h * W2 + row) * e + r; lo[t] = LO(lo[t], out[r], cs[h][r]); hi[t] = HI(hi[t], out[r], cs[h][r]); }
      }
    }
    for (int t0 = 0; t0 < 2 * W2; t0 += 8) {
      for (int l = 0; l < 8; l++) for (int r = 0; r < e; r++) { int t = t0 + l;
        ((u64*)&out[r])[l] = t < 2 * W2 ? (u64(_mm512_reduce_add_epi64(mod.reduce(lo[t * e + r], hi[t * e + r]))) + ((u64*)&y[t % W2 * e + r])[t / W2]) % s.Q : 0; }
      from_slots(out, in);
      for (int l = 0; l < 8 && t0 + l < 2 * W2; l++) for (int i = 0; i < e; i++) P2[(t0 + l) * e + i] = ((u64*)&in[i])[l];
    }
  }
  static i128 ring_norm(const i64* y, int len) { i128 a = 0, b = 0; for (int i = 0; i < len; i++) a += i128(y[i]) * y[i], b += y[i]; return L * a - b * b; }  // e |y|^2
  // (N1) and (N2). Also returns the parities of t_a[p], packed by position.
  bool norms(const Ints& x1, const Response& rs, const std::vector<i64>& P, const std::vector<i64>& P2, std::vector<F>& par) const {
    std::vector<u64> word[3]; for (auto& v : word) v.assign(H, 0);
    bool ok = true;
    for (int a = 0; a < e; a++) {
      const int32_t* m = &x1[size_t(k + a) * W]; const i64* p = &P[size_t(a) * W]; u128 sq = 0; u64 zz = 0; i64 big = 0;
      for (int i = 0; i < m0; i++) zz += i64(rs.z[a * m0 + i]) * rs.z[a * m0 + i];  // the Rice decoder keeps entries below 2^20
      for (int i = 0; i < n; i++) { i64 v = center(R[2] * (m[i] + (1 << (s.bits[2] - 1))) - p[i]); sq += i128(v) * v; }
      const Center c = center; i64 step = R[3], half = 1 << (s.bits[3] - 1); u64* __restrict wd = word[a >> 6].data(); m += n; p += n;
      for (int i = 0; i < H; i++) { i64 t = c(2 * (step * (m[i] + half) - p[i])); big = std::max(big, std::abs(t)); wd[i] |= u64(t & 1) << (a & 63); }
      ok &= (off & BETA0 || sq + u128(zz) * s.d * s.d <= s.b0) && (off & BETA1 || u64(big) <= s.b1);
    }
    par.resize(H); for (int i = 0; i < H; i++) par[i] = {{word[0][i], word[1][i], word[2][i]}};
    for (int h = 0; h < 2; h++) {
      const Ints& z = h ? rs.z2 : rs.z1; i128 sq = 0; i64 y[L];
      for (int p = 0; p < H2; p++) { for (int i = 0; i < L; i++) y[i] = z[p * L + i]; sq += ring_norm(y, L) * s.d2 * s.d2; }
      for (int row = 0; row < W2; row++) {
        for (int i = 0; i < e; i++) y[i] = center(get_ring(x1, kp + 1 + h, row, i) * R2[2 + (row >= n2)] - P2[(h * W2 + row) * e + i]);
        if (row < n2) sq += ring_norm(y, e); else ok &= off & RING1 || ring_norm(y, e) <= i128(e) * s.b21;
      }
      ok &= off & RING0 || sq <= i128(e) * s.b20;
    }
    return ok;
  }
  // (P)
  bool identities(const Statement& st, const Challenge& ch, const Response& rs, std::vector<F>& w) const {
    for (auto& v : w) v = v * ch.z;
    F pb[P_ALL], g[NG], in[NJ], out[NJ], lx[k];
    for (int j = 0; j < k; j++) { lx[j] = F::bit(0); for (int a = 0; a < e; a++) lx[j].set(a, ch.C[a][j] & 1); lx[j] = lx[j] * ch.z; }
    for (int i = 0; i < P_ALL; i++) { pb[i] = F::bit(0); for (int j = 0; j < k; j++) if (public_bit(st, j, i)) pb[i] = pb[i] + lx[j]; }
    Constraints<F>(w.data(), pb, e, g, in, out);
    auto read = [&](const Ints& z, int pos, int pieces, F x) {
      F step = F::bit(1), r = F::bit(0); for (int i = 0; i < kp; i++) step = step * x;
      for (int v = pieces - 1; v >= 0; v--) { F c = F::bit(0); for (int i = 0; i < L; i++) c.set(i, z[(pos + v) * L + i] & 1); r = r * step + c; }
      return r * ch.z;
    };
    bool ok = true;
    for (int t = 0; t < NG; t++) ok &= off & GATES || (g[t] + ch.z * read(rs.z1, posQ(t), VQ, ch.x)).zero();
    for (int t = 0; t < NJ; t++) {
      ok &= off & READ_J || (in[t] + read(rs.z1, posJ(t), VJ, ch.x)).zero();
      ok &= off & GLUE || (pb[P_SEL + t / PER] * (read(rs.z2, posJ(t), VJ, omega * ch.x) + out[t]) + ch.z * read(rs.z1, posQ(NG + t), VQ, ch.x)).zero();
    }
    return ok;
  }

  // ---- the wallet
  struct Proof { Bytes digest, body; int attempts = 0, grinds = 0; u64 tries = 0; size_t part[5]; Ints x1; };
  struct First { Ints r, U, x1; u8 salt[32]; };
  void commit(const Statement& st, const std::vector<Lane>& table, Stream& g, First& f) const {
    f.r.resize(size_t(k + e) * m0); f.x1.assign(fmt->l1.len, 0); f.U.resize(size_t(kp + 3) * H2 * L);
    for (int i = 0; i < 32; i++) f.salt[i] = g.take(8);
    for (int v = 0; v < k + e; v++) for (int i = 0; i < m0; i++) f.r[size_t(v) * m0 + i] = (v < k ? gr0 : gr1)(g);
    if (fault == LONG_Z) f.r[size_t(k) * m0] += 12000;
    std::vector<F> Y(H, F::bit(0));
    wire_key(f.r.data(), k + e, [&](int v, const u64* y) {
      for (int i = 0; i < W; i++) {
        i64 t;
        if (i < n) t = (v < k ? ge0 : ge1)(g);
        else { int p = i - n; i64 lam = v < k ? gl0(g, table[v][p / 32] >> p % 32 & 1) : gl1(g);
          if (v >= k) Y[p].set(v - k, lam & 1);
          t = (lam + (lam & 1 ? i64(s.Q) : 0)) / 2; }
        t += y[i]; t += t < 0 ? s.Q : t >= i64(s.Q) ? -s.Q : 0; int kind = wire_kind(v, i);
        f.x1[size_t(v) * W + i] = round_to(t, R[kind], s.bits[kind]) - (1 << (s.bits[kind] - 1));
      }
    });
    if (fault == LONG_NU) f.x1[size_t(k) * W] = wrap(f.x1[size_t(k) * W] + 64, s.bits[2]);
    if (fault == LONG_T) f.x1[size_t(k) * W + n] = wrap(f.x1[size_t(k) * W + n] + 4, s.bits[3]);
    // the constraints at the points beyond the lanes
    constexpr int GR = (k + 7) / 8; std::vector<u8> idx(GR * H, 0);
    for (int j = 0; j < k; j++) for (int p = 0; p < H; p++) idx[p * GR + j / 8] |= (table[j][p / 32] >> p % 32 & 1) << j % 8;
    std::vector<Row> val(NG + 2 * NJ), sel(2); Buf<F8> w(H), tab(GR * 256), pb(P_ALL), o(NG + 2 * NJ);
    for (int b = 0; b < NP / 8; b++) {
      for (int j = 0; j < k; j++) { F8 lj = lag[j].get8(b), *t = &tab[j / 8 * 256]; int h = 1 << j % 8; for (int i = 0; i < h; i++) t[h + i] = t[i] + lj; }
      F8 z = zrow.get8(b);
      for (int p = 0; p < H; p++) {
        F8 x = z * F8{{U8x{} + Y[p].w[0], U8x{} + Y[p].w[1], U8x{} + Y[p].w[2]}};
        for (int t = 0; t < GR; t++) x = x + tab[t * 256 + idx[p * GR + t]];
        w[p] = x;
      }
      for (int i = 0; i < P_ALL; i++) { pb[i] = F8::bit(0); for (int j = 0; j < k; j++) if (public_bit(st, j, i)) pb[i] = pb[i] + lag[j].get8(b); }
      Constraints<F8>(w.p, pb.p, e, o.p, o.p + NG, o.p + NG + NJ);
      for (int t = 0; t < NG; t++) o[t] = o[t] * zinv.get8(b);
      for (int t = 0; t < NG + 2 * NJ; t++) val[t].put8(b, o[t]);
      for (int t = 0; t < 2; t++) sel[t].put8(b, pb[P_SEL + t]);
    }
    if (fault == FALSE_J) {  // J_0 hides that bit 0 of the value arriving at lane 35 is changed
      F top = F::bit(0); top.set(e - 1, 1);
      for (int i = 0; i < NP; i++) val[NG].put(i, val[NG].get(i) + top * lag[SPEND - 1].get(i));
    }
    std::vector<F> u(size_t(kp + 3) * H2, F::bit(0)); F* y2 = &u[size_t(kp + 2) * H2];
    for (int p = 0; p < H2; p++) y2[p] = F::random(g);
    auto cut = [&](const Row& values, int pos, int pieces) {  // interpolate, and cut into masked pieces
      std::vector<F> c(VQ * kp + 1, F::bit(0));
      for (int t = 0; t <= 2 * k; t++) {
        F8 a = F8::bit(0); for (int b = 0; b < NP / 8; b++) a = a + interp[t].get8(b) * values.get8(b);
        for (int l = 0; l < 8; l++) c[t] = c[t] + F{{a.w[0][l], a.w[1][l], a.w[2][l]}};
      }
      F mu = F::bit(0);
      for (int v = 0; v < pieces; v++) {
        for (int i = 0; i < kp; i++) u[size_t(i) * H2 + pos + v] = c[v * kp + i] + (i ? F::bit(0) : mu);
        u[size_t(kp) * H2 + pos + v] = mu = v + 1 < pieces ? F::random(g) : c[pieces * kp];
      }
    };
    for (int t = 0; t < NG; t++) cut(val[t], posQ(t), VQ);
    for (int t = 0; t < NJ; t++) {
      Row q{}; cut(val[NG + t], posJ(t), VJ);
      for (int i = 0; i <= 2 * k; i++) {
        F step = F::bit(1), m = F::bit(0); for (int c = 0; c < kp; c++) step = step * pts[i + 1];
        for (int v = VJ - 1; v >= 0; v--) m = m * step + y2[posJ(t) + v];
        q.put(i, sel[t / PER].get(i) * (val[NG + t].get(i + 1) + zrow.get(i) * m + val[NG + NJ + t].get(i)) * zinv.get(i));
      }
      cut(q, posQ(NG + t), VQ);
    }
    for (int v = 0; v < kp + 3; v++) for (int p = 0; p < H2; p++) {
      F c = u[size_t(v) * H2 + p].even(); const Gauss& d = v <= kp ? gu0 : v == kp + 1 ? gu1 : gu2;
      for (int i = 0; i < L; i++) f.U[(size_t(v) * H2 + p) * L + i] = d(g, c.coef(i));
    }
    if (fault == LONG_Z1 || fault == LONG_Z2) f.U[size_t(kp + 1 + (fault == LONG_Z2)) * H2 * L] += 4000000;
    Buf<V> x(size_t(H2) * e), y(size_t(W2) * e); V in[L];
    for (int v0 = 0; v0 < kp + 3; v0 += 8) {
      for (int p = 0; p < H2; p++) {
        for (int i = 0; i < L; i++) { for (int l = 0; l < 8; l++) ((i64*)&in[i])[l] = v0 + l < kp + 3 ? f.U[(size_t(v0 + l) * H2 + p) * L + i] : 0; in[i] = mod.lift(in[i]); }
        to_slots(in, &x[size_t(p) * e]);
      }
      key2->apply(x.p, y.p);
      for (int row = 0; row < W2; row++) {
        from_slots(&y[row * e], in);
        for (int l = 0, v = v0; l < 8 && v < kp + 3; l++, v++) {
          const Gauss& d = v <= kp ? gn0 : v == kp + 1 ? gn1 : gn2; i64 last = d(g); int kind = ring_kind(v, row);
          for (int i = 0; i < e; i++) put_ring(f.x1, v, row, i, round_to(mod.of(i128(((u64*)&in[i])[l]) + d(g) - last), R2[kind], s.bits2[kind]));
        }
      }
    }
    auto shift = [&](int v, int row, int by) { put_ring(f.x1, v, row, 0, (get_ring(f.x1, v, row, 0) + by) & ((1ULL << s.bits2[ring_kind(v, row)]) - 1)); };
    if (fault == LONG_NU1A || fault == LONG_NU2A) shift(kp + 1 + (fault == LONG_NU2A), 0, 80);
    if (fault == LONG_NU1B || fault == LONG_NU2B) shift(kp + 1 + (fault == LONG_NU2B), n2, 12);
  }
  void respond(const First& f, const Challenge& ch, Response& rs) const {
    rs.z.assign(f.r.begin() + size_t(k) * m0, f.r.end());
    for (int a = 0; a < e; a++) for (int j = 0; j < k; j++) { int c = ch.C[a][j]; if (c) for (int i = 0; i < m0; i++) rs.z[a * m0 + i] += c * f.r[size_t(j) * m0 + i]; }
    size_t len = size_t(H2) * L;
    rs.z1.assign(f.U.begin() + (kp + 1) * len, f.U.begin() + (kp + 2) * len); rs.z2.assign(f.U.begin() + (kp + 2) * len, f.U.end());
    for (int p = 0; p < H2; p++) for (int v = 0; v <= kp; v++) {  // cyclic products; small enough for 16-bit inputs
      alignas(64) int16_t rev[L + LP] = {0}; const int32_t* U = &f.U[v * len + p * L];
      for (int i = 0; i < L + LP; i++) rev[i] = U[(3 * L - 1 - i) % L];
      for (int t = 0; t < L; t++) {
        int32_t a = 0, b = 0; const int16_t* q = rev + (L - 1 - t);
        for (int i = 0; i < LP; i++) a += ch.c1[v][i] * q[i], b += ch.c2[v][i] * q[i];
        rs.z1[p * L + t] += a; rs.z2[p * L + t] += b;
      }
    }
  }
  i64 wrap(i64 h, int bits) const { h &= (1LL << bits) - 1; return h >> (bits - 1) ? h - (1LL << bits) : h; }
  struct Base {  // the rounded value from which a hint counts
    i64 q, half, mask; double inv;
    i64 operator()(i64 p, i64 odd) const { p += odd ? (q + 1) / 2 : 0; p -= p >= q ? q : 0; return i64((p + half) * inv) & mask; }
  };
  Base base_for(int kind) const { return {i64(s.Q), i64(R[kind] / 2), (1LL << s.bits[kind]) - 1, 1.0 / R[kind]}; }

  Proof prove(const Statement& st, const Witness& wit, const std::vector<Lane>& table, const u8* seed, const u8* fresh) const {
    Proof pf; Sponge pre = fmt->oracle_prefix(st);
    for (;;) {
      u8 kk[32]; attempt_key(kk, seed, fresh, fmt->ctx, st, wit, "lanes-1", pf.attempts++); Stream g(kk, 0);
      First f; commit(st, table, g, f);
      Sponge h(12); if (!fmt->absorb(f.x1, f.salt, h)) continue;
      Challenge ch; Format::Digest d; u64 nonce = 0;
      for (;; nonce++) {
        nonce = fmt->grind(h, pre, nonce); pf.grinds++; d = fmt->digest(h, nonce);
        if (expand(fmt->answer(pre, d), ch) && answerable(ch)) break;
      }
      pf.tries += nonce + 1;
      Response rs; respond(f, ch, rs); std::vector<i64> P, P2; std::vector<F> par;
      predict(f.x1, ch, rs, P, P2);
      if (!norms(f.x1, rs, P, P2, par) && !fault) continue;
      Writer o; for (int i = 0; i < 32; i++) o.put(f.salt[i], 8);
      o.put(nonce & 0xffffffff, 32); o.put(nonce >> 32, 32);
      for (int j = 0; j < k; j++) for (int i = 0; i < W; i++) { int b = s.bits[i >= n]; o.put(f.x1[size_t(j) * W + i] + (1 << (b - 1)), b); }
      pf.part[0] = o.bytes();
      for (int v = 0; v <= kp; v++) for (int row = 0; row < W2; row++) for (int i = 0; i < e; i++) o.put(get_ring(f.x1, v, row, i), s.bits2[row >= n2]);
      pf.part[1] = o.bytes();
      for (auto x : rs.z) o.rice(x, s.rice[0]);
      for (auto x : rs.z1) o.rice(x, s.rice[3]);
      for (auto x : rs.z2) o.rice(x, s.rice[4]);
      pf.part[2] = o.bytes();
      for (int a = 0; a < e; a++) for (int i = 0; i < W; i++) {
        int kind = 2 + (i >= n), b = s.bits[kind], p = i >= n && par[i - n].coef(a);
        if (i >= n) o.put(p, 1);
        o.rice(wrap(f.x1[size_t(k + a) * W + i] + (1 << (b - 1)) - base_for(kind)(P[size_t(a) * W + i], p), b), s.rice[kind - 1]);
      }
      pf.part[3] = o.bytes();
      for (int t = 0; t < 2 * W2; t++) for (int i = 0; i < e; i++) { int kind = 2 + (t % W2 >= n2), b = s.bits2[kind];
        o.rice(wrap(get_ring(f.x1, kp + 1 + t / W2, t % W2, i) - round_to(P2[t * e + i], R2[kind], b), b), s.rice[5 + 2 * (t / W2) + kind - 2]); }
      pf.body = o.done(); pf.part[4] = pf.body.size(); pf.digest = fmt->publish(d); pf.x1 = std::move(f.x1);
      return pf;
    }
  }

  // ---- the verifier. A validator runs derive; check is what the block proof has to prove.
  bool derive(const Statement& st, const Bytes& digest, Format::Digest& d, Challenge& ch) const {
    Sponge pre = fmt->oracle_prefix(st);
    return fmt->complete(pre, digest, d) && expand(fmt->answer(pre, d), ch);
  }
  int check(const Statement& st, const Format::Digest& d, const Challenge& ch, const Bytes& body) const {  // 0 accepts
    Reader in(body); u8 salt[32]; Ints x1(fmt->l1.len); Response rs;
    for (int i = 0; i < 32; i++) salt[i] = in.get(8);
    u64 nonce = in.get(32); nonce |= in.get(32) << 32;
    for (int j = 0; j < k; j++) for (int i = 0; i < W; i++) { int b = s.bits[i >= n]; x1[size_t(j) * W + i] = in.get(b) - (1 << (b - 1)); }
    for (int v = 0; v <= kp; v++) for (int row = 0; row < W2; row++) for (int i = 0; i < e; i++) put_ring(x1, v, row, i, in.get(s.bits2[row >= n2]));
    rs.z.resize(e * m0); rs.z1.resize(H2 * L); rs.z2.resize(H2 * L);
    for (auto& x : rs.z) x = in.rice(s.rice[0]);
    for (auto& x : rs.z1) x = in.rice(s.rice[3]);
    for (auto& x : rs.z2) x = in.rice(s.rice[4]);
    if (in.bad) return 1;
    std::vector<i64> P, P2; std::vector<F> par; predict(x1, ch, rs, P, P2);
    Ints hint(W), odd(W, 0);
    for (int a = 0; a < e; a++) {
      for (int i = 0; i < n; i++) hint[i] = in.rice(s.rice[1]);
      for (int i = n; i < W; i++) odd[i] = in.get(1), hint[i] = in.rice(s.rice[2]);
      for (int kind = 2; kind < 4; kind++) {
        const Base base = base_for(kind); int32_t* __restrict o = &x1[size_t(k + a) * W]; const i64* p = &P[size_t(a) * W];
        for (int i = kind == 2 ? 0 : n, end = kind == 2 ? n : W; i < end; i++) o[i] = ((hint[i] + base(p[i], odd[i])) & base.mask) - (base.mask + 1) / 2;
      }
    }
    for (int t = 0; t < 2 * W2; t++) for (int i = 0; i < e; i++) { int kind = 2 + (t % W2 >= n2), b = s.bits2[kind];
      put_ring(x1, kp + 1 + t / W2, t % W2, i, (in.rice(s.rice[5 + 2 * (t / W2) + kind - 2]) + round_to(P2[t * e + i], R2[kind], b)) & ((1ULL << b) - 1)); }
    if (!in.exact()) return 1;
    Sponge h(12); if (!fmt->absorb(x1, salt, h)) return 2;
    Format::Digest own = fmt->digest(h, nonce); if (memcmp(own.w, d.w, 48)) return 3;
    if (!norms(x1, rs, P, P2, par)) return 4;
    return identities(st, ch, rs, par) ? 0 : 5;
  }
  int verify(const Statement& st, const Bytes& digest, const Bytes& body) const {
    Format::Digest d; Challenge ch; return derive(st, digest, d, ch) ? check(st, d, ch, body) : 6;
  }

  // ---- mode 1 of the security proof: plant B = SA + E, and read the table from a first message
  std::unique_ptr<Key> plant(Stream& g) {
    int rows = H / D, a = n / D; std::unique_ptr<Key> S(new Key(mod, rows, a, D, g)); Gauss ge((s.d * s.d + 1) / 2); Buf<V> t(D);
    for (int r0 = 0; r0 < rows; r0 += 8) {
      for (int c = 0; c < a + m0 / D; c++) {
        for (int i = 0; i < D; i++) for (int l = 0; l < 8; l++) ((u64*)&t[i])[l] = mod.of(c < a ? i64(g.take(1)) - i64(g.take(1)) : ge(g));
        ntt.fwd(t.p);
        for (int i = 0; i < D; i++) for (int l = 0; l < 8; l++) (c < a ? S->at(r0 + l, c, i) : key->at(a + r0 + l, c - a, i)) = ((u64*)&t[i])[l];
      }
    }
    for (int r = 0; r < rows; r++) for (int c = 0; c < m0 / D; c++) for (int i = 0; i < D; i++)
      for (int x = 0; x < a; x++) key->at(a + r, c, i) = mod.add(key->at(a + r, c, i), mod.mul(S->at(r, x, i), key->at(x, c, i)));
    return S;
  }
  std::vector<Lane> extract(const Key& S, const Ints& x1) const {
    std::vector<Lane> t(k); Buf<V> x(n), y(H);
    for (int j = 0; j < k; j++) {
      for (int i = 0; i < n; i++) x[i] = splat(R[0] * (x1[size_t(j) * W + i] + (1 << (s.bits[0] - 1))) % s.Q);
      for (int c = 0; c < n; c += D) ntt.fwd(&x[c]);
      S.apply(x.p, y.p); for (int c = 0; c < H; c += D) ntt.inv(&y[c]);
      t[j].fill(0);
      for (int p = 0; p < H; p++) t[j][p / 32] |= u32(center(2 * (R[1] * (x1[size_t(j) * W + n + p] + (1 << (s.bits[1] - 1))) - ((u64*)&y[p])[0])) & 1) << p % 32;
    }
    return t;
  }
};
