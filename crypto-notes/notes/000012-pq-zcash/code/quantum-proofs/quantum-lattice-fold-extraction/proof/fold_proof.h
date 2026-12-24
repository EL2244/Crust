// The four-round proof of Section B.1: commit, batch, two sumcheck rounds, fold.
#pragma once
#include <chrono>
#include <utility>
#include "sumcheck.h"
#include "transcript.h"

extern "C" __m512d _ZGVeN8v_log(__m512d), _ZGVeN8v_sin(__m512d), _ZGVeN8v_cos(__m512d);  // glibc's libmvec

namespace fold {

struct Params {
  std::string name;
  int k, h2;            // columns; nodes of the second variable
  int rows, blinding;   // rows of the commitment matrix; blinding columns
  int drop, drop0;      // low bits dropped from U_1, ..., U_k and from U_0
  double log_beta;      // the bound on the response
  double sigma_w;       // width of the mask on the witness
  double sigma_r = 512, sigma_b = 5000;  // widths of the blinding entries and of the mask on them
  DigestShape digest = {8, 3, 136, 40};
  int work = 12;
  ChallengeShape challenge = {};
  bool any_witness = false;  // size the rejection step for every witness, and not only for entries that look uniform
};

// The ideal in which the sumcheck's mask is opened: R_p modulo X^32 - r, a vector space of dimension 8 over K.
struct Slot {
  static constexpr u64 r = 62531291871ULL;  // a square root of -1 for which 2 / r is a fourth power
  u64 scale[4], unscale[4];                 // t = c X^8, with c^4 r = 2
  Slot() {
    u64 odd = (P - 1) / 4, e = ((4 - odd % 4) % 4 == 1 ? odd + 1 : 3 * odd + 1) / 4;  // 4e = 1 modulo odd
    u64 c = power(mul(2, inverse(r)), e);
    for (int t = 0; t < 4; t++) scale[t] = power(c, t), unscale[t] = inverse(scale[t]);
  }
  K coordinate(const Poly &a, int u) const {
    K x;
    for (int t = 0; t < 4; t++) x.c[t] = mul(add(a[u + 8 * t], mul(a[32 + u + 8 * t], r)), unscale[t]);
    return x;
  }
  void set(Poly &a, int u, const K &x) const {
    for (int t = 0; t < 4; t++) a[u + 8 * t] = mul(x.c[t], scale[t]), a[32 + u + 8 * t] = 0;
  }
};
inline const Slot slot;

struct Sizes {
  size_t commitments, sumcheck, claims, response, blinding, hint, other;
};
struct Report {
  int tries = 0, long_responses = 0;  // the second counts tries that were kept and then exceeded the norm bound
  u64 queries = 0;
  double shift = 0, norm = 0;  // |v| / T, and |z - mu(c)| / beta of the try that is sent
  double lean = 0;             // the component of z along v, in deviations
  Sizes bytes = {};
  double ms[6] = {0};  // commit, weights, first round, second round, tries, encoding
};
// Faults that a test plants in the prover.
enum Fault {
  NONE,
  UNCHECKED,         // goes on with a false witness
  PATCHED,           // and alters a claim to pass the sumcheck
  LATE_SUM,          // or chooses the sum of the mask after the first challenge
  LATE_FIRST,        // or chooses s_1 after the second
  LATE_SECOND,       // or chooses s_2 after the third
  LATE_CLAIMS,       // or alters two claims after the last challenge, so that their fold does not change
  LATE_COMMITMENTS,  // alters U_1 and U_2 after the last challenge, so that their fold does not change
  WIDE_COMMITMENT,   // rounds a + p in place of a, where that fits
  WIDE_RESIDUE,      // writes a + p in s_1, where that fits
  WIDE_MASK,         // a long response on the entries
  FAR_HINT,          // a long identity part
  OTHER_COMMITMENT,  // U_1 commits to another column than the one in the claims and the response
  OTHER_RESPONSE,    // U_1 and the response have another column than the one in the claims
  NO_CHALLENGE,      // answers a last challenge for which some column has no candidate that passes
  WRONG_CLAIM,
  WRONG_MASK_SUM,
  NO_WORK,           // NO_WORK + r - 1 skips the work of round r
  OTHER_FORM = NO_WORK + 4  // OTHER_FORM + f codes the hint in the form f of GaussianCode
};

class System {
 public:
  Params par;
  Relation &rel;
  Bytes id;
  int h1, h2, k, width, d2, d3, half;
  double bound, log_tries;                   // T, and ln M
  std::vector<std::array<int, 2>> monomial;  // of each mask row

  System(const Params &p, Relation &r) : par(p), rel(r), h1(r.h1), h2(p.h2), k(p.k), width(h1 * h2) {
    if (rel.strips > k * h2) abort();
    if (17 + std::log2(std::max(width, p.blinding) * D) / 2 + p.log_beta > 48.5) abort();  // see Matrix
    d2 = (DEGREE + 1) * (h1 - 1) + 1, d3 = (DEGREE + 1) * h2, half = 4 * k;
    for (int e = 0; e < d2; e += half) monomial.push_back({std::min(e, d2 - half), 0});
    for (int e = half; e < d3; e += half) monomial.push_back({0, std::min(e, d3 - half)});
    monomial.push_back({1, 1});
    char text[300];
    const char *format = "fold proof/%s/%s/%d %d %d %d %d %d %d %.2f %.0f %.0f %.0f/%d %d %d %d/%d %d %d %d %d";
    int n = snprintf(text, sizeof text, format, rel.name.c_str(), p.name.c_str(), k, h1, h2, p.rows, p.blinding,
                     p.drop, p.drop0, p.log_beta, p.sigma_w, p.sigma_r, p.sigma_b, p.digest.rank1, p.digest.rank2, p.digest.rate, p.digest.bytes, p.work,
                     p.challenge.ones, p.challenge.twos, p.challenge.norm, p.challenge.tries);
    if (n > 255) abort();
    id.assign(1, n), append(id, text, n);
    witness_key = Matrix(p.rows, width, key_stream(id, "commitment, witness"));
    blinding_key = Matrix(p.rows + 4 + monomial.size(), p.blinding, key_stream(id, "commitment, blinding"));
    size_t claim = (4 * D + D / 2) * 36 / 8;
    message_bytes[0] = k * p.rows * D * (36 - p.drop) / 8 + 18;
    message_bytes[1] = (d2 - 1) * 18, message_bytes[2] = (d3 - 1) * 18;
    message_bytes[3] = p.rows * D * (36 - p.drop0) / 8 + (k + 1) * claim;
    shorten = Shortener(id, p.digest, message_bytes);
    Stream f = key_stream(id, "complements");
    for (int i = 0; i < k; i++) flips.push_back(f.word());
    basis1 = basis_table(h1, d2), basis2 = basis_table(h2, d3);
    den1 = lagrange_denominators(h1), den2 = lagrange_denominators(h2);
    den_s1 = lagrange_denominators(d2), den_s2 = lagrange_denominators(d3);
    // A uniform entry has variance 21/4, and T is the root mean square of |v| for such entries.
    bound = std::sqrt(p.challenge.weight() * 5.25 * rel.strips * h1 * D);
    if (p.any_witness) bound = p.challenge.norm * k * 3.5 * std::sqrt(width * D);
    double alpha = p.sigma_w / bound;
    log_tries = 13.06 / alpha + 1 / (2 * alpha * alpha);  // a normal variable exceeds 13.06 with probability 2^-128
    double spread = p.challenge.weight() * k;
    sigma_zb = std::sqrt(p.sigma_b * p.sigma_b + spread * p.sigma_r * p.sigma_r);
    double e2 = (spread * std::ldexp(1, 2 * p.drop) + 2 * std::ldexp(1, 2 * p.drop0)) / 12;
    code_w = GaussianCode(p.sigma_w), code_b = GaussianCode(sigma_zb);
    code_hint = GaussianCode(std::sqrt(e2) / std::ldexp(1, p.drop0));
  }

  // Returns an empty proof if the witness fails. The prover's randomness depends on its tape and its whole input.
  Bytes prove(const Bytes &x, const Witness &given, const uint8_t tape[32], Report *report = nullptr, Fault fault = NONE);
  bool verify(const Bytes &x, const Bytes &proof);

  // The exponents of (X1, X2) that multiply coordinate u of mask row j in column i.
  std::array<int, 2> exponents(int j, int i, int u) const {
    int e = 8 * i + u;
    return {monomial[j][0] + (e < half ? e : 0), monomial[j][1] + (e < half ? 0 : e - half)};
  }

  // The rank over K of the map from the mask's coefficients to what the proof shows of them: its parts of
  // s_1 and s_2 and the claims in the slot. Two relations tie these, and a full rank leaves no other.
  int mask_rank(Stream &s) const;
  size_t key_bytes() const { return witness_key.bytes() + blinding_key.bytes() + shorten.bytes(); }
  const char *failed = "";  // the check that the last rejected proof failed
  double weights_ms = 0;  // the last verification's time on the public coefficients

 private:
  Matrix witness_key, blinding_key;
  Shortener shorten;
  size_t message_bytes[4];
  std::vector<u64> flips, den1, den2, den_s1, den_s2;
  Lanes<V> basis1, basis2;
  GaussianCode code_w, code_b, code_hint;
  double sigma_zb;

  bool fail(const char *check) { return failed = check, false; }
  u64 round_off(u64 a, int drop) const { return (a + (1ULL << (drop - 1))) >> drop; }
  Transcript transcript(const Bytes &x) const {
    Transcript t{par.digest, par.work, id};
    append(t.statement, x);
    return t;
  }

  // What the first challenge gives: the terms of the relation and of the range check, and the target.
  struct Batched {
    std::vector<K> lane, slot_weight;
    std::vector<Strip> strips;
    K target;
  };
  bool batch(const Bytes &x, const OracleValue &rho, Batched &out) {
    auto e = rho.elements(k * D + h1 + h2 + rel.groups + rel.rows);
    auto at = e.begin() + k * D + h1 + h2;
    Batch b{{at, at + rel.groups}, {at + rel.groups, e.end()}};
    out.strips.assign(k * h2, {});
    if (!rel.weigh(x, b, out.strips, out.target)) return false;
    out.lane.assign(e.begin(), e.begin() + k * D);
    for (int j = 0; j < h2; j++)
      for (int a = 0; a < h1; a++) out.slot_weight.push_back(e[k * D + a] * e[k * D + h1 + j]);
    for (int s = 0; s < k * h2; s++)
      out.strips[s].push_back({RANGE, 0, D, nullptr, &out.lane[s % k * D], -1, &out.slot_weight[s / k * h1]});
    return true;
  }

  // The map Ev, from the witness part of a vector and the blinding key's product with the rest.
  struct Evaluation {
    std::vector<K> node, row;  // weights of the ring elements, and of the mask rows
    K zero;
  };
  Evaluation evaluation(const K &r1, const K &r2) const {
    Evaluation e;
    auto l1 = lagrange(den1, r1), l2 = lagrange(den2, r2);
    for (int b = 0; b < h2; b++)
      for (int a = 0; a < h1; a++) e.node.push_back(montgomery(l1[a] * l2[b]));
    for (auto m : monomial) e.row.push_back(power(r1, m[0]) * power(r2, m[1]));
    e.zero = vanishing(h2, r2);
    return e;
  }
  Polys evaluate(const Evaluation &e, const Polys &w, const Polys &blinded) const {
    Polys y(5);
    for (int v = 0; v < D; v += 8) {
      KVSum s;
      for (int j = 0; j < width; j++) s.add(e.node[j], vadd(_mm512_loadu_si512(&w[j][v]), splat(P)));
      KV sum = s.get();
      for (int l = 0; l < 8; l++) {
        K mu;
        for (int c = 0; c < 4; c++) mu.c[c] = blinded[par.rows + c][v + l];
        mu = mu * e.zero;
        for (int c = 0; c < 4; c++) y[c][v + l] = (lane(sum.c[c], l) + mu.c[c]) % P;
      }
    }
    for (int u = 0; u < 8; u++) {
      KSum s;
      for (size_t j = 0; j < monomial.size(); j++) s.add(e.row[j], slot.coordinate(blinded[par.rows + 4 + j], u));
      slot.set(y[4], u, s.get());
    }
    return y;
  }
  // The factor of the mask's monomials that belongs to column i and coordinate u.
  K column_factor(int i, int u, const K &r1, const K &r2) const {
    return 8 * i + u < half ? power(r1, 8 * i + u) : power(r2, 8 * i + u - half);
  }
  static void put_claim(BitWriter &w, const Polys &y) {
    for (int i = 0; i < 4 * D + D / 2; i++) w.put(y[i / D][i % D], 36);
  }
  // The centre mu(c) of one ring element of the witness part: (7/2)(1 + X + ... + X^63) times the sum of the c_i.
  static Poly centre(const Polys &c) {
    Poly sum{}, mu;
    i64 total = 0, run = 0;
    for (const Poly &a : c)
      for (int t = 0; t < D; t++) sum[t] += a[t], total += a[t];
    for (int t = 0; t < D; t++) run += sum[t], mu[t] = 7 * (2 * run - total) / 2;
    return mu;
  }
  // Normal variables by the Box-Muller method, with 128 bits for the radius.
  static void normal(Stream &s, double sigma, double *out, size_t n) {
    for (size_t i = 0; i < n; i += 16) {
      __m512d a = _mm512_cvtepu64_pd(s.vector()), b = _mm512_cvtepu64_pd(s.vector());
      __m512d u = (a + (b + 1.) * 0x1p-64) * 0x1p-64, angle = _mm512_cvtepu64_pd(s.vector()) * (2 * M_PI * 0x1p-64);
      __m512d radius = _mm512_sqrt_pd(_ZGVeN8v_log(u) * (-2 * sigma * sigma));
      _mm512_storeu_pd(out + i, radius * _ZGVeN8v_cos(angle));
      _mm512_storeu_pd(out + i + 8, radius * _ZGVeN8v_sin(angle));
    }
  }
  static Polys rounded(const std::vector<double> &y) {
    Polys out(y.size() / D);
    for (size_t i = 0; i < y.size(); i += 8)
      _mm512_storeu_si512(&out[i / D][i % D], _mm512_cvtpd_epi64(_mm512_loadu_pd(&y[i])));
    return out;
  }
  static u128 square(const Polys &x) {
    u128 s = 0;
    for (const Poly &a : x)
      for (i64 c : a) s += (u64)(c * c);
    return s;
  }
  u128 beta_squared() const { return (u128)std::exp2(2 * par.log_beta); }
};

inline Bytes System::prove(const Bytes &x, const Witness &given, const uint8_t tape[32], Report *report, Fault fault) {
  Report rep;
  auto clock = std::chrono::steady_clock::now();
  auto lap = [&](int i) {
    auto now = std::chrono::steady_clock::now();
    rep.ms[i] += std::chrono::duration<double, std::milli>(now - clock).count(), clock = now;
  };
  Witness w = given;
  w.w.resize((size_t)k * width * D, 3);
  Transcript tr = transcript(x);
  uint8_t seed[32], nonce[4][NONCE];
  Sponge hedge(136);
  hedge.absorb(tape, 32), hedge.absorb(tr.statement), hedge.absorb(Bytes(w.w.begin(), w.w.end()));
  hedge.pad(), hedge.squeeze(seed, 32);
  Stream random(seed);
  auto grind = [&](int round, const Bytes &pi) {
    tr.work = fault == NO_WORK + round - 1 ? 0 : par.work;
    return tr.grind(round, pi, random, nonce[round - 1]);
  };

  // Round 1: the columns, their commitments without the low bits, and the sum of the mask g.
  std::vector<Polys> column(k, Polys(width)), error(k, Polys(par.rows));
  std::vector<Hat> hat_w, hat_b, hat_e;
  std::vector<double> real(par.blinding * D);
  for (int i = 0; i < k; i++) {
    for (int j = 0; j < width; j++)
      for (int t = 0; t < D; t++) {
        int e = w.slot(j / h1 * k + i, j % h1)[t];
        column[i][j][t] = flips[i] >> t & 1 ? 7 - e : e;
      }
    normal(random, par.sigma_r, real.data(), real.size());
    hat_w.emplace_back(column[i]), hat_b.emplace_back(rounded(real));
  }
  auto pointers = [](const std::vector<Hat> &h) {
    std::vector<const Hat *> p;
    for (const Hat &x : h) p.push_back(&x);
    return p;
  };
  auto top = witness_key.apply(pointers(hat_w)), blinded = blinding_key.apply(pointers(hat_b));
  if (fault == OTHER_COMMITMENT || fault == OTHER_RESPONSE) {
    Polys other = column[0];
    other[0][0] ^= 1;
    top[0] = witness_key.apply(Hat(other));
    if (fault == OTHER_RESPONSE) hat_w[0] = Hat(other);
  }
  BitWriter m1;
  for (int i = 0; i < k; i++) {
    for (int r = 0; r < par.rows; r++)
      for (int t = 0; t < D; t++) {
        u64 full = add(top[i][r][t], blinded[i][r][t]);
        if (fault == WIDE_COMMITMENT && full >> 20 && !(full >> 29)) full += P;
        u64 high = round_off(full, par.drop);
        m1.put(high, 36 - par.drop);
        error[i][r][t] = (i64)(high << par.drop) - (i64)full;
      }
    hat_e.emplace_back(error[i]);
  }
  std::vector<u64> sum1(d2), sum2(d3);  // sums of powers over H1 and H2
  for (int e = 0; e < d2; e++)
    for (int a = 0; a < h1; a++) sum1[e] = add(sum1[e], power(a, e));
  for (int e = 0; e < d3; e++)
    for (int b = 0; b < h2; b++) sum2[e] = add(sum2[e], power(b, e));
  std::vector<K> g, g1(d2), g2(d3);
  K mask_sum;
  for (size_t j = 0; j < monomial.size(); j++)
    for (int e = 0; e < 8 * k; e++) {
      g.push_back(slot.coordinate(blinded[e / 8][par.rows + 4 + j], e % 8));
      auto m = exponents(j, e / 8, e % 8);
      g1[m[0]] += g.back() * sum2[m[1]];
    }
  for (int e = 0; e < d2; e++) mask_sum += g1[e] * sum1[e];
  if (fault == WRONG_MASK_SUM) mask_sum += K(1);
  m1.put(mask_sum);
  OracleValue rho = grind(1, shorten(1, m1.finish()));
  lap(0);

  // Round 2: the polynomial s_1, by its values at 1, ..., D_2 - 1. The sum over H1 fixes the value at 0.
  Batched bat;
  if (!batch(x, rho, bat)) return {};
  lap(1);
  auto add_mask = [](std::vector<K> &s, const std::vector<K> &coef) {
    for (size_t p = 0; p < s.size(); p++) {
      K y;
      for (size_t e = coef.size(); e--;) y = y * p + coef[e];
      s[p] += y;
    }
  };
  std::vector<K> s1 = first_round(bat.strips, w, basis1, d2);
  add_mask(s1, g1);
  K check = bat.target + mask_sum;
  for (int a = 0; a < h1; a++) check -= s1[a];
  if (!(check == K()) && fault == NONE) return {};
  if (fault == LATE_SUM) m1.out.resize(m1.out.size() - 18), m1.put(mask_sum - check);
  else if (fault != LATE_FIRST) s1[0] += check;
  BitWriter m2, m3;
  if (fault == WIDE_RESIDUE) {
    int fit = 0;
    for (int p = h1; p < d2; p++)
      for (u64 &a : s1[p].c)
        if (a >> 29 == 0) a += P, fit++;
    if (!fit) return prove(x, given, seed, report, fault);
  }
  for (int p = 1; p < d2; p++) m2.put(s1[p]);
  K r1 = grind(2, shorten(2, m2.finish())).elements(1)[0];
  // Adds the line that vanishes at r and has the sum gap over the first n nodes, and writes the message again.
  auto bend = [](std::vector<K> &s, int n, const K &r, const K &gap, BitWriter &m) {
    K slope = gap * inverse(K(n * (n - 1) / 2) - r * n);
    m.out.clear();
    for (size_t p = 0; p < s.size(); p++)
      if (s[p] += slope * (K(p) - r); p) m.put(s[p]);
  };
  if (fault == LATE_FIRST) bend(s1, h1, r1, check, m2);
  lap(2);

  // Round 3: the polynomial s_2, likewise.
  auto l1 = lagrange(den1, r1);
  std::vector<LanePowers> weight(k * h2);
  std::vector<K> u(k * h2 * D), mask(k * D);
  for (int i = 0; i < k; i++) {
    for (int b = 0; b < h2; b++) {
      LaneSums sums{};
      fix_first_variable(bat.strips[b * k + i], l1, sums);
      by_power(sums, flips[i], weight[i * h2 + b]);
      for (int t = 0; t < D; t++) {
        KSum s;
        for (int a = 0; a < h1; a++) s.add(l1[a], P + 2 * column[i][b * h1 + a][t]);
        u[(i * h2 + b) * D + t] = s.get() - K(7);
      }
    }
    for (int t = 0; t < D; t++)
      for (int c = 0; c < 4; c++) mask[i * D + t].c[c] = 2 * blinded[i][par.rows + c][t] % P;
  }
  lap(1);
  std::vector<K> s2 = second_round(k, h2, weight, u, mask, basis2, d3), power1(d2, K(1));
  for (int e = 1; e < d2; e++) power1[e] = power1[e - 1] * r1;
  for (size_t j = 0; j < g.size(); j++) {
    auto m = exponents(j / (8 * k), j % (8 * k) / 8, j % 8);
    g2[m[1]] += g[j] * power1[m[0]];
  }
  add_mask(s2, g2);
  for (int p = 1; p < d3; p++) m3.put(s2[p]);
  K r2 = grind(3, shorten(3, m3.finish())).elements(1)[0];
  Evaluation ev = evaluation(r1, r2);
  std::vector<Polys> y;
  for (int i = 0; i < k; i++) y.push_back(evaluate(ev, column[i], blinded[i]));
  K gap;  // by how much a false witness misses the last check of the sumcheck
  if (fault == PATCHED || fault == LATE_CLAIMS || fault == LATE_SECOND) {
    gap = interpolate(s1, den_s1, r1);
    for (int b = 0; b < h2; b++) gap -= s2[b];
    if (fault == LATE_SECOND) bend(s2, h2, r2, gap, m3);
    gap = gap * lagrange(den_s2, r2)[0];
  }
  if (fault == PATCHED) slot.set(y[0][4], 0, slot.coordinate(y[0][4], 0) + gap);
  if (fault == WRONG_CLAIM) y[0][0][0] = add(y[0][0][0], 1);
  BitWriter claims;
  for (const Polys &claim : y) put_claim(claims, claim);
  lap(3);

  // Round 4: masks are drawn four at a time, and tried in turn until the rejection step keeps one.
  constexpr int BATCH = 4;
  double sigma = par.sigma_w * (fault == WIDE_MASK ? 1.5 : 1);
  i64 steps = round_off(P - 1, par.drop0) + 1;  // values that a coefficient of U_0 can take
  std::vector<double> real_w[BATCH];
  for (;;) {
    Polys yw[BATCH], yb[BATCH];
    std::vector<Hat> hw, hb;
    for (int b = 0; b < BATCH; b++) {
      real_w[b].resize(width * D);
      normal(random, sigma, real_w[b].data(), width * D), normal(random, par.sigma_b, real.data(), real.size());
      hw.emplace_back(yw[b] = rounded(real_w[b])), hb.emplace_back(yb[b] = rounded(real));
    }
    auto top0 = witness_key.apply(pointers(hw)), blinded0 = blinding_key.apply(pointers(hb));
    for (int b = 0; b < BATCH; b++) {
      rep.tries++;
      BitWriter m4;
      Polys full(par.rows), high(par.rows), c;
      for (int r = 0; r < par.rows; r++)
        for (int t = 0; t < D; t++) {
          full[r][t] = add(top0[b][r][t], blinded0[b][r][t]);
          high[r][t] = (round_off(full[r][t], par.drop0) + (fault == FAR_HINT ? 4 : 0)) % steps;
          m4.put(high[r][t], 36 - par.drop0);
        }
      put_claim(m4, evaluate(ev, yw[b], blinded0[b]));
      append(m4.out, claims.out);
      Bytes pi = shorten(4, m4.out);
      while (challenges(grind(4, pi), k, par.challenge, c) == (fault == NO_CHALLENGE)) c.clear();

      // With v = sum c_i (w_i - mu), keep z = y + v with probability exp((|v|^2 - 2 <z, v>) / 2 sigma^2) / M.
      // The test reads y before rounding, so a kept z is a rounded normal vector whatever v is.
      Polys zw = combine(c, hat_w);
      Poly mu = centre(c);
      double vv = 0, yv = 0;
      bool fits = true;
      for (int j = 0; j < width; j++)
        for (int t = 0; t < D; t++) {
          double v = zw[j][t] -= mu[t];
          vv += v * v, yv += v * real_w[b][j * D + t];
          fits &= code_w.can_code(zw[j][t] += yw[b][j][t]);
        }
      double coin = std::log(((random.word() >> 11) + 1) * 0x1p-53);
      if (coin > -(vv + 2 * yv) / (2 * sigma * sigma) - log_tries) continue;

      Polys zb = combine(c, hat_b), ze = combine(c, hat_e), hint(par.rows);
      for (int j = 0; j < par.blinding; j++)
        for (int t = 0; t < D; t++) fits &= code_b.can_code(zb[j][t] += yb[b][j][t]);
      for (int r = 0; r < par.rows; r++)
        for (int t = 0; t < D; t++) {
          i64 seen = round_off(from_int(full[r][t] - ze[r][t]), par.drop0);
          hint[r][t] = (high[r][t] - seen + steps + steps / 2) % steps - steps / 2;
          ze[r][t] += centered(from_int((high[r][t] << par.drop0) - full[r][t]));
          fits &= code_hint.can_code(hint[r][t]);
        }
      u128 norm = square(zw) + square(zb) + square(ze);
      if (!fits || (norm > beta_squared()) != (fault == WIDE_MASK || fault == FAR_HINT)) {
        rep.long_responses++;
        continue;
      }
      if (fault == LATE_CLAIMS) {  // adds c_2 a to Y_1 and -c_1 a to Y_2, for the a in K that closes the gap
        K move[2][8], effect;
        for (int i = 0; i < 2; i++)
          for (int u = 0; u < 8; u++) {
            Poly other;
            for (int t = 0; t < D; t++) other[t] = from_int(i ? -c[0][t] : c[1][t]);
            move[i][u] = slot.coordinate(other, u), effect += move[i][u] * column_factor(i, u, r1, r2);
          }
        for (int i = 0; i < 2; i++)
          for (int u = 0; u < 8; u++)
            slot.set(y[i][4], u, slot.coordinate(y[i][4], u) + move[i][u] * gap * inverse(effect));
        claims.out.clear();
        for (const Polys &claim : y) put_claim(claims, claim);
      }
      if (fault == LATE_COMMITMENTS) {  // adds c_2 a to U_1 and -c_1 a to U_2 in the first row, for a = 2^(D + 14)
        BitReader in(m1.out.data(), m1.out.size());
        BitWriter other;
        for (int i = 0; i < k * par.rows * D; i++) {
          u64 a = in.get(36 - par.drop);
          if (i < D) a += c[1][i] * 16384;
          if (i / D == par.rows) a -= c[0][i % D] * 16384;
          fits &= a <= round_off(P - 1, par.drop), other.put(a, 36 - par.drop);
        }
        if (!fits) continue;
        other.put(mask_sum), m1 = other;
      }
      lap(4);

      BitWriter out;
      size_t mark = 0;
      auto since = [&] { return -std::exchange(mark, out.out.size()) + out.out.size(); };
      for (Bytes *m : {&m1.out, &m2.out, &m3.out, &claims.out}) append(out.out, *m);
      append(out.out, nonce, sizeof nonce);
      append(out.out, &tr.digests[3 * par.digest.bytes], par.digest.bytes);
      rep.bytes.commitments = m1.out.size() - 18, rep.bytes.sumcheck = 18 + m2.out.size() + m3.out.size();
      rep.bytes.claims = claims.out.size(), rep.bytes.other = sizeof nonce + par.digest.bytes, since();
      code_w.write(out, zw[0].data(), width * D), out.finish(), rep.bytes.response = since();
      code_b.write(out, zb[0].data(), par.blinding * D), out.finish(), rep.bytes.blinding = since();
      if (!code_hint.write(out, hint[0].data(), par.rows * D, GaussianCode::Form(std::max(0, fault - OTHER_FORM)))) continue;
      out.finish(), rep.bytes.hint = since();
      lap(5);
      rep.queries = tr.queries, rep.shift = std::sqrt(vv) / bound, rep.norm = std::sqrt((double)norm / beta_squared());
      rep.lean = (yv + vv) / (sigma * std::sqrt(vv));
      if (report) *report = rep;
      return out.out;
    }
  }
}

inline bool System::verify(const Bytes &x, const Bytes &proof) {
  size_t claim_bytes = message_bytes[3] - par.rows * D * (36 - par.drop0) / 8;
  claim_bytes -= claim_bytes / (k + 1);
  size_t head = message_bytes[0] + message_bytes[1] + message_bytes[2] + claim_bytes;
  if (proof.size() < head + 4 * NONCE + par.digest.bytes) return fail("format");
  const uint8_t *nonce = &proof[head], *last_digest = nonce + 4 * NONCE;
  BitReader in(proof.data(), head);
  std::vector<Polys> high(k, Polys(par.rows)), y(k, Polys(5, Poly{}));
  for (Polys &column : high)
    for (Poly &a : column)
      for (i64 &c : a) c = in.get(36 - par.drop), in.ok &= (u64)c <= round_off(P - 1, par.drop);
  K mask_sum = in.element();
  std::vector<K> s1(d2), s2(d3);
  for (int p = 1; p < d2; p++) s1[p] = in.element();
  for (int p = 1; p < d3; p++) s2[p] = in.element();
  for (Polys &c : y)
    for (int i = 0; i < 4 * D + D / 2; i++) c[i / D][i % D] = in.residue();
  size_t used = head + 4 * NONCE + par.digest.bytes;
  BitReader rest(proof.data() + used, proof.size() - used);
  Polys zw(width), zb(par.blinding), hint(par.rows);
  code_w.read(rest, zw[0].data(), width * D), rest.align();
  code_b.read(rest, zb[0].data(), par.blinding * D), rest.align();
  code_hint.read(rest, hint[0].data(), par.rows * D), rest.align();
  if (!in.ok || !rest.ok || rest.p != rest.end) return fail("format");

  // The digests and challenges of the first three rounds.
  Transcript tr = transcript(x);
  OracleValue rho[4];
  size_t at = 0;
  for (int r = 0; r < 3; at += message_bytes[r++]) {
    Bytes m(proof.begin() + at, proof.begin() + at + message_bytes[r]);
    rho[r] = tr.close(r + 1, shorten(r + 1, m), nonce + r * NONCE);
    if (!rho[r].worked(par.work)) return fail("work bits");
  }
  rho[3].point = tr.prefix(4), rho[3].point.update(last_digest, par.digest.bytes);
  Polys c;
  if (!rho[3].worked(par.work) || !challenges(rho[3], k, par.challenge, c)) return fail("work bits or challenge");

  // Vis: the omitted values make both sums right, and the last check ties s_2 to the claims.
  auto clock = std::chrono::steady_clock::now();
  Batched bat;
  if (!batch(x, rho[0], bat)) return fail("public input");
  K r1 = rho[1].elements(1)[0], r2 = rho[2].elements(1)[0];
  s1[0] = bat.target + mask_sum;
  for (int a = 1; a < h1; a++) s1[0] -= s1[a];
  s2[0] = interpolate(s1, den_s1, r1);
  for (int b = 1; b < h2; b++) s2[0] -= s2[b];
  auto l1 = lagrange(den1, r1), l2 = lagrange(den2, r2);
  KSum v;
  for (int i = 0; i < k; i++) {
    LaneSums sums{};
    LanePowers weight;
    for (int b = 0; b < h2; b++) {
      auto factor = l1;
      for (K &f : factor) f = f * l2[b];
      fix_first_variable(bat.strips[b * k + i], factor, sums);
    }
    by_power(sums, flips[i], weight);
    for (int t = 0; t < D; t++) {
      K u, horner;
      for (int j = 0; j < 4; j++) u.c[j] = 2 * y[i][j][t] % P;
      u -= K(7);
      for (int d = DEGREE; d >= 1; d--) horner = (horner + weight[t][d]) * u;
      v.add(horner + weight[t][0], 1);
    }
    for (int u = 0; u < 8; u++) v.add(slot.coordinate(y[i][4], u), column_factor(i, u, r1, r2));
  }
  weights_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - clock).count();
  if (!(v.get() == interpolate(s2, den_s2, r2))) return fail("sumcheck");

  // Val and the two linear equations: they determine U_0 and Y_0, which must have the digest d_4.
  u128 norm = square(zw) + square(zb);
  if (norm > beta_squared()) return fail("norm");  // this also keeps the products below exact
  Poly mu = centre(c);
  for (Poly &a : zw)
    for (int t = 0; t < D; t++) a[t] += mu[t];
  Polys top = witness_key.apply(Hat(zw)), blinded = blinding_key.apply(Hat(zb));
  std::vector<Hat> hat_u(high.begin(), high.end()), hat_y(y.begin(), y.end());
  Polys cu = combine(c, hat_u), cy = combine(c, hat_y);
  BitWriter m4;
  i64 steps = round_off(P - 1, par.drop0) + 1;
  for (int r = 0; r < par.rows; r++)
    for (int t = 0; t < D; t++) {
      u64 seen = sub(add(top[r][t], blinded[r][t]), from_int(cu[r][t] * (1 << par.drop)));
      i64 u0 = ((i64)round_off(seen, par.drop0) + hint[r][t] + steps) % steps;
      i64 e = centered(sub(((u64)u0 << par.drop0) % P, seen));
      norm += (u128)((__int128)e * e);
      m4.put(u0, 36 - par.drop0);
    }
  if (norm > beta_squared()) return fail("norm, with the identity part");
  Polys y0 = evaluate(evaluation(r1, r2), zw, blinded);
  for (int t = 0; t < D / 2; t++) cy[4][t] = add(from_int(cy[4][t]), mul(from_int(cy[4][D / 2 + t]), Slot::r));
  for (int i = 0; i < 4 * D + D / 2; i++) y0[i / D][i % D] = sub(y0[i / D][i % D], from_int(cy[i / D][i % D]));
  put_claim(m4, y0);
  append(m4.out, &proof[head - claim_bytes], claim_bytes);
  tr.close(4, shorten(4, m4.out), nonce + 3 * NONCE);
  return !memcmp(&tr.digests[3 * par.digest.bytes], last_digest, par.digest.bytes) || fail("last digest");
}

inline int System::mask_rank(Stream &s) const {
  K r1, r2;
  for (int c = 0; c < 4; c++) r1.c[c] = s.residue(), r2.c[c] = s.residue();
  int cols = d2 + d3 + 8 * k, rank = 0;
  std::vector<std::vector<K>> m;
  for (size_t j = 0; j < monomial.size(); j++)
    for (int e = 0; e < 8 * k; e++) {
      auto x = exponents(j, e / 8, e % 8);
      m.emplace_back(cols);
      for (int b = 0; b < h2; b++) m.back()[x[0]] += K(power(b, x[1]));
      m.back()[d2 + x[1]] = power(r1, x[0]);
      m.back()[d2 + d3 + e] = power(r1, monomial[j][0]) * power(r2, monomial[j][1]);
    }
  for (int c = 0; c < cols; c++) {
    size_t p = rank;
    while (p < m.size() && m[p][c] == K()) p++;
    if (p == m.size()) continue;
    std::swap(m[p], m[rank]);
    K inv = inverse(m[rank][c]);
    for (size_t r = rank + 1; r < m.size(); r++)
      if (K f = m[r][c] * inv; !(f == K()))
        for (int j = c; j < cols; j++) m[r][j] -= f * m[rank][j];
    rank++;
  }
  return rank;
}

}  // namespace fold
