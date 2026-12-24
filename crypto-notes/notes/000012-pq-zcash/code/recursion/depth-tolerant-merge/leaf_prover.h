// The honest prover of a leaf, and the candidate simulator of Section F.
#pragma once
#include "gauss.h"
#include "leaf_code.h"

const double VAR_DIGITS = 1 + 28 * 28 + 784. * 784;
const double HALF_NORM = 4 * 281 * LANES / 4.;  // squared norm of the centered data rows
// the largest squared length of the scaled shift that the two filters allow
const double SHIFT_CAP = CAP_C * HALF_NORM / (SG_DATA0 * SG_DATA0) +
                         CAP_X * HALF_NORM / (SG_MASK * SG_MASK * VAR_DIGITS) +
                         CAP_C * CAP_X * HALF_NORM / (SG_MASK0 * SG_MASK0 * VAR_DIGITS);

// max over the places of sum_j c_j^2
static double filter_c(const i16 (*c)[D]) {
  alignas(64) __m128i x[128];
  __m512d o[128];
  rows8(c[1], 0, 4, x);
  fft<0>(x, o, 2);
  double top = 0;
  for (int f = 0; f < 128; f += 2) top = std::max(top, _mm512_reduce_add_pd(o[f] * o[f]));
  return top;
}
// At every place, cap - Re(X X^*) is positive definite, for the 24 x 281 matrix X of the x_{e+4i}.
static bool filter_x(const i16 (*xs)[16], double cap) {
  alignas(64) static double v[128][4][344];
  alignas(64) static i16 rows[8 * D];
  alignas(64) __m128i x[128];
  __m512d o[128];
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < 43; b++) {
      memset(rows, 0, sizeof rows);
      for (int t = 0; t < 8 && 4 * (8 * b + t) + a < NXI; t++) {
        memcpy(rows + t * D, xs[4 * (8 * b + t) + a], 28);
        rows[t * D + 64] = xs[4 * (8 * b + t) + a][14];
      }
      rows8(rows, 0, 8, x);
      fft<0>(x, o, 2);
      for (int f = 0; f < 128; f++) _mm512_store_pd(&v[f][a][8 * b], o[f]);
    }
  for (int f = 0; f < 128; f += 2) {
    double g[24][24];
    for (int e = 0; e < 24; e++)
      for (int h = 0; h <= e; h++) {
        __m512d s = _mm512_setzero_pd();
        for (int t = 0; t < 36; t++) {
          __mmask8 m = t < 35 ? 0xff : 1;
          for (int c = 0; c < 2; c++)
            s = _mm512_fmadd_pd(_mm512_maskz_loadu_pd(m, &v[f + c][e % 4][9 * t + e / 4]),
                                _mm512_loadu_pd(&v[f + c][h % 4][9 * t + h / 4]), s);
        }
        g[e][h] = (e == h ? cap : 0) - _mm512_reduce_add_pd(s);
      }
    for (int e = 0; e < 24; e++)  // Cholesky
      for (int h = 0; h <= e; h++) {
        double s = g[e][h];
        for (int k = 0; k < h; k++) s -= g[e][k] * g[h][k];
        if (e == h && s <= 0) return false;
        g[e][h] = e == h ? sqrt(s) : s / g[h][h];
      }
  }
  return true;
}
static void ring_times_c(const i16* c, const int* w, int* out) {  // out += c w in R
  for (int e = 0; e < D; e++)
    if (int s = c[e]) {
      for (int k = 0; k + e < D; k++) out[k + e] += s * w[k];
      for (int k = D - e; k < D; k++) out[k + e - D] -= s * w[k];
    }
}
// coordinates of c y for y in R^+, both given by coordinates
static void plus_times_c(const i16* c, const double* y, double* out) {
  double t[2 * D] = {0};
  for (int e = 0; e < D; e++)
    for (int k = 0; k < 64 && c[e]; k++) t[e + k] += c[e] * y[k];
  out[0] += t[0] - t[D];
  for (int k = 1; k < 64; k++) out[k] += t[k] - t[k + D] - t[D - k] + t[2 * D - k];
}
static void centers(const LeafRecord& r, double (*center)[64]) {  // Tr sum_i x_{e+4i} J / 2
  for (int e = 0; e < 24; e++) {
    i64 sx[16] = {0}, y[256] = {0}, tr[64];
    for (int i = 0; i <= SIGN_ROW; i++)
      for (int l = 0; l < 15 && is_data(i); l++) sx[l] += r.xs[e + 4 * i][l];
    for (int l = 0; l < 15; l++)
      for (int n = 1; n <= LANES; n++) y[n + (l < 14 ? l : 64)] += sx[l];
    trace(y, tr);
    for (int n = 0; n < 64; n++) center[e][n] = tr[n] / 2.;
  }
}
static void mask_value(const int* w, int e, i64* out) {  // gamma_e
  i64 y[256] = {0};
  for (int d = 0, f = 1; d < 3; d++, f *= 28)
    for (int n = 0; n < D; n++)
      y[n + 64 * ((3 * e + d) % 2)] += (i64)f * w[(9 * ((3 * e + d) / 2) + 8) * D + n];
  trace(y, out);
}
struct LeafStats {
  int tries = 0, fail_digest = 0, fail_x = 0, fail_reject = 0, fail_public = 0, nonces = 0;
  double shift = 0;
};
// another value stands for another build of the prover
struct ProverOptions {
  u64 first_nonce = 0;
};

// Round 2 with the next nonce until the word test and the filter on c pass.
static void next_nonce(LeafRecord& r, LeafBody& b, i16* page, LeafDigests& g, LeafStats& st, u64 first) {
  static u64 base[3 * D];
  *b.at(PG_N2) = 0;
  digits16(b.page.data(), page);
  leaf_digest(page, 1, g);
  memcpy(base, g.p[1], sizeof base);
  for (u64 nonce = first;; nonce++) {
    i16 dg[8];
    put_digits(nonce, dg);
    for (int rho = 0; rho < 3; rho++)  // only one row of the page changes
      for (int l = 0; l < D; l++) {
        i64 s = base[rho * D + l];
        for (int k = 0; k < 3; k++) {
          i64 a = MX.A[((size_t)rho * M + PG_N2) * D + ((l - k) & 127)];
          s += (l >= k ? a : -a) * dg[k];
        }
        g.p[1][rho * D + l] = fq(s);
      }
    st.nonces++;
    if (!word_test_p(g.p[1])) continue;
    prehash_rows(g.p[1], g.pre[1].data());
    digest_round(g.pre[1].data(), 1, g.o[0].data(), g.o[1].data(), g.g[1]);
    if (!g.g[1].ok) continue;
    memcpy(r.d[1], g.g[1].d, DG);
    leaf_query2(r);
    if (filter_c(r.c) > CAP_C) continue;
    *b.at(PG_N2) = nonce;
    memcpy(page + PG_N2 * D, dg, 16);
    return;
  }
}
static void prove_leaf(const Witness& wit, const u8* x, const u8* seed, const u8* fresh, LeafRecord& r,
                       LeafBody& b, Bytes& enc, LeafStats& st, const ProverOptions& opt = ProverOptions()) {
  static const Gauss g_d0(SG_DATA0), g_m0(SG_MASK0), g_b0(SG_BLIND0), g_e0(SG_ERR0), g_m(SG_MASK),
      g_b(SG_BLIND), g_e(SG_ERR);
  static vector<int> W[5];
  static LeafColumn<Float> col[5];
  static LinearParts lin[5];
  static XSpectra<Float> xs;
  static Col page(N);
  static LeafDigests dg;
  u8 key[32];
  Oracle(D_PRF_KEY)
      .add(seed, 32)
      .add(ID_LEAF, 32)
      .add(x, XBYTES)
      .add(&wit, sizeof wit)
      .add(fresh, 32)
      .get(key, 32);
  memcpy(r.x, x, XBYTES);
  for (u32 t = 0;; t++) {
    st.tries++;
    Oracle g(D_PRF);
    g.add(key, 32).add(&t, 4);
    u64 coin[2];
    g.get(coin, 16);
    bool flip = coin[0] & 1;
    std::fill(b.page.begin(), b.page.end(), 0);
    for (int j = 0; j < 5; j++) {
      W[j].assign(LROWS * D, 0);
      for (int i = 0; i < LI; i++) {
        int* w = &W[j][i * D];
        if (is_mask(i)) (j ? g_m : g_m0).fill(g, w, D);
        else if (is_data(i) && !j) g_d0.fill(g, w, D);
        else if (is_data(i))
          for (int k = 1; k <= LANES; k++) w[k] = (i == SIGN_ROW ? k == 1 : wit.w[j - 1][i][k]) ^ flip;
      }
      (j ? g_b : g_b0).fill(g, &W[j][LI * D], LBL * D);
      (j ? g_e : g_e0).fill(g, &W[j][(LI + LBL) * D], LER * D);
    }
    // round 1
    static u64 tt[LER][256], bu[9][256];
    for (int j = 1; j < 5; j++) {
      col[j].load(W[j].data());
      col[j].commit(tt);
      for (int rho = 0; rho < LER; rho++)
        for (int k = 0; k < D; k++) {
          u64 v = sb(tt[rho][k], tt[rho][k + D]), hi = (v + 512) >> 10;
          W[j][(LI + LBL + rho) * D + k] -= (i64)v - (i64)(hi << 10);
          b.at(row_t(j, rho))[k] = hi;
        }
      col[j].blinders(bu);
      for (int c = 0; c < 3; c++) {
        const u64* y = bu[j / 2 * 3 + c];
        *b.at(PG_G + 3 * (j - 1) + c) = j % 2 ? sb(y[192], y[64]) : sb(y[0], y[D]);
        *b.at(PG_G + 12 + c) = ad(*b.at(PG_G + 12 + c), sb(bu[c][0], bu[c][D]));
      }
    }
    digits16(b.page.data(), page.data());
    while (!leaf_digest(page.data(), 0, dg)) {
      st.fail_digest++;
      put_digits(++*b.at(PG_N1), &page[PG_N1 * D]);
    }
    memcpy(r.d[0], dg.g[0].d, DG);
    leaf_query1(r);
    if (r.degenerate() || !filter_x(r.xs, CAP_X)) {
      st.fail_x++;
      continue;
    }
    // round 2
    K X[27];
    static K k[LI], h[LW];
    leaf_scalars(r, X);
    row_weights(X, k);
    xs.load(r.xs);
    col[0].load(W[0].data());
    col[0].commit(tt);
    for (int rho = 0; rho < LER; rho++)
      for (int l = 0; l < D; l++) b.at(row_t(0, rho))[l] = sb(tt[rho][l], tt[rho][l + D]);
    static i64 u[24][256];
    static double s2[5][24][64], mu_[5][24][64], center[24][64];
    centers(r, center);
    for (int j = 0; j < 5; j++) {
      col[j].combinations(xs, u, false);
      for (int e = 0; e < 24; e++) {
        i64 tr[64], gm[64];
        trace(u[e], tr), mask_value(W[j].data(), e, gm);
        for (int n = 0; n < 64; n++) {
          b.at(row_u(j, e))[n] = fq(tr[n] + gm[n]);
          s2[j][e][n] = tr[n] - center[e][n], mu_[j][e][n] = gm[n];
        }
      }
      lin[j].compute(col[j], X, k);
    }
    for (int i = 0; i < 5; i++)
      for (int j = i; j < 5; j++) {
        memset((void*)h, 0, sizeof h);
        weighted_correlation(col[i], col[j], k, h);
        if (i < j) {
          for (int n = 0; n < 256; n++) h[n] += h[n];
          lin[j].add_ell(i, X, h);
        }
        lin[i].add_ell(j, X, h);
        K rem[D], quot[384];
        reduce_laurent(h, rem, quot);
        for (int n = 0; n < 64; n++)
          for (int c = 0; c < 3; c++) b.at(row_h(i, j, c))[n] = (n ? rem[n] - rem[D - n] : rem[0]).a[c];
      }
    next_nonce(r, b, page.data(), dg, st, opt.first_nonce);
    // response, and the two-sided rejection step
    b.z = W[0];
    for (int i = 0; i < LROWS; i++)
      for (int j = 1; j < 5; j++) ring_times_c(r.c[j], &W[j][i * D], &b.z[i * D]);
    int J[D] = {0}, cj[D] = {0};
    for (int n = 1; n <= LANES; n++) J[n] = 1;
    for (int j = 1; j < 5; j++) ring_times_c(r.c[j], J, cj);
    double ss = 0, vs = 0;
    for (int i = 0; i <= SIGN_ROW; i++)
      for (int n = 0; n < D && is_data(i); n++) {
        double y = W[0][i * D + n], s = b.z[i * D + n] - y - cj[n] / 2.;
        ss += s * s / (SG_DATA0 * SG_DATA0), vs += (y + s) * s / (SG_DATA0 * SG_DATA0);
      }
    for (int e = 0; e < 24; e++) {
      double s3[64] = {0};
      for (int j = 1; j < 5; j++) plus_times_c(r.c[j], s2[j][e], s3);
      for (int j = 0; j < 5; j++)
        for (int n = 0; n < 64; n++) {
          double sg = j ? SG_MASK : SG_MASK0, var = sg * sg * VAR_DIGITS * (n ? 2 : 1);
          double s = j ? s2[j][e][n] : -s3[n];
          ss += s * s / var, vs += (mu_[j][e][n] + s) * s / var;
        }
    }
    st.shift = std::max(st.shift, ss);
    if ((coin[1] >> 11) * 0x1p-53 * cosh(vs) >= exp((ss - SHIFT_CAP) / 2)) {
      st.fail_reject++;
      continue;
    }
    if (!in_window(b) || !leaf_planes_fit(b.z) || norm2(page.data()) > S0 || !encode_leaf(b, enc)) {
      st.fail_public++;
      continue;
    }
    leaf_link(r);
    return;
  }
}
// The candidate simulator. It picks both challenges first and returns the record to which
// the two queries are programmed.
static void simulate_leaf(const u8* x, Oracle& g, LeafRecord& r, LeafBody& b, Bytes& enc) {
  static const Gauss g_d0(SG_DATA0), g_m0(SG_MASK0), g_b0(SG_BLIND0), g_e0(SG_ERR0), g_m(SG_MASK),
      g_b(SG_BLIND), g_e(SG_ERR);
  static Col page(N);
  static LeafDigests dg;
  static double center[24][64];
  memcpy(r.x, x, XBYTES);
  for (;;) {
    do g.get(r.chain[0], 32), expand_x(r.chain[0], r.xs);
    while (!filter_x(r.xs, CAP_X));
    r.tau = g.ext(), r.xi = g.ext(), r.kappa = g.ext(), r.nu = g.ext(), r.sigma = g.ext();
    u64 nonce = -1;
    do g.get(r.chain[1], 32), expand_c_leaf(r.chain[1], r.c), nonce++;
    while (filter_c(r.c) > CAP_C);
    std::fill(b.page.begin(), b.page.end(), 0), std::fill(b.z.begin(), b.z.end(), 0);
    *b.at(PG_N2) = nonce;
    int J[D] = {0}, cj[D] = {0};
    for (int n = 1; n <= LANES; n++) J[n] = 1;
    for (int j = 1; j < 5; j++) ring_times_c(r.c[j], J, cj);
    centers(r, center);
    auto near = [&](double v) { return (i64)floor(v + g.below(2, 1) / 2.); };  // a half is rounded either way
    vector<int> w(LROWS * D);
    for (int i = 0; i < LROWS; i++) {
      if (i > SIGN_ROW && i < 323) continue;
      (i >= LI + LBL ? g_e0 : i >= LI ? g_b0 : is_mask(i) ? g_m0 : g_d0).fill(g, &b.z[i * D], D);
      for (int n = 0; n < D && is_data(i); n++) b.z[i * D + n] += near(cj[n] / 2.);
    }
    for (int j = 1; j < 5; j++) {
      for (int i = 8; i < LROWS; i += i < 323 ? 9 : 1) {
        (i >= LI + LBL ? g_e : i >= LI ? g_b : g_m).fill(g, &w[i * D], D);
        for (int n = 0; n < D && i >= LI + LBL; n++) w[i * D + n] -= (int)g.below(1024, 2) - 512;
        ring_times_c(r.c[j], &w[i * D], &b.z[i * D]);
      }
      for (int e = 0; e < 24; e++) {
        i64 gm[64];
        mask_value(w.data(), e, gm);
        for (int n = 0; n < 64; n++) b.at(row_u(j, e))[n] = fq(gm[n] + near(center[e][n]));
      }
    }
    for (int i = 0; i < 16 * PG_G; i++) b.page[i] = (g.field() + 512) >> 10;
    for (int i = 0; i < 12; i++) *b.at(PG_G + i) = g.field();
    for (int i = 16 * (PG_H + 12); i < 16 * (PG_H + 180); i++) b.page[i] = g.field();
    solve_leaf(r, b);
    digits16(b.page.data(), page.data());
    if (!leaf_digest(page.data(), 0, dg) || !leaf_digest(page.data(), 1, dg)) continue;
    for (int n = 0; n < 2; n++) memcpy(r.d[n], dg.g[n].d, DG);
    if (in_window(b) && leaf_planes_fit(b.z) && encode_leaf(b, enc)) return;
  }
}
static void random_witness(Oracle& g, Witness& w, u8* x) {
  do {
    memset(&w, 0, sizeof w);
    for (int j = 0; j < 4; j++)
      for (int i = 0; i < 9 * 26; i++)
        if (i % 9 < 8 && (i % 9 == 0 || i / 9 >= 8)) {
          u64 r[2];
          g.get(r, 16);
          for (int k = 1; k <= LANES; k++) w.w[j][i][k] = r[k / 64] >> k % 64 & 1;
        }
  } while (!complete_witness(w, x));
}
