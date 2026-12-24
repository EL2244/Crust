// Fingerprints, the native run of the program, and the ranges and bits that a parent checks.
#pragma once
#include "node.h"

// Weights cut into 24-bit halves, as doubles. Their products with small cells, and the sums
// of those products, are integers below 2^51, so that the arithmetic is exact.
struct Halves {
  vector<double> h;
  explicit Halves(const KV& w) : h(6 * w.size() + 16) {
    const u64* a = w[0].a;
    const __m512i twice = _mm512_setr_epi64(0, 0, 1, 1, 2, 2, 3, 3),
                  by = _mm512_setr_epi64(0, 24, 0, 24, 0, 24, 0, 24);
    for (size_t i = 0; i < 3 * w.size(); i += 4) {  // the size is a multiple of 4
      __m512i v =
          _mm512_permutexvar_epi64(twice, _mm512_castsi256_si512(_mm256_loadu_si256((__m256i*)(a + i))));
      v = _mm512_and_si512(_mm512_srlv_epi64(v, by), _mm512_set1_epi64(0xffffff));
      _mm512_storeu_pd(&h[2 * i], _mm512_cvtepi64_pd(v));
    }
  }
};
// out[l] = sum over the rows i of weight[first + i * step] * cell, for nl lanes (a multiple of 16)
static void weighted_rows(const Halves& w, int first, int step, const i16* cells, int cstride, int rows,
                          int nl, K* out) {
  for (int l = 0; l < nl; l += 16) {
    __m512d s[12];
    _Pragma("GCC unroll 12") for (int k = 0; k < 12; k++) s[k] = _mm512_setzero_pd();
    const double* h = &w.h[6 * first];
    for (int i = 0; i < rows; i++, h += 6 * step) {
      __m512i v = _mm512_cvtepi16_epi32(_mm256_loadu_si256((__m256i*)(cells + i * cstride + l)));
      __m512d x0 = _mm512_cvtepi32_pd(_mm512_castsi512_si256(v)),
              x1 = _mm512_cvtepi32_pd(_mm512_extracti64x4_epi64(v, 1));
      _Pragma("GCC unroll 6") for (int c = 0; c < 6; c++) {
        __m512d y = _mm512_set1_pd(h[c]);
        s[c] = _mm512_fmadd_pd(y, x0, s[c]), s[6 + c] = _mm512_fmadd_pd(y, x1, s[6 + c]);
      }
    }
    for (int g = 0; g < 2; g++)
      for (int c = 0; c < 3; c++) {
        __m512i r = sfin(_mm512_cvtpd_epi64(s[6 * g + 2 * c]), _mm512_cvtpd_epi64(s[6 * g + 2 * c + 1]), 24);
        for (int t = 0; t < 8; t++) out[l + 8 * g + t].a[c] = r[t];
      }
  }
}
static K fingerprint_node(const NodeRecord& n, const Powers& p, const KV& L, const Halves& Lnu,
                          const NodeRecord& child) {
  K m[4][64], fp = dot_ext(L.data(), child.I.data(), M), th = n.theta;
  for (int h = 0; h < 2; h++) {
    K a[64], b[64];
    weighted_rows(Lnu, row_psi2(0) + h, 16, child.psi[16] + 64 * h, D, 81, 64, m[h]);
    weighted_rows(Lnu, row_psi1(0) + h, 16, child.psi[0] + 64 * h, D, 16, 64, a);
    weighted_rows(Lnu, row_c(0) + h, 16, child.cj[0] + 64 * h, D, P, 64, b);
    for (int l = 0; l < 64; l++) m[h][l] += a[l] + b[l];
  }
  for (int l = 0; l < 64; l++) m[0][l] += m[1][l];
  for (int b = 0; b < 4; b++, th *= n.theta) fp += th * dot_ext(m[0] + 16 * b, p.xi.data(), 16);
  return fp;
}
static K fingerprint_leaf(const NodeRecord& n, const Powers& p, const Halves& Lnu, int pos,
                          const LeafRecord& leaf, const K* X) {
  K m[16];
  weighted_rows(Lnu, pos % 4, 1, leaf.xs[0], 16, NXI, 16, m);
  K fp = dot_ext(m, p.xi.data(), 16);
  for (int j = 4; j >= 1; j--) fp = fp * n.theta + dot_small(p.xi.data(), leaf.c[j], D);
  return fp * n.theta + dot_field(p.xi.data(), X[0].a, 81);
}
static void write_node_copy(i16* mc, int z, const i16 (*psi)[D], const i16 (*c)[D]) {
  auto put = [&](int row, const i16* w) {
    for (int h = 0; h < 2; h++) memcpy(mc + (row + h) * D + 64 * z, w + 64 * h, 128);
  };
  for (int u = 0; u < 81; u++) put(row_psi2(u), psi[16 + u]);
  for (int a = 0; a < 16; a++) put(row_psi1(a), psi[a]);
  for (int j = 0; j < P; j++) put(row_c(j), c[j]);
}
static void write_leaf_copy(i16* mc, int pos, const i16 (*xs)[16]) {
  for (int I = 0; I < NXI; I++) memcpy(mc + (I + pos % 4) * D + 16 * pos, xs[I], 32);
}
static void table_page(const KV& L, u64* cf) {  // the y_n^T as coefficients of the column T
  memset(cf, 0, 8 * 16 * M);
  K y[D];
  for (int n = 0; n < NTAB; n++) {
    table_value(n, L.data(), y);
    for (int l = 0; l < 3 * D; l++) cf[16 * (384 * (n % 3) + l) + n / 3] = y[l / 3].a[l % 3];
  }
}
// the weights that a geometric site puts on consecutive coefficients
static KV geo_weights(int type, const K* base) {
  auto& g = GEO[type];
  KV p = pows(base[g.b], g.n), o;
  if (g.ext) {
    for (auto& x : p)
      for (int c = 0; c < 3; c++) o.push_back(x * TT[c]);
    return o;
  }
  K s(1);
  for (int r = 0; r < g.n2; r++, s *= base[bSG])
    for (auto& x : p) o.push_back(r ? x * s : x);
  return o;
}
static void node_bases(const NodeRecord& n, const NodeBody& b, K* base) {
  for (int x = 0; x < NBASE; x++) base[x] = n.I[free_place(x)];
  for (int z = 0; z < 2; z++)
    for (int k = 0; k < 4; k++)
      base[NBASE + 4 * z + k] = node_slot(n.id.shape, z) ? b.x(x_lane(z), 3 * COPIED[k]) : K();
}
// the values sum_e sigma^e v[i + e], for the 24 shifts
static void shifted_sums(const K* v, const K& sg, const K& sg24, K* out) {
  Acc s;
  K p(1);
  for (int e = 0; e < 24; e++, p *= sg) s.add(p, v[e]);
  out[0] = s.get();
  for (int i = M - 1; i > 0; i--) out[i] = v[i] + sg * out[(i + 1) % M] - sg24 * v[(i + 24) % M];
}
enum { V1 = 1, V2 = 2, V3 = 4, V4 = 8, V_DIVISOR = 16 };  // the bits of Native::bad
struct Native {
  KV w[3], site;
  K base[NX];
  int bad = 0;
  K constant, difference;  // the values of (V3) and (V4)
  void run(const NodeRecord& n, const NodeBody& b, const u64* cfT) {
    const Program& pr = PROG[n.id.shape];
    node_bases(n, b, base);
    static u64 lanes[5][32][M + 8];
    static Planes tv[NGEO];
    const u64* src[5] = {b.cf[0].data(), b.cf[1].data(), b.cf[2].data(), b.cf[3].data(), cfT};
    for (int g = 0; g < 5; g++) {
      u64(*dst)[M + 8] = g < 2 ? &lanes[PA][16 * g] : lanes[g - 1];
      for (int k = 0; k < M; k += 8)
        for (int h = 0; h < 2; h++) {
          __m512i x[8];
          for (int t = 0; t < 8; t++) x[t] = _mm512_loadu_si512(src[g] + 16 * (k + t) + 8 * h);
          t88(x);
          for (int t = 0; t < 8; t++) _mm512_storeu_si512(dst[8 * h + t] + k, x[t]);
        }
    }
    int len[NGEO];
    for (int y = 0; y < NGEO; y++) {
      KV v = geo_weights(y, base);
      tv[y].set(v.data(), len[y] = v.size());
    }
    KV px = pows(base[bXI], D), L = lagrange(base[bR], M), Lnu = lagrange(base[bNU], M),
       L81 = lagrange(base[bR16], 81);
    KV L324 = lagrange(base[bNU], 324), L648 = lagrange(base[bNU], 648), kx(M), rev(M), tmp(M);
    for (int i = 0; i < M; i++) rev[i] = L[(M - i) % M];  // weight of row I: sum_e sigma^e L_{I-e}(r)
    shifted_sums(rev.data(), base[bSG], kpw(base[bSG], 24), tmp.data());
    for (int i = 0; i < M; i++) kx[i] = tmp[(M - i) % M];
    K mb[D], xs[D];
    weighted_rows(Halves(Lnu), 0, 1, b.mc.data(), D, NONCE_ROW, D, mb);
    if (n.id.shape != NN) weighted_rows(Halves(kx), 0, 1, b.mc.data(), D, M, D, xs);
    auto ring = [&](int z, int row) {
      return dot_small(px.data(), &b.mc[row * D + 64 * z], 64) +
             dot_small(&px[64], &b.mc[(row + 1) * D + 64 * z], 64);
    };
    site.assign(pr.sites.size(), K());
    for (size_t i = 0; i < pr.sites.size(); i++) {
      const Site& s = pr.sites[i];
      const u64* x = s.kind <= sFIX ? lanes[s.page][s.lane] + s.off : 0;
      K& v = site[i];
      Acc acc;
      switch (s.kind) {
        case sGEO: v = tv[s.type].dot(x, len[s.type]); break;
        case sFIX: {
          if (s.type == fONE) {
            v = K(x[0]);
            break;
          }
          int cnt = s.type == fEXT ? 1 : s.type == fLANE ? 8 : 27, sh = s.type == fLANE ? 6 : 1;
          for (int c = 0; c < 3; c++) {
            U t = 0;
            for (int k = 0; k < cnt; k++) t += (U)x[3 * k + c] << sh * k;
            v.a[c] = red(t);
          }
          break;
        }
        case sRING: v = ring(s.lane, s.off); break;
        case sC81:
          for (int u = 0; u < 81; u++) acc.add(L81[u], ring(s.lane, row_psi2(u)));
          v = acc.get();
          break;
        case sMB: v = dot_ext(mb + 16 * s.lane, px.data(), 16); break;
        case sXS: v = dot_ext(xs + 16 * s.lane, px.data(), 16); break;
        case sXB: v = xs[16 * s.lane + 14]; break;
        case sQB:
          for (int u = 0; u < 512; u++) {
            K y = b.y(bit_column(u), u % D);
            acc.add(L648[u], y * (y - K(1)));
          }
          v = acc.get();
          break;
        default:
          for (size_t u = 0; u < HL_.tests.size(); u++) {
            auto& t = HL_.tests[u];
            K y = b.y(24 + t.a / D, t.a % D), y2 = t.b >= 0 ? b.y(24 + t.b / D, t.b % D) : K();
            if (s.kind == sQH) acc.add(L324[u], y * (y - K(1) + (base[bSG] + base[bSG]) * y2));
            else {
              acc.add(n.I[4 * u], y);
              if (t.first_b) acc.add(n.I[pr.hash_b[u]], y2);
            }
          }
          v = acc.get();
      }
    }
    for (auto& x : w) x.assign(2 * M, K());
    auto value = [&](const LC& l) {
      K s;
      for (auto& e : l) {
        int kind = e.first >> 20, i = e.first & 0xfffff;
        s += signed_times(kind == wSITE ? site[i] : kind == wI ? n.I[i] : w[kind][i], e.second);
      }
      return s;
    };
    bad = 0;
    for (size_t g = 0; g < pr.gates.size(); g++) {
      int r = gate_row(g);
      K x = value(pr.gates[g].x), y = value(pr.gates[g].y);
      w[wB][r] = y;
      if (!pr.gates[g].quotient) w[wA][r] = x, w[wC][r] = x * y;
      else {
        if (y.z()) bad |= V_DIVISOR;
        w[wC][r] = x, w[wA][r] = x * kinv(y);
      }
    }
    for (auto& z : pr.zeros) {
      K v = value(z.first);
      if (z.second >= 3) (z.second == 3 ? constant : difference) = v;
      if (!v.z()) bad |= 1 << (z.second - 1);
    }
    for (size_t u = 0; u < HL_.tests.size(); u++) {
      auto& t = HL_.tests[u];
      w[wA][4 * u] = b.y(24 + t.a / D, t.a % D);
      if (t.b >= 0) w[wB][4 * u] = b.y(24 + t.b / D, t.b % D);
      if (t.first_b) w[wC][4 * u] = n.I[pr.hash_b[u]];
    }
    for (int u = 0; u < 512; u++) w[wA][M + 2 * u] = b.y(bit_column(u), u % D);
  }
};

// ---- What a parent writes into its bit columns about one round of digests.
static void write_digest_bits(i16* col, const Digest& g, const u64* const* p, int npages, int pslack, int o,
                              int oslack, int k2, int k3) {
  i64 v[D];
  for (int r = 0; r < 3 * npages; r++) {
    for (int l = 0; l < D; l++) v[l] = 15 - __builtin_popcountll(p[r / 3][r % 3 * D + l] >> 32);
    put_planes(col, pslack + 4 * r, 4, v, 0);
  }
  for (int l = 0; l < D; l++) v[l] = 11 - __builtin_popcount(g.o[l / 2] & (l % 2 ? 0xaaaaaa00 : 0x55555500));
  put_planes(col, oslack, 4, v, 0);
  for (int l = 0; l < D; l++) {
    for (int r = 0; r < 5; r++) col[(k2 + r) * D + l] = (g.k2[l / 2] + 512) >> (2 * r + l % 2) & 1;
    for (int r = 0; r < 2; r++) col[(k3 + r) * D + l] = (g.k3[l / 4] + 128) >> (4 * r + l % 4) & 1;
  }
}
static void write_e_slack(i16* col, int row, int k, const u32* e) {
  for (int w = 0; w < 32; w++)
    for (int b = 0; b < 4; b++)
      col[(row + b) * D + 4 * w + k] = (15 - __builtin_popcount(e[w] >> 16)) >> b & 1;
}
// free cells and quotients of the two digest claims: f2 has 64 + 128 values, f3 has 96 + 128
static void digest_quotients(const Digest& g, u64* f2, u64* f3) {
  __int128 d2[256], d3[256];
  for (int k = 0; k < 256; k++) d2[k] = g.s2[k], d3[k] = g.s3[k];
  for (int l = 0; l < D; l++) {
    u64 mask = 0x5555555555555555ULL;
    i64 part = (i64)(g.o[l / 2] >> l % 2 & mask) + (i64)q2 * ((g.k2[l / 2] + 512) >> l % 2 & mask);
    d2[l] -= 2 * (__int128)part, d2[l + 1] -= part;
    if (l % 2) d2[l] += (i64)q2 << 9;
    i64 nib = (i64)q2 * ((g.k3[l / 4] + 128) >> l % 4 & 0x11);
    for (int c = 0; c < 4; c++) d3[l + c] -= nib << (3 - c);
    if (l % 4 == 3) d3[l] += ((i64)q2 << 7) - g.e[l / 4];
  }
  for (int k = 0; k < D; k++) {
    f2[64 + k] = fq((i64)d2[D + k]), f3[96 + k] = fq((i64)d3[D + k]);
    if (k % 2 == 0) f2[k / 2] = fq((i64)(d2[k] - d2[D + k]));
    if (k % 4 < 3) f3[32 * (k % 4) + k / 4] = fq((i64)(d3[k] - d3[D + k]));
  }
}
// (K3), with the bits that show it
static bool range_bits(int shape, const NodeBody& b, i16* b0, i16* b1) {
  bool ok = true;
  for (int z = 0; z < 2; z++) {
    bool nd = node_slot(shape, z);
    for (int k = 0; k < (nd ? 8 : 12); k++) {
      int g = 12 * z + k, o = g_off(g);
      i64 v[64];
      for (int l = 0; l < 64; l++)
        v[l] = ce(l ? sb(b.a(g / 2, o + l), b.a(g / 2, o + D - l)) : b.a(g / 2, o));
      if (nd && k == 7) break;
      ok &= put_planes(g_col(g / 2) ? b1 : b0, g_row(g / 2), 27, v, 1 << 26, g % 2 * 64, 64);
      i64 s = g_bound(nd, k) - v[0];
      ok &= s >= 0 && s < 1 << 27;
      for (int l = 0; l < 27; l++) b0[(nSL + g) * D + l] = s >> l & 1;
    }
    for (int n = 0, r0 = nV + 208 * z; n < (nd ? 6 : 8); n++) {
      int np = nd && !n ? 30 : 26, j = 12 * z + (nd && n ? n + 1 : n);
      i64 v[D];
      for (int l = 0; l < D; l++)
        v[l] = ce(np == 30 ? ad(b.m3(j, 384 + l), mu(64, b.m3(j + 1, 384 + l))) : b.m3(j, 384 + l));
      ok &= put_planes(b1, r0, np, v, 1LL << (np - 1));
      r0 += np;
    }
  }
  return ok;
}
static void split64(const vector<int>& z, i16* a, i16* b) {
  for (int i = 0; i < N; i++) {
    int d = ((z[i] + 32) & 63) - 32;
    a[i] = d, b[i] = (z[i] - d) >> 6;
  }
}
// sum_j c_j a_j before reduction, where a_j[l] = get(j, l)
template <class F> static void fold_messages(const i16 (*c)[D], F get, u64* out) {
  i64 t[256] = {0}, a[D];
  for (int j = 0; j < P; j++) {
    for (int l = 0; l < D; l++) a[l] = get(j, l);
    for (int k = 0; k < D; k++)
      if (c[j][k] > 0)
        for (int l = 0; l < D; l++) t[k + l] += a[l];
      else if (c[j][k] < 0)
        for (int l = 0; l < D; l++) t[k + l] -= a[l];
  }
  for (int l = 0; l < 256; l++) out[l] = fq(t[l]);
}
