// Lemma 5, prover's side: lifting claims on bits from GF(2^127) to polynomials, and the sums of the ring switch.
#pragma once
#define AFF(x, m) _mm512_gf2p8affine_epi64_epi8(x, m, 0)
typedef std::vector<u64> Poly; // over GF(2), 64 coefficients a limb
static Poly pmulx(const Poly &a, const Poly &b) {
  Poly o(a.size() + b.size());
  FOR(i, a.size())
    FOR(j, b.size()) {
      F p = CLM(_mm_cvtsi64_si128(a[i]), _mm_cvtsi64_si128(b[j]), 0);
      o[i + j] ^= p[0], o[i + j + 1] ^= p[1];
    }
  return o;
}
static Poly plift(F a) { return {(u64)a[0], (u64)a[1]}; }
static void paddx(Poly &a, const Poly &b) {
  if (a.size() < b.size()) a.resize(b.size());
  FOR(i, b.size()) a[i] ^= b[i];
}
static Poly pquot(Poly a) { // the quotient by psi^127 + psi + 1
  Poly q(a.size());
  for (long i = 64 * a.size(); i-- > 127;)
    if (a[i / 64] >> i % 64 & 1)
      for (long j : {i, i - 126, i - 127}) a[j / 64] ^= 1ULL << j % 64, q[(i - 127) / 64] |= 1ULL << (i - 127) % 64;
  return q;
}
static F peval(const u64 *a, int limbs, F x) {
  F r = F0;
  for (int i = 64 * limbs; i--;) r = fm(r, x) ^ uf(a[i / 64] >> i % 64 & 1);
  return r;
}
static V byte_turn() { // byte 8 i + j <- byte 8 j + i
  u8 b[64];
  FOR(i, 64) b[i] = i % 8 * 8 + i / 8;
  return VL(b);
}
AI void qword_turn(V *a) {
  V b[8], c[8];
  FOR(i, 4) b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
  FOR(h, 2) FOR(i, 2) {
    c[4 * h + i] = _mm512_shuffle_i64x2(b[4 * h + i], b[4 * h + i + 2], 0x88);
    c[4 * h + i + 2] = _mm512_shuffle_i64x2(b[4 * h + i], b[4 * h + i + 2], 0xdd);
  }
  FOR(i, 4) a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88), a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
}
// o = a + r (a + b) on eight polynomials of n limbs; o has n + 2
AI void lane_fold(V *o, const V *a, const V *b, int n, F r) {
  V R_ = _mm512_broadcast_i32x4(r), p = ZV, q = ZV;
  FOR(i, n) {
    V d = vx(a[i], b[i]), e0 = CLV(d, R_, 0), o0 = CLV(d, R_, 1), e1 = CLV(d, R_, 16), o1 = CLV(d, R_, 17);
    V x = vx3(a[i], p, _mm512_unpacklo_epi64(e0, o0));
    p = vx3(q, _mm512_unpackhi_epi64(e0, o0), _mm512_unpacklo_epi64(e1, o1));
    q = _mm512_unpackhi_epi64(e1, o1);
    o[i] = x;
  }
  o[n] = p, o[n + 1] = q;
}
// sum_x W(x) prod_b (1 + r_b + x_b) over GF(2)[psi], for the bits W at w, which are 0 from byte used on; at least 2^15 bits
static Poly lift_sum(const u8 *w, long used, const Pt &r) {
  int n = r.size(), c = n < 18 ? n : 18; // a task takes 2^c bits, an eighth of them in each lane
  static V M[32][16];
  std::vector<Poly> e{{1}};
  FOR(b, 8) {
    FOR(i, 1 << b) e.push_back(pmulx(e[i], plift(r[b])));
    FOR(i, 1 << b) paddx(e[i], e[i + (1 << b)]);
  }
  for (auto &x : e) x.resize(17);
  FOR(p, 32) FOR(o, 128) {
    u8 col[8];
    FOR(k, 8) col[k] = ((u8 *)e[8 * p + k].data())[o];
    ((u64 *)M[p])[o] = mat_cols(col);
  }
  long tasks = 1L << (n - c), lane = 1L << (c - 6);
  std::vector<Poly> t(tasks);
  V BT = byte_turn();
#pragma omp parallel for schedule(dynamic, 4)
  FOR(z, tasks) {
    const u8 *s = w + (z << (c - 3));
    if (z << (c - 3) >= used) continue;
    V st[12][40], cur[2][40], q[8];
    for (long g = 0; g < lane / 64; g++) {
      FOR(l, 8) q[l] = VL(s + l * lane + 64 * g);
      qword_turn(q);
      FOR(l, 8) q[l] = _mm512_permutexvar_epi8(BT, q[l]);
      FOR(h, 2) {
        V a[16] = {};
        FOR(p, 16) {
          V x = _mm512_set1_epi64(((u64 *)q)[32 * h + 2 * p]), y = _mm512_set1_epi64(((u64 *)q)[32 * h + 2 * p + 1]);
          _Pragma("GCC unroll 16") for (int o = 0; o < 16; o++) a[o] = vx3(a[o], AFF(x, M[2 * p][o]), AFF(y, M[2 * p + 1][o]));
        }
        FOR(o, 16) cur[h][o] = _mm512_permutexvar_epi8(BT, a[o]);
      }
      lane_fold(cur[0], cur[0], cur[1], 16, r[8]);
      int k = 0;
      for (; g >> k & 1; k++) lane_fold(cur[0], st[k], cur[0], 18 + 2 * k, r[9 + k]);
      memcpy(st[k], cur[0], 64 * (18 + 2 * k));
    }
    int k = c - 12, len = 18 + 2 * k;
    std::vector<Poly> p(8, Poly(len));
    FOR(l, 8) FOR(i, len) p[l][i] = ((u64 *)&st[k][i])[l];
    FOR(b, 3) FOR(i, 4 >> b) {
      Poly d = p[2 * i];
      paddx(d, p[2 * i + 1]);
      d = pmulx(d, plift(r[c - 3 + b]));
      paddx(d, p[2 * i]);
      p[i] = d;
    }
    t[z] = p[0];
  }
  for (int b = c; b < n; b++) {
    std::vector<Poly> u(t.size() / 2);
#pragma omp parallel for
    FOR(i, u.size()) {
      Poly d = t[2 * i];
      paddx(d, t[2 * i + 1]);
      u[i] = pmulx(d, plift(r[b]));
      paddx(u[i], t[2 * i]);
    }
    t.swap(u);
  }
  return t[0];
}
// s[c] += k sum_J eq(r, J) bit c of word J, over GF(2^127); at least 2^8 words
static void switch_sums(F *s, const F *w, long used, const Pt &r, F k) {
  int n = r.size();
  F e[256], *hi = (F *)malloc(16L << (n - 8));
  static V M[32][2];
  feq(r.data(), 8, e, F1), feq(r.data() + 8, n - 8, hi, k);
  FOR(g, 32) FOR(o, 16) {
    u8 col[8];
    FOR(j, 8) col[j] = ((u8 *)(e + 8 * g + j))[o];
    ((u64 *)M[g])[o] = mat_cols(col);
  }
  u8 ix[2][64];
  FOR(h, 2) FOR(i, 64) ix[h][i] = 16 * (7 - i % 8) + 8 * h + i / 8;
  V BT = byte_turn(), I0 = VL(ix[0]), I1 = VL(ix[1]), ID = _mm512_set1_epi64(0x8040201008040201ULL);
#pragma omp parallel
  {
    A8 acc[16] = {};
    V b[32][2];
#pragma omp for schedule(dynamic, 64)
    FOR(z, (used + 255) / 256) {
      FOR(g, 32) {
        V x = VL(w + 256 * z + 8 * g), y = VL(w + 256 * z + 8 * g + 4);
        b[g][0] = AFF(ID, _mm512_permutex2var_epi8(x, I0, y)), b[g][1] = AFF(ID, _mm512_permutex2var_epi8(x, I1, y));
      }
      E8 h = e8b(hi[z]);
      FOR(p, 16) {
        V l = ZV, u = ZV;
        FOR(g, 16) {
          V x = _mm512_set1_epi64(((u64 *)b[2 * g])[p]), y = _mm512_set1_epi64(((u64 *)b[2 * g + 1])[p]);
          l = vx3(l, AFF(x, M[2 * g][0]), AFF(y, M[2 * g + 1][0])), u = vx3(u, AFF(x, M[2 * g][1]), AFF(y, M[2 * g + 1][1]));
        }
        acc[p] = a8x(acc[p], e8p({_mm512_permutexvar_epi8(BT, l), _mm512_permutexvar_epi8(BT, u)}, h));
      }
    }
#pragma omp critical
    FOR(p, 16) {
      E8 x = f8r(acc[p]);
      FOR(u, 8) s[8 * p + u] ^= e8get(&x, u);
    }
  }
  free(hi);
}
// a[J] += Lambda(k eq(r, J)), where Lambda(x) = sum_j c[j] x^(2^j)
static void switch_weights(F *a, long used, const Pt &r, F k, const F *c) {
  int n = r.size(), lo = n < 10 ? n : 10;
  F col[128], *e = (F *)malloc(16L << lo), *hi = (F *)malloc(16L << (n - lo));
  FOR(i, 128) {
    F x = uf((u128)1 << i);
    col[i] = F0;
    FOR(j, 128) col[i] ^= fm(c[j], x), x = fs(x);
  }
  static V M[32];
  FOR(h, 2) FOR(s, 8) FOR(o, 2) FOR(q, 8) {
    u8 b[8];
    FOR(j, 8) b[j] = ((u8 *)(col + 64 * h + 8 * ((q + s) & 7) + j))[8 * o + q];
    ((u64 *)(M + 16 * h + 2 * s + o))[q] = mat_cols(b);
  }
  feq(r.data(), lo, e, F1), feq(r.data() + lo, n - lo, hi, k);
  V BT = byte_turn();
#pragma omp parallel for schedule(dynamic, 16)
  FOR(z, (used + (1L << lo) - 1) >> lo)
    for (long i = 0; i < 1L << lo; i += 8) {
      E8 p = f8m(e8load(e + i), e8b(hi[z]));
      V x = _mm512_permutexvar_epi8(BT, p.l), y = _mm512_permutexvar_epi8(BT, p.h), l = ZV, h = ZV;
#define STEP(s) \
  { \
    V u = _mm512_alignr_epi64(x, x, s), w = _mm512_alignr_epi64(y, y, s); \
    l = vx3(l, AFF(u, M[2 * s]), AFF(w, M[16 + 2 * s])), h = vx3(h, AFF(u, M[2 * s + 1]), AFF(w, M[17 + 2 * s])); \
  }
      STEP(0) STEP(1) STEP(2) STEP(3) STEP(4) STEP(5) STEP(6) STEP(7)
      F *o = a + (z << lo) + i;
      e8store(o, e8x(e8load(o), {_mm512_permutexvar_epi8(BT, l), _mm512_permutexvar_epi8(BT, h)}));
    }
  free(e), free(hi);
}
