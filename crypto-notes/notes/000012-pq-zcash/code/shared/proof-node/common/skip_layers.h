// helpers of the skip rounds
AI void t16(V *a) {
  V b[16];
  U() for (int i = 0; i < 16; i += 2) {
    b[i] = _mm512_unpacklo_epi32(a[i], a[i + 1]);
    b[i + 1] = _mm512_unpackhi_epi32(a[i], a[i + 1]);
  }
  U() for (int h = 0; h < 16; h += 4) U() for (int i = 0; i < 2; i++) {
    a[h + 2 * i] = _mm512_unpacklo_epi64(b[h + i], b[h + i + 2]);
    a[h + 2 * i + 1] = _mm512_unpackhi_epi64(b[h + i], b[h + i + 2]);
  }
  U() for (int h = 0; h < 16; h += 8) U() for (int i = 0; i < 4; i++) {
    b[h + i] = _mm512_shuffle_i32x4(a[h + i], a[h + i + 4], 0x88);
    b[h + i + 4] = _mm512_shuffle_i32x4(a[h + i], a[h + i + 4], 0xdd);
  }
  U() for (int i = 0; i < 8; i++) {
    a[i] = _mm512_shuffle_i32x4(b[i], b[i + 8], 0x88);
    a[i + 8] = _mm512_shuffle_i32x4(b[i], b[i + 8], 0xdd);
  }
}
static void ev_make(u64 (*EV)[32], const F *pw) {
  for (int i = 0; i < 32; i++)
    for (int o = 0; o < 16; o++) {
      u64 m = 0;
      for (int k = 0; k < 8; k++) m |= (u64)((u8 *)(pw + 8 * i + k))[o] << (8 * (7 - k));
      EV[o][i] =
          _mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080ULL), _mm_set1_epi64x(m), 0));
    }
}
static u64 LV2[16][32];
static void acc_red(V *acc, int n, u64 (*EV)[32], F *out) {
  u8 ia[64], ib[64];
  for (int j = 0; j < 16; j++)
    for (int e = 0; e < 4; e++) {
      ia[4 * j + e] = 16 * e + j;
      ib[16 * e + j] = 4 * j + e;
    }
  V IA = VL(ia), IBk = VL(ib), I0 = _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0),
    I1 = _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4);
  static __thread V r[16], hh[32];
  for (int p = 0; p < n; p += 8) {
    V a[16];
    U() for (int i = 0; i < 16; i++) {
      V *q = acc + 6 * (p + i / 2) + (i & 1), l = q[0], h = q[4], m = vx3(q[2], l, h);
      a[i] = PB(IA, l);
      hh[i] = PB(IA, m);
      hh[16 + i] = PB(IA, h);
    }
    for (int s = 0; s < 3; s++) {
      if (s) {
        U() for (int i = 0; i < 16; i++) a[i] = hh[16 * s - 16 + i];
      }
      t16(a);
      for (int o = 0; o < 16; o++) {
        const u64 *R = s < 2 ? EV[o] + 16 * s : LV2[o];
        V t = s ? r[o] : _mm512_setzero_si512();
        U() for (int j = 0; j < 16; j += 2) t = vx3(t, gab(a[j], R + j), gab(a[j + 1], R + j + 1));
        r[o] = t;
      }
    }
    U() for (int i = 0; i < 16; i++) a[i] = r[i];
    t16(a);
    U() for (int i = 0; i < 16; i += 2) {
      V x = PB(IBk, a[i]), y = PB(IBk, a[i + 1]);
      VS(out + 8 * p + 4 * i, _mm512_permutex2var_epi64(x, I0, y));
      VS(out + 8 * p + 4 * i + 4, _mm512_permutex2var_epi64(x, I1, y));
    }
  }
}

static void eqt(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (int i = (1 << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
} // first variable = top bit
static void lagr(F z, int m, F *L) {
  for (int d = 0; d < (1 << m); d++) L[d] = fx(z, WF[d]);
  finvn(L, 1 << m);
  F s = sk(m, z);
  for (int d = 0; d < (1 << m); d++) L[d] = fm(L[d], s);
}
static F cub(F t, F *m, F x) {
  F m1 = fx(t, fx(m[1], m[2]));
  return fx(m[0], fm(x, fx(m1, fm(x, fx(m[1], fm(x, m[2]))))));
}
static void g8ifft(u8 *a, int st, int base) {
  for (int k = 0; k < 4; k++)
    for (int s = 0; s < 16; s += 2 << k) {
      u8 t = W8[(base + s) >> k];
      for (int i = s; i < s + (1 << k); i++) {
        a[(i + (1 << k)) * st] ^= a[i * st];
        a[i * st] ^= GM[t][a[(i + (1 << k)) * st]];
      }
    }
}
// Tables for a skip round at the challenge z. Each point is weighted by 1/m, as in a Goppa code, where m is the
// minimal polynomial of z over GF(2^8).
static void goppa(F z) {
  F p[17], x = z;
  p[0] = F1;
  for (int i = 0; i < 16; i++) {
    p[i + 1] = p[i];
    for (int k = i; k > 0; k--) p[k] = fx(p[k - 1], fm(p[k], x));
    p[0] = fm(p[0], x);
    x = fsn(x, 8);
  }
  u8 m[17], mv[128], c[8], q[256];
  for (int i = 0; i < 17; i++) {
    int f = 0;
    while (!fe(IO[f], p[i])) f++;
    m[i] = f;
  }
  for (int d = 0; d < 128; d++) {
    u8 a = 0;
    for (int i = 16; i >= 0; i--) a = GM[a][W8[d]] ^ m[i];
    mv[d] = a;
  }
  for (int h = 0; h < 64; h++) {
    u8 a = GI[mv[2 * h]], b = GI[mv[2 * h + 1]], t = W8[2 * h];
    for (int i = 0; i < 4; i++) {
      c[i] = GM[rv[i]][a];
      c[4 + i] = GM[rv[i]][b];
    }
    FM[2 * h] = mat_cols(c);
    for (int i = 0; i < 4; i++) {
      c[i] = GM[c[i]][t];
      c[4 + i] = GM[c[4 + i]][t ^ 1];
    }
    FM[2 * h + 1] = mat_cols(c);
  }
  for (int d = 0; d < 16; d++)
    for (int y = 0; y < 16; y++) q[16 * d + y] = GM[mv[d] ^ mv[16 + y]][GI[W8[d] ^ W8[16 + y]]];
  for (int d = 0; d < 16; d++) g8ifft(q + 16 * d, 1, 16);
  for (int y = 0; y < 16; y++) g8ifft(q + y, 16, 0);
  F X[16], lam = sk(7, z), col[128], inv[128];
  X[0] = lam;
  for (int k = 0; k < 4; k++) {
    F s = sk(k, z);
    for (int i = 0; i < (1 << k); i++) X[(1 << k) + i] = fm(X[i], s);
  }
  for (int j = 0; j < 16; j++) {
    F a = F0;
    for (int l = 0; l < 16; l++) {
      CT[j][l] = MM[q[16 * j + l]];
      a = fx(a, fm(IO[q[16 * j + l]], X[l]));
    }
    Q[j] = a;
    for (int u = 0; u < 8; u++) col[8 * j + u] = fm(a, IO[1 << u]);
  }
  lm_make(&Lq, col);
  if (!lm_inv(col, inv)) abort();
  lm_make(&Lqi, inv);
  u8 o[16], n[16];
  memcpy(o, inv, 16);
  for (int l = 0; l < 16; l++) {
    n[l] = 0;
    for (int j = 0; j < 16; j++) n[l] ^= GM[o[j]][q[16 * j + l]];
  }
  for (int y = 0; y < 32; y++) {
    u8 a[16];
    memcpy(a, n, 16);
    for (int k = 3; k >= 0; k--)
      for (int i = 0; i < (1 << k); i++) a[i] ^= GM[W8[y >> k]][a[i + (1 << k)]];
    IY[y] = a[0];
  }
  F L[32];
  lagr(z, 5, L);
  F l2 = fs(lam);
  for (int y = 0; y < 31; y++) {
    F a = fm(l2, fx(L[y], L[31]));
    for (int u = 0; u < 8; u++) BW[8 * y + u] = fm(a, IO[1 << u]);
  }
} // deg<=30 => value at 31 = sum of the others
#define MAC(c, x, y) \
  { \
    c[0] = vx(c[0], CL(x, y, 0)); \
    c[1] = vx(c[1], CL(x, y, 0x11)); \
    c[2] = vx3(c[2], CL(x, y, 1), CL(x, y, 0x10)); \
  }
AI V red3(V *c) { return vred(vx(c[0], _mm512_bslli_epi128(c[2], 8)), vx(c[1], _mm512_bsrli_epi128(c[2], 8))); }
// a + r*d with r0=r, r1=r*X^64
AI V fma_(V a, V d, V r0, V r1) {
  V l = vx3(a, CL(d, r0, 0), CL(d, r1, 1)), h = vx(CL(d, r0, 0x10), CL(d, r1, 0x11));
  return vx3(l, _mm512_bslli_epi128(h, 8), CL(h, _mm512_set1_epi64(0x87), 1));
}
