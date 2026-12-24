// The two lowest layers of a ByteForest, on bit planes. Their factors are sums of at most three products of bits with
// weights that do not depend on x, so the values on the grid {0, 1, infinity}^k are sums of eq(x) over ANDs of planes.
// A qword holds eight planes, one a byte, over eight values of x. Part of ByteForest.
struct Planes {
  int k, na, rows, seg; // top bits of x on the grid, arrays, rows in a batch, qwords of a row at a corner
  const V (*M)[2];
  A8 *acc;
  E8 K[16][5];
  V BT;
  u64 tmp[64] __attribute__((aligned(64)));
  inline void weigh(A8 *o, const u64 *q, const E8 &c) {
    V l = ZV, h = ZV;
    for (int i = 0; i < seg; i += 2) {
      V x = _mm512_set1_epi64(q[i]), y = _mm512_set1_epi64(q[i + 1]);
      l = vx3(l, AFF(x, M[i][0]), AFF(y, M[i + 1][0])), h = vx3(h, AFF(x, M[i][1]), AFF(y, M[i + 1][1]));
    }
    *o = a8x(*o, e8p({_mm512_permutexvar_epi8(BT, l), _mm512_permutexvar_epi8(BT, h)}, c));
  }
  // x holds 2^left corners of na arrays of 32 qwords
  void walk(const V *x, int left, int g, bool corner, V *room) {
    if (left) {
      int h = na * 4 << (left - 1);
      FOR(i, h) room[i] = vx(x[i], x[h + i]);
      walk(x, left - 1, 3 * g, corner, room + h), walk(x + h, left - 1, 3 * g + 1, corner, room + h);
      walk(room, left - 1, 3 * g + 2, false, room + h);
      return;
    }
    const u64 *q = (const u64 *)x;
    V *t = (V *)tmp;
    if (na == 1) { // the second half of the rows goes into the odd bytes
      FOR(i, 2) {
        V a = _mm512_and_si512(x[i], _mm512_srli_epi64(x[i], 8)), b = _mm512_and_si512(x[2 + i], _mm512_slli_epi64(x[2 + i], 8));
        t[i] = _mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL, a, b);
      }
      FOR(r, rows / 2) weigh(acc + g, tmp + r * seg, K[r][1]);
      if (corner) FOR(r, rows) weigh(acc + g, q + r * seg, K[r][0]);
      return;
    }
    FOR(s, 3) {
      FOR(i, 4) t[i] = _mm512_and_si512(x[i], x[4 * s + 4 + i]);
      FOR(r, rows) weigh(acc + g, tmp + r * seg, K[r][2 + s]);
    }
    if (corner) FOR(r, rows) weigh(acc + g, q + r * seg, K[r][0]), weigh(acc + g, q + 32 + r * seg, K[r][1]);
  }
};
static void columns(V *o, const F *e) { // the map from eight bits to sums of e[7], ..., e[0]
  FOR(b, 16) {
    u8 c[8];
    FOR(i, 8) c[i] = ((u8 *)(e + 7 - i))[b];
    ((u64 *)o)[b] = mat_cols(c);
  }
}
void weights(long f, long d, F *a) {
  const Nib *n = nib(f, d);
  FOR(u, 8) a[u] = _mm_set_epi64x(((u64 *)&n[u / 4].h0)[1 << u % 4], ((u64 *)&n[u / 4].l0)[1 << u % 4]) ^ F1;
}
void plane_rounds(Tr *t, F *v, int j, int k, const Pt &r, const E8 *eo, Pt &y) {
  int seg = 1 << (nx - k - 3), n3 = 1, nb = nf + nd;
  FOR(i, k) n3 *= 3;
  std::vector<F> G(n3), e(8 * seg);
  static V M[32][2];
  geq(r.data(), nx - k, e.data(), F1);
  FOR(g, seg) columns(M[g], &e[8 * g]);
#pragma omp parallel
  {
    Planes P{k, j == -3 ? 1 : 4, 32 / seg, seg, M, (A8 *)aligned_alloc(64, sizeof(A8) * n3)};
    P.BT = byte_turn();
    memset(P.acc, 0, sizeof(A8) * n3);
    V *x = (V *)aligned_alloc(64, 512L * P.na << k), ID = _mm512_set1_epi64(0x8040201008040201ULL);
    u64 q[256] __attribute__((aligned(64)));
    V sh[4][2];
    FOR(s, 4) {
      u8 b[2][64];
      FOR(i, 64) {
        int p = i & 3, z = s ? (p + s - 1) % 3 : p, o = (i & 12) + (s ? 2 : 0);
        b[0][i] = p < 3 && z < 2 ? o + z : 128, b[1][i] = p < 3 && z == 2 ? o : 128;
      }
      sh[s][0] = VL(b[0]), sh[s][1] = VL(b[1]);
    }
    int n = 0;
    auto flush = [&]() {
      for (int z = n; z < P.rows; z++) memset(P.K[z], 0, sizeof P.K[z]);
      if (j == -3) FOR(z, P.rows / 2) FOR(u, 4) e8put(&P.K[z][1], 2 * u + 1, e8get(&P.K[z + P.rows / 2][1], 2 * u));
      P.walk(x, k, 0, true, x + (4 * P.na << k));
      n = 0;
    };
#pragma omp for schedule(dynamic, 64)
    FOR(o, 1L << nb) {
      long f = o & ((1L << nf) - 1), d = o >> nf;
      const u8 *b = row(f, d);
      if (!b) continue;
      F a[8];
      weights(f, d, a);
      E8 *K = P.K[n];
      if (j == -3)
        FOR(p, 4) {
          F w = e8get(eo, (long)(p >> 1 | (p & 1) << 1) << nb | o), c = gm(w, a[2 * p]);
          e8put(K, 2 * p, c), e8put(K, 2 * p + 1, gm(w, a[2 * p + 1])), e8put(K + 1, 2 * p, gm(c, a[2 * p + 1]));
        }
      else
        FOR(h, 2) {
          F w = e8get(eo, h << nb | o), *s = a + 4 * h, l[4] = {gm(w, s[0]), gm(w, s[1])}, c[3] = {s[2], s[3], gm(s[2], s[3])};
          l[2] = gm(l[0], s[1]);
          FOR(p, 4) {
            e8put(K, 4 * h + p, l[p]), e8put(K + 1, 4 * h + p, p < 3 ? gm(w, c[p]) : F0);
            FOR(z, 3) e8put(K + 2 + z, 4 * h + p, p < 3 ? gm(l[p], c[(p + z) % 3]) : F0);
          }
        }
      FOR(s, P.na) {
        FOR(i, 1 << (nx - 6)) {
          V u = AFF(ID, VL(b + 64 * i));
          if (P.na > 1) u = _mm512_or_si512(_mm512_shuffle_epi8(u, sh[s][0]), _mm512_shuffle_epi8(_mm512_and_si512(u, _mm512_srli_epi64(u, 8)), sh[s][1]));
          ((V *)q)[i] = u;
        }
        FOR(c, 1 << k) memcpy((u64 *)x + (c * P.na + s) * 32 + n * seg, q + c * seg, 8 * seg);
      }
      if (++n == P.rows) flush();
    }
    if (n) flush();
#pragma omp critical
    FOR(g, n3) G[g] ^= e8sum(g8r(P.acc[g]));
    free(P.acc), free(x);
  }
  FOR(c, 1 << k) {
    int g = 0;
    for (int b = k; b--;) g = 3 * g + (c >> b & 1);
    G[g] ^= F1;
  }
  for (int i = k; i--;) {
    n3 /= 3;
    F w[32], h[2] = {F0, F0};
    geq(&r[nx - k], i, w, F1);
    FOR(c, 1 << i) {
      int g = 0;
      for (int b = i; b--;) g = 3 * g + (c >> b & 1);
      h[0] ^= gm(w[c], G[g]), h[1] ^= gm(w[c], G[2 * n3 + g]);
    }
    F x = y[nx - k + i] = send_round(t, v, h[0], h[1], &r[nx - k + i]);
    FOR(g, n3) G[g] ^= gm(x, G[g] ^ G[n3 + g] ^ G[2 * n3 + g] ^ gm(x, G[2 * n3 + g]));
  }
}
// both factors with the top k bits of x fixed, w = eq of the challenges; with a grid, this runs in
// every thread, and the left factor is multiplied by eq(r, o)
void plane_fold(E8 *o, int j, int k, const F *w, const E8 *eo, Grid *grid) {
  int seg = 1 << (nx - k - 3), nb = nf + nd, T = 1 << (k - 3);
  V M[8][2];
  FOR(g, T) columns(M[g], w + 8 * g);
  auto one = [&](long z) {
    long f = z & ((1L << nf) - 1), d = z >> nf;
    const u8 *b = row(f, d);
    int outs = j == -3 ? 8 : 4;
    F a[12], c[8];
    FOR(u, outs) c[u] = grid && u < outs / 2 ? e8get(eo, u << nb | z) : F1;
    if (!b) {
      FOR(u, outs) FOR(g, seg) o[(u << nb | z) * seg + g] = e8b(c[u]);
      if (grid) FOR(u, outs / 2) grid->ones ^= c[u];
      return;
    }
    weights(f, d, a);
    FOR(p, 4) {
      if (j == -3) a[2 * p] = gm(a[2 * p], c[p >> 1 | (p & 1) << 1]);
      else if (p & 1) a[8 + p] = gm(a[2 * p], a[2 * p + 1]);
      else a[2 * p] = gm(a[2 * p], c[p / 2]), a[8 + p] = gm(a[2 * p], a[2 * p + 1]), a[2 * p + 1] = gm(a[2 * p + 1], c[p / 2]);
    }
    u64 q[256] __attribute__((aligned(64))), s[2][64] __attribute__((aligned(64)));
    V BT = byte_turn(), ID = _mm512_set1_epi64(0x8040201008040201ULL), DI = _mm512_set1_epi64(0x0102040810204080ULL);
    V ix = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm512_set1_epi64(seg));
    FOR(i, 1 << (nx - 6)) ((V *)q)[i] = AFF(ID, VL(b + 64 * i));
    FOR(g, seg) {
      FOR(h, T) {
        V x = _mm512_i64gather_epi64(ix, q + 8 * h * seg + g, 8);
        ((V *)s[0])[h] = AFF(DI, _mm512_permutexvar_epi8(BT, x));
        if (j == -2) ((V *)s[1])[h] = AFF(DI, _mm512_permutexvar_epi8(BT, _mm512_and_si512(x, _mm512_srli_epi64(x, 8))));
      }
      auto plane = [&](const u64 *p) {
        V l = ZV, h = ZV;
        for (int i = 0; i < T; i += 2) {
          V x = _mm512_set1_epi64(p[8 * i]), y = _mm512_set1_epi64(p[8 * i + 8]);
          l = vx3(l, AFF(x, M[i][0]), AFF(y, M[i + 1][0])), h = vx3(h, AFF(x, M[i][1]), AFF(y, M[i + 1][1]));
        }
        return E8{_mm512_permutexvar_epi8(BT, l), _mm512_permutexvar_epi8(BT, h)};
      };
      if (j == -3)
        FOR(u, 8) {
          long x = u >> 2 | (u & 2) | (u & 1) << 2;
          o[(x << nb | z) * seg + g] = e8x(e8b(c[x]), g8m(plane(s[0] + u), e8b(a[u])));
        }
      else
        FOR(p, 4) {
          A8 x = e8p(plane(s[1] + 2 * p), e8b(a[8 + p]));
          a8acc(&x, e8p(plane(s[0] + 2 * p), e8b(a[2 * p])), e8p(plane(s[0] + 2 * p + 1), e8b(a[2 * p + 1])));
          o[((p >> 1 | (p & 1) << 1) << nb | z) * seg + g] = e8x(e8b(c[p >> 1 | (p & 1) << 1]), g8r(x));
        }
    }
    auto at = [&](long u) { return o + (u << nb | z) * seg; };
    if (grid)
      for (int u = 0; u < outs / 2; u += 2) grid->add(at(u), at(u + outs / 2), at(u + 1), at(u + 1 + outs / 2));
  };
  if (grid) {
#pragma omp for schedule(dynamic, 64)
    FOR(z, 1L << nb) one(z);
  } else {
#pragma omp parallel for schedule(dynamic, 64)
    FOR(z, 1L << nb) one(z);
  }
}
// beta~ at r's coordinates of x, and of f unless the weights depend on f: a table over ([f,] d, u2, u1, u0)
E8 *bits(const Pt &r, bool perf) {
  int n = (perf ? nf : 0) + nd, seg = 1 << (nx - 3);
  E8 *o = tab(n + 3), *ef = geq8(r.data() + nx, nf);
  std::vector<F> e(8 * seg);
  static V M[256][2];
  geq(r.data(), nx, e.data(), F1);
  FOR(g, seg) columns(M[g], &e[8 * g]);
#pragma omp parallel for schedule(dynamic, 1)
  FOR(z, 1L << (n - 3)) {
    Planes P{0, 1, 1, seg, M};
    P.BT = byte_turn();
    u64 q[256] __attribute__((aligned(64)));
    FOR(h, 8) {
      long i = 8 * z + h, d = perf ? i >> nf : i;
      A8 s = {};
      FOR(g, perf ? 1 : 1L << nf) {
        long f = perf ? i & ((1L << nf) - 1) : g;
        const u8 *y = all(f, d);
        if (!y) continue;
        FOR(c, seg / 8) ((V *)q)[c] = AFF(_mm512_set1_epi64(0x8040201008040201ULL), VL(y + 64 * c));
        P.weigh(&s, q, e8b(perf ? F1 : e8get(ef, f)));
      }
      E8 x = g8r(s);
      FOR(u, 8) e8put(o, (long)(u >> 2 | (u & 2) | (u & 1) << 2) << n | i, e8get(&x, u));
    }
  }
  untab(ef, nf);
  return o;
}
