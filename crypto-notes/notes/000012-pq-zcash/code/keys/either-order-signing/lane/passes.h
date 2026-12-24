// The passes of Products over the slots (part of that struct).
  template <int S> AI void products(const E *A, const E *B, A3 *s) { E a[pow3(S)], b[pow3(S)]; extend<S>(A, a), extend<S>(B, b); U_ for (int p = 0; p < pow3(S); p++) mc3(s + p, a[p], b[p]); }
  void first_stored() {
    A3 s[27] = {};
    for (long p = 0; p < np; p++) {
      const E *A = lev[k + 1] + 2 * p * G, *B = A + G, w = kbc(wp[p]);
      for (long i = 0; i < G / 8; i++) { E e = kmul(ej[i], w), y[8]; U_ for (int u = 0; u < 8; u++) ahead(A + 8 * i + u), ahead(B + 8 * i + u), y[u] = kmul(A[8 * i + u], e); products<3>(y, B + 8 * i, s); }
    }
    for (int p = 0; p < 27; p++) grid.q[p] = kred(s[p]);
  }
  // pairs of bytes (k = 14) or of nibbles (k = 15), with the weight of the pair in the first table
  template <bool BYTES> void first_looked_up() {
    vector<Ac> s(27 * G / 8, A0);
    int per = BYTES ? 4 : 2;
    Tab first[BLOCK];
    for (long p0 = 0; p0 < np; p0 += BLOCK) {
      for (int p = 0; p < BLOCK; p++) first[p] = scale(nib[per * (p0 + p)], kbc(wp[p0 + p]));
      for (long i = 0; i < G / 8; i++)
        for (int p = 0; p < BLOCK; p += 2) {
          E a[2][27], b[2][27];
          for (int j = 0; j < 2; j++) {
            long bit = 4 * per * (p0 + p + j);
            const Tab *c = nib + bit / 4;
            E y[8], z[8];
            U_ for (int u = 0; u < 8; u++) {
              V w = down(W[(bit >> 6) * G + 8 * i + u], bit & 63);
              y[u] = look(first[p + j], w), z[u] = look(c[1], _mm512_srli_epi64(w, 4));
              if (BYTES) y[u] = kmul(y[u], z[u]), z[u] = kmul(look(c[2], _mm512_srli_epi64(w, 8)), look(c[3], _mm512_srli_epi64(w, 12)));
            }
            extend<3>(y, a[j]), extend<3>(z, b[j]);
          }
          for (int q = 0; q < 27; q++) mac2(&s[27 * i + q], a[0][q], b[0][q], a[1][q], b[1][q]);
        }
    }
    for (int q = 0; q < 27; q++) { A3 z = {}; for (long i = 0; i < G / 8; i++) mc3(&z, kred(s[27 * i + q]), ej[i]); grid.q[q] = kred(z); }
  }
  // On the two lowest levels, a factor is 1 plus a sum of monomials in its bits. A unit is a word of 64 products of two monomials,
  // or of 64 monomials, with a coefficient for each. Sums of such words over groups are again bits.
  AI V pick(V x, u64 m) { return _mm512_and_si512(x, _mm512_set1_epi64(m)); }
  AI V join(V x, V y, u64 m) { return _mm512_ternarylogic_epi64(_mm512_set1_epi64(m), x, y, 0xca); } // x under the mask, else y
  AI V both(V x) { return _mm512_and_si512(x, _mm512_srli_epi64(x, 1)); }
  AI V shl(V x, int s) { return _mm512_sllv_epi64(x, _mm512_set1_epi64(s)); }
  static constexpr u64 EVEN = 0x5555555555555555, NIB = 0x1111111111111111;
  // unit u of nine for four words from w on (two for k = 17): the left and right monomials
  void operands(long w, int u, long g, V &l, V &r) {
    const V *x = W + w * G + g;
    if (k == 17) { V a = x[2 * u * G], b = x[(2 * u + 1) * G]; l = join(a, shl(b, 1), EVEN), r = join(down(a, 1), b, EVEN); return; }
    if (u == 8) { l = r = ZE; for (int i = 0; i < 4; i++) { V y = both(x[i * G]); l = vx(l, shl(pick(y, NIB), i)), r = vx(r, shl(pick(down(y, 2), NIB), i)); } return; }
    V a = x[u / 2 * G], y = both(a);
    if (u & 1) l = join(join(y, shl(y, 1), NIB), shl(a, 2), 3 * NIB), r = join(down(a, 2), join(y, shl(y, 1), 4 * NIB), 3 * NIB);
    else l = join(a, shl(a, 2), 3 * NIB), r = join(down(a, 2), join(down(a, 1), shl(a, 1), 4 * NIB), 3 * NIB);
  }
  // co[u][bit]: the coefficients of those units
  void coefficients(long w, u128 (*co)[64]) {
    alignas(64) u128 y[9][8];
    if (k == 17) {
      for (long i = 0; i < 128; i++) { const u128 *x = &h[64 * w + 2 * i]; co[i / 64][i % 32 * 2 + i / 32 % 2] = kmul(wp[32 * w + i], kmul(x[0] ^ 1, x[1] ^ 1)); }
      return;
    }
    for (long i = 0; i < 64; i += 8) { // eight nibbles at a time
      E m[6], c = kload(&wp[16 * w + i]);
      for (int j = 0; j < 4; j++) { for (int l = 0; l < 8; l++) y[0][l] = h[64 * w + 4 * (i + l) + j] ^ 1; m[j] = kload(y[0]); }
      m[5] = kmul(m[2], m[3]), m[0] = kmul(m[0], c), m[4] = kmul(m[0], m[1]), m[1] = kmul(m[1], c);
      static const int l[9] = {0, 1, 0, 1, 4, 4, 0, 1, 4}, r[9] = {2, 3, 3, 2, 2, 3, 5, 5, 5};
      for (int j = 0; j < 9; j++) kstore(y[j], kmul(m[l[j]], m[r[j]]));
      for (int n = 0; n < 8; n++) { for (int j = 0; j < 8; j++) co[i / 16 * 2 + j / 4][(i + n) % 16 * 4 + j % 4] = y[j][n]; co[8][(i + n) % 16 * 4 + i / 16] = y[8][n]; }
    }
  }
  void first_on_bits() {
    Points P(s1);
    int per = k == 17 ? 2 : 9, c = 1 << s1, used = 0;
    long rest = G >> s1;
    Points U(s1 - 2); // the upper digits are extended in memory, the two lowest in registers
    static V m[UNITS][16], y[9][UNITS];
    struct { long w; int u; } unit[UNITS];
    memset(acc, 0, 1024 * P.n * rest);
    auto flush = [&] {
      for (long i = 0; i < rest; i++) {
        for (int j = 0; j < used; j++)
          for (int p = 0; p < U.n; p++) {
            V *o = Y + 8 * (j * U.n + p), *a = Y + 8 * (j * U.n + U.a[p]), *b = Y + 8 * (j * U.n + U.b[p]);
            if (U.b[p] < 0) for (int u = 0; u < 4; u++) operands(unit[j].w, unit[j].u, c * i + 4 * U.a[p] + u, o[u], o[4 + u]);
            else U_ for (int u = 0; u < 8; u++) o[u] = vx(a[u], b[u]);
          }
        for (int p = 0; p < U.n; p++) {
          for (int j = 0; j < used; j++) {
            const V *x = Y + 8 * (j * U.n + p);
            V s[2][9];
            U_ for (int u = 0; u < 2; u++, x += 4) { V *o = s[u]; o[0] = x[0], o[1] = x[1], o[2] = vx(x[0], x[1]), o[3] = x[2], o[4] = x[3], o[5] = vx(x[2], x[3]), o[6] = vx(x[0], x[2]), o[7] = vx(x[1], x[3]), o[8] = vx(o[2], o[5]); }
            U_ for (int u = 0; u < 9; u++) y[u][j] = across(_mm512_and_si512(s[0][u], s[1][u]));
          }
          for (int u = 0; u < 9; u++) planes(acc + 16 * (i * P.n + 9 * p + u), y[u], m, used);
        }
      }
      used = 0;
    };
    u128 co[9][64];
    for (long w = 0; w < words; w += 4) {
      coefficients(w, co);
      for (int u = 0; u < per; u++) { matrices64(co[u], m[used]), unit[used++] = {w, u}; if (used == UNITS) flush(); }
    }
    if (used & 1) memset(m[used], 0, 1024), unit[used++] = {0, 0};
    flush();
    for (int p = 0; p < P.n; p++) { A3 z = {}; for (long i = 0; i < rest; i++) mc3(&z, gather(acc + 16 * (i * P.n + p)), ej[i]); grid.q[p] = kred(z); }
    // the terms with one monomial, at the Boolean points: a word of bits and, for k = 16, two words of products in one
    memset(acc, 0, 1024 * G);
    for (long w = 0; w < words; w += 4) {
      int units = k == 17 ? 4 : 6;
      for (int u = 0; u < units; u++) {
        for (int i = 0; i < 64; i++) {
          long j = u < 4 ? 64 * (w + u) + i : 64 * (w + 2 * u - 8 + i % 2) + i / 2 * 2;
          co[0][i] = kmul(wp[j >> BITS - k], u < 4 ? h[j] ^ 1 : kmul(h[j] ^ 1, h[j + 1] ^ 1));
        }
        matrices64(co[0], m[u]);
      }
      for (long g = 0; g < G; g++) {
        const V *x = W + w * G + g;
        V y[6];
        for (int u = 0; u < units; u++) y[u] = across(u < 4 ? x[u * G] : join(both(x[(2 * u - 8) * G]), shl(both(x[(2 * u - 7) * G]), 1), EVEN));
        planes(acc + 16 * g, y, m, units);
      }
    }
    for (int p = 0; p < P.n; p++) if (P.b[p] < 0) { A3 z = {}; for (long i = 0; i < rest; i++) mc3(&z, gather(acc + 16 * (c * i + P.a[p])), ej[i]); grid.q[p] ^= kred(z); }
  }
  // each bit of the words x(g), summed over 2^s1 groups under the matrices m: o[bit], one value for each lane
  template <class X> __attribute__((always_inline)) void fold_bits(X x, const u64 (*m)[16], E *o) {
    V y[4][8];
    int c = 1 << s1 - 3;
    for (int i = 0; i < c; i++) { U_ for (int u = 0; u < 8; u++) y[i][u] = x(8 * i + u); bytes8(y[i]); U_ for (int u = 0; u < 8; u++) y[i][u] = AF(_mm512_set1_epi64(0x8040201008040201), y[i][u]); }
    for (int j = 0; j < 8; j++) {
      V s[16] = {};
      for (int i = 0; i < c; i += 2) U_ for (int u = 0; u < 16; u++) s[u] = vx3(s[u], AF(y[i][j], _mm512_set1_epi64(m[i][u])), AF(y[i + 1][j], _mm512_set1_epi64(m[i + 1][u])));
      bytes8(s), bytes8(s + 8);
      U_ for (int u = 0; u < 8; u++) o[8 * j + u] = (E){s[u], s[8 + u]};
    }
  }
  // the factors folded by s1 rounds, into T, and the grid for the other rounds on groups
  void second() {
    long g = G >> s1, nodes = k == 17 ? 64 : k == 16 ? 32 : 2;
    int s = kb - s1;
    KV f = folded(0);
    E fv[8];
    alignas(64) u64 m[4][16];
    for (int u = 0; u < 8; u++) fv[u] = kbc(f[u]);
    for (int i = 0; k > 15 && i < 1 << s1 - 3; i++) { u128 c[8]; for (int u = 0; u < 8; u++) c[u] = f[8 * i + 7 - u]; E y = matrices(kload(c)); VS(m[i], y.l), VS(m[i] + 8, y.h); }
    vector<E> o(nodes * g);
    A3 acc3[27] = {};
    for (long p0 = 0; p0 < 2 * np; p0 += nodes) {
      if (k < STORED) for (long i = 0; i < 2 * g; i++) { const E *y = lev[k + 1] + p0 * G + 8 * i; Ac z = A0; U_ for (int u = 0; u < 8; u++) ahead(y + u), mac(&z, y[u], fv[u]); o[i] = kred(z); }
      else if (k < 16)
        for (long p = p0; p < p0 + 2; p++) {
          long bit = p << BITS - k - 1;
          Tab c[8];
          for (int u = 0; u < 8; u++) c[u] = scale(nib[bit / 4], fv[u]);
          for (long i = 0; i < g; i++) {
            Ac z = A0;
            E y = E0;
            U_ for (int u = 0; u < 8; u++) { V w = down(W[(bit >> 6) * G + 8 * i + u], bit & 63); if (k == 14) mac(&z, look(c[u], w), look(nib[bit / 4 + 1], _mm512_srli_epi64(w, 4))); else y = ex(y, look(c[u], w)); }
            o[(p - p0) * g + i] = k == 14 ? kred(z) : y;
          }
        }
      else
        for (long i = 0; i < g; i++) {
          const V *x = W + p0 / nodes * G + (i << s1);
          const u128 *c = &h[p0 / nodes * 64];
          E y[64], z[64];
          fold_bits([&](int u) { return x[u]; }, m, y);
          if (k == 17) for (int j = 0; j < 64; j++) o[j * g + i] = ex(kbc(1), kmul(y[j], kbc(c[j] ^ 1)));
          else {
            fold_bits([&](int u) { return both(x[u]); }, m, z);
            for (int j = 0; j < 64; j += 2) { Ac q = A0; mac(&q, y[j], kbc(c[j] ^ 1)), mac(&q, y[j + 1], kbc(c[j + 1] ^ 1)), mac(&q, z[j], kbc(kmul(c[j] ^ 1, c[j + 1] ^ 1))); o[j / 2 * g + i] = ex(kbc(1), kred(q)); }
          }
        }
      for (long i = 0; i < nodes * g; i++) stream(T + p0 * g + i, o[i]);
      for (long p = 0; s && p < nodes / 2; p++)
        for (long i = 0; i < g >> s; i++) {
          E e = kmul(ej[i], kbc(wp[p0 / 2 + p])), y[8], *A = &o[2 * p * g + (i << s)];
          for (int u = 0; u < 1 << s; u++) y[u] = kmul(A[u], e);
          s == 3 ? products<3>(y, A + g, acc3) : s == 2 ? products<2>(y, A + g, acc3) : products<1>(y, A + g, acc3);
        }
    }
    _mm_sfence();
    for (int p = 0; p < pow3(s); p++) grid.q[p] = kred(acc3[p]);
  }
  // w[i] (h[i] + c)
  KV times_h(KV w, u128 c) { for (long i = 0; i < 1 << BITS; i += 8) kstore(&w[i], kmul(kload(&w[i]), ex(kload(&h[i]), kbc(c)))); return w; }
  // each bit folded over the slots at the point r
  KV bits_at(const u128 *r) {
    KV e = keq_fast(r, L), o(1 << BITS);
    vector<E> m(G);
    for (long g = 0; g < G; g++) m[g] = matrices(kload(&e[8 * g]));
    for (long w = 0; w < words; w++) {
      V s[16] = {};
      for (long g = 0; g < G; g += 2) {
        V i = _mm512_set1_epi64(0x8040201008040201), y = AF(i, across_back(W[w * G + g])), z = AF(i, across_back(W[w * G + g + 1]));
        const u64 *a = (const u64 *)&m[g];
        U_ for (int u = 0; u < 16; u++) s[u] = vx3(s[u], AF(y, _mm512_set1_epi64(a[u])), AF(z, _mm512_set1_epi64(a[16 + u])));
      }
      bytes8(s), bytes8(s + 8), t8(s), t8(s + 8);
      for (int u = 0; u < 8; u++) kstore(&o[64 * w + 8 * u], (E){s[u], s[8 + u]});
    }
    return o;
  }
  // The polynomial V* over GF(2): bit z of word w of slot j has the weight lift(ez[z]) lift(el[w % lo]) lift(eh[w / lo]) prod (1 + j_t + lift(r_t)).
  KV lifted(const KV &ez, const KV &el, const KV &eh, const u128 *r, int nv) {
    Tab tz[16];
    for (int c = 0; c < 16; c++) { u128 v[16] = {}; for (int i = 1; i < 16; i++) v[i] = v[i & i - 1] ^ ez[4 * c + __builtin_ctz(i)]; tz[c] = {kload(v), kload(v + 8)}; }
    long lo = el.size();
    KV P(n * nv);
    auto axpy = [&](u128 *o, const u128 *a, int len, u128 y) { for (int i = 0; i < len; i++) { u128 l, hh; clmul(a[i], y, l, hh); o[i] ^= l; if (i + 1 < nv) o[i + 1] ^= hh; } };
    vector<Ac> acc(G);
    for (long w0 = 0; w0 < words; w0 += lo) {
      std::fill(acc.begin(), acc.end(), A0);
      for (long w = w0; w < w0 + lo && w < words; w++) for (long g = 0; g < G; g++) {
        E y = E0;
        for (int c = 0; c < 16; c++) y = ex(y, look(tz[c], _mm512_srli_epi64(W[w * G + g], 4 * c)));
        mac(&acc[g], y, kbc(el[w - w0]));
      }
      for (long g = 0; g < G; g++) {
        Ac c = acc[g];
        V m0 = vx3(c.m0, c.l0, c.h0), m1 = vx3(c.m1, c.l1, c.h1);
        E l = {UL(c.l0, c.l1), vx(UH(c.l0, c.l1), UL(m0, m1))}, hh = {vx(UL(c.h0, c.h1), UH(m0, m1)), UH(c.h0, c.h1)};
        for (int i = 0; i < 8; i++) { u128 q[2] = {kget(l, i), kget(hh, i)}; axpy(&P[(8 * g + i) * nv], q, 2, eh[w0 / lo]); }
      }
    }
    KV d(nv);
    for (int u = L; u--;) for (long i = 0; i < 1l << u; i++) {
      u128 *p = &P[2 * i * nv];
      for (int j = 0; j < nv; j++) d[j] = p[j] ^ p[nv + j], P[i * nv + j] = p[j];
      axpy(&P[i * nv], &d[0], nv, r[u]);
    }
    P.resize(nv);
    return P;
  }
