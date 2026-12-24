// What follows from the challenges alone, and the wallet's part of checking a link.
#pragma once
struct BitMap { // a linear map on 128 bits, by bytes
  F t[16][256];
  BitMap(const F *c) {
    FOR(b, 16) {
      t[b][0] = F0;
      FOR(k, 8) FOR(i, 1 << k) t[b][(1 << k) + i] = t[b][i] ^ c[8 * b + k];
    }
  }
  F operator()(u128 x) const {
    F r = F0;
    FOR(b, 16) r ^= t[b][(x >> 8 * b) & 255];
    return r;
  }
};
// sum_i a[i] z[g i mod 4096] modulo P, reduced once
static u128 pdot(const u128 *a, const u128 *z, int g) {
  u128 s[4] = {}; // sums of 64-bit limbs
  FOR(i, 2048) {
    u128 b = z[i * g & 4095], l = (u128)(u64)a[i] * (u64)b, m = (u128)(u64)a[i] * (u64)(b >> 64) + (a[i] >> 64) * (u64)b,
         h = (a[i] >> 64) * (u64)(b >> 64);
    s[0] += (u64)l, s[1] += (l >> 64) + (u64)m, s[2] += (m >> 64) + (u64)h, s[3] += h >> 64;
  }
  return padd(padd(s[0], pshl(s[1], 64)), padd(pshl(s[2], 1), pshl(s[3], 65)));
}
struct Public {
  enum { n = 2048 };
  u128 zeta, eta[3], xi, Z[2 * n], Th[2 * n], C[1024], phi, phib, phi5, xj[n / 2];
  F x[n / 2], y[n], E[512];
  int P5[n / 2];
  u128 at(const int64_t *a, int g = 1) {
    u128 x[n];
    FOR(i, n) x[i] = pint(a[i]);
    return pdot(x, Z, g);
  }
  u128 mask(int e) {
    int64_t a[n];
    lb_mask(e, a);
    return at(a);
  }
  void first(const u32 *seed, F ze, F e1, F e2) {
    zeta = pred(fu(ze)), eta[0] = 1, eta[1] = pred(fu(e1)), eta[2] = pred(fu(e2));
    Z[0] = 1, P5[0] = 1;
    FOR(i, n - 1) Z[i + 1] = pmul(Z[i], zeta);
    FOR(i, n) Z[n + i] = pneg(Z[i]), y[i] = gexp(Z[i]);
    FOR(j, n / 2 - 1) P5[j + 1] = P5[j] * 5 % (2 * n);
    static int64_t f[3 * n];
    lb_phi(seed, f);
    phi = phib = phi5 = 0;
    FOR(t, 3) phi = padd(phi, pmul(eta[t], at(f + t * n))), phib = padd(phib, pmul(eta[t], at(f + t * n, 2 * n - 1))),
              phi5 = padd(phi5, pmul(eta[t], at(f + t * n, 5)));
    u128 zn = padd(pmul(Z[n - 1], zeta), 1), q = LINK_Q;
    memset(C, 0, sizeof C);
    FOR(g, 2) {
      u128 la = mask(6 + g), mu = mask(8 + g);
      FOR(l, 3) {
        int w = W_DIGIT[l], s = SM_S + 3 * g + l, gw = 19 + 17 * g + w;
        C[s] = pneg(pshl(phi, gw)), C[128 + SM_B + 3 * g + l] = pshl(la, w), C[128 + s] = pneg(pshl(1, gw));
        C[256 + s] = pshl(mu, w), C[384 + s] = pshl(1, gw);
      }
    }
    FOR(l, 3) C[SM_RS + l] = C[SM_RA + l] = pneg(pshl(phi, W_REST[l])), C[SM_RB + l] = pneg(pshl(phib, W_REST[l])),
              C[128 + SM_RS + l] = pneg(pshl(1, W_REST[l]));
    C[384 + SM_REM] = pneg(1 << 14);
    FOR(l, 14) {
      if (l < 7) C[128 + SM_QQ + l] = pneg(pshl(q, 8 * l));
      C[128 + SM_QX + l] = pneg(pshl(zn, 8 * l));
      FOR(t, 3) FOR(s, 4) {
        u128 *c = C + 512 + 128 * s + 32 * t, a = pshl(pmul(eta[t], q), 8 * l), b = pshl(pmul(eta[t], zn), 8 * l);
        if (l < 7) c[l] = s ? pshl(eta[t], 8 * l) : 0, c[8 + l] = s ? a : pneg(a);
        c[16 + l] = s ? b : pneg(b);
      }
    }
    // weights of the trees for psi^(+-w): index (sign, l, t, u2, u1, u0)
    FOR(i, 512) {
      int sg = i & 1, l = i >> 1 & 7, t = i >> 4 & 3, u = (i >> 8) | (i >> 6 & 2) | (i >> 4 & 4);
      u128 e = t < 3 && l < 7 ? pshl(eta[t], 8 * l + u) : 0;
      E[i] = gexp(sg ^ (u == 7) ? pneg(e) : e);
    }
  }
  bool second(F x_) {
    xi = pred(fu(x_));
    u128 h = ppow(xi, n / 2);
    if (h == 1) return false;
    xj[0] = ppow(psub(1, h), P127 - 2);
    FOR(j, n / 2 - 1) xj[j + 1] = pmul(xj[j], xi);
    FOR(j, n / 2) x[j] = gexp(xj[j]);
    // Theta_i = Z(i) + xi Theta_5i: once around each cycle of i -> 5 i, then back along it
    std::vector<char> seen(2 * n);
    FOR(i, 2 * n)
      if (!seen[i]) {
        std::vector<int> c{(int)i};
        while (c.back() * 5 % (2 * n) != i) c.push_back(c.back() * 5 % (2 * n));
        u128 s = 0, p = ppow(xi, c.size());
        for (long k = c.size(); k--;) s = padd(Z[c[k]], pmul(xi, s));
        s = pmul(s, ppow(psub(1, p), P127 - 2));
        for (long k = c.size(); k--;) Th[c[k]] = s = padd(Z[c[k]], pmul(xi, s)), seen[c[k]] = 1;
      }
    return true;
  }
  u128 signed_row(int k, long i) { // tables 0 to 3
    const u128 *t = k & 2 ? Z : Th;
    return t[k & 1 ? (2 * n - i) % (2 * n) : i];
  }
  // The public table, in 11 + 7 + 3 variables: bits of Theta(i), Theta(-i), Z(i), Z(-i); x_j^(2^b); y_i^(2^u); E; bits of C.
  E8 *table() {
    E8 *o = tab(21);
#pragma omp parallel for
    FOR(i, n) {
      FOR(k, 4) FOR(j, 127) e8put(o, k << 18 | j << 11 | i, uf(signed_row(k, i) >> j & 1));
      F a = y[i];
      FOR(u, 8) e8put(o, 5 << 18 | (u >> 2 | (u & 2) | (u & 1) << 2) << 11 | i, a), a = gs(a);
      if (i < 512) e8put(o, 6 << 18 | i, E[i]);
      if (i >= n / 2) continue;
      a = x[i];
      FOR(j, 128) e8put(o, 4 << 18 | j << 11 | i, a), a = gs(a), e8put(o, 7 << 18 | j << 11 | i, uf(j < 127 && C[i] >> j & 1));
    }
    return o;
  }
  F table_at(const F *p) {
    static F e[n], f[128], g[8], c[128], s[8];
    geq(p, 11, e, F1), geq(p + 11, 7, f, F1), geq(p + 18, 3, g, F1);
    BitMap B(f);
    FOR(i, 127) {
      F a = uf((u128)1 << i);
      c[i] = F0;
      FOR(j, 128) c[i] ^= gm(f[j], a), a = gs(a);
    }
    BitMap X(c);
    FOR(k, 8) s[k] = F0;
    FOR(i, n) {
      FOR(k, 4) s[k] ^= gm(e[i], B(signed_row(k, i)));
      F a = y[i], u_ = F0;
      FOR(u, 8) u_ ^= gm(f[u >> 2 | (u & 2) | (u & 1) << 2], a), a = gs(a);
      s[5] ^= gm(e[i], u_);
      if (i < 512) s[6] ^= gm(e[i], gm(f[0], E[i]));
      if (i < n / 2) s[4] ^= gm(e[i], X(fu(x[i]))), s[7] ^= gm(e[i], B(C[i]));
    }
    F r = F0;
    FOR(k, 8) r ^= gm(g[k], s[k]);
    return r;
  }
  // psi to both sides of (a), to the hints, and the constant of the limbs' trees
  void tops(const Layout &L, const u32 *hint, F *o) {
    FOR(e, L.ne) {
      u128 a = pmul(mask(e < 8 ? e : e + 2), phi);
      if (e < 8 && e != 5) a = psub(a, e < 5 ? pshl(phi5, 13 + 8 * e) : pshl(phib, 19 + 17 * (e - 6)));
      *o++ = gexp(a);
    }
    int64_t h[n];
    FOR(g, L.groups) {
      FOR(i, n) h[i] = ((int64_t)hint[g * n + i] << 22) + HINT_OFFSET;
      *o++ = gexp(at(h));
    }
    u128 s = 0;
    FOR(i, n) s = padd(s, Z[i]);
    *o = gexp(pshl(s, 7));
  }
};
// the two forms in the sparse code: position, row, z and z' are the points
static void code_forms(const Layout &L, const F *p, F *o) {
  const u32 *pos;
  const u8 *pw_;
  lb_code(&pos, &pw_);
  int a = L.a;
  std::vector<F> lo(1024), hi(1L << (a - 7)), er(1L << a), sl(256), sh(256);
  F ez[256] = {}, ey[256], s[256];
  geq(p, 10, lo.data(), F1), geq(p + 10, a - 7, hi.data(), F1), geq(p + a + 3, a, er.data(), F1), geq(p + 2 * a + 3, 7, ez, F1), geq(p + 2 * a + 10, 8, ey, F1);
  for (long i = L.s.R; i < 1L << a; i++) er[i] = F0;
  FOR(g, 1L << a) { // eight positions at a time; the products are reduced once
    const u32 *q = pos + 8 * g;
    F x[8];
    FOR(k, 8) x[k] = er[q[k]];
    A8 c = e8p(g8m(e8load(&lo[8 * g & 1023]), e8b(hi[g >> 7])), e8load(x));
    A8WORDS
    u64 y[4][8];
    VS(y[0], w0), VS(y[1], w1), VS(y[2], w2), VS(y[3], w3);
    FOR(k, 8) {
      int e = pw_[(g >> (a - 3) << a) + q[k]];
      sl[e] ^= _mm_set_epi64x(y[1][k], y[0][k]), sh[e] ^= _mm_set_epi64x(y[3][k], y[2][k]);
    }
  }
  FOR(e, 256) s[e] = gred(sl[e], sh[e]);
  o[0] = o[1] = F0;
  FOR(e, 256) {
    F c = F0;
    FOR(z, 256) c ^= gm(ey[z], ez[(z + e) & 255]);
    o[0] ^= s[e], o[1] ^= gm(s[e], c);
  }
}
// From the challenge words, the values that the link's verifier took as given. lb_open must hold the slice.
static bool wallet_values(const Layout &L, const u32 *hint, const F *pt, F *o) {
  static Public P;
  FOR(i, 2048 * L.groups) if (hint[i] >> 31) return false;
  P.first((const u32 *)pt, pt[2], pt[3], pt[4]);
  if (!P.second(pt[5])) return false;
  P.tops(L, hint, o);
  o += L.ne + L.groups + 1;
  *o++ = P.table_at(pt + 6);
  if (L.s.sparse) code_forms(L, pt + 27, o);
  return true;
}
