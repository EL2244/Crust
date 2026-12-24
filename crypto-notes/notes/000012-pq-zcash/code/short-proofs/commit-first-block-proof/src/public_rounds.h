// public_rounds.h: the public rounds; anyone can run them from the wire. B[s] = claim weights of the rows at x_s (8
// rows an E), m[s] = {de y'}/(s+ze); zs != 0: symbol 4 of each column is solved from z(x_s)
// An element in split form with a third vector m = l ^ h, so that each product needs three carry-less
// multiplications (Karatsuba). e3 builds it; w3 adds a product of two E3 into an A3 accumulator.
struct E3 {
  V l, h, m;
};
AI E3 e3(E a) { return {a.l, a.h, a.l ^ a.h}; }
AI void w3(A3 &c, const E3 &a, const E3 &b) {
  c.l = vx3(c.l, CL(a.l, b.l, 0), CL(a.l, b.l, 0x11));
  c.h = vx3(c.h, CL(a.h, b.h, 0), CL(a.h, b.h, 0x11));
  c.m = vx3(c.m, CL(a.m, b.m, 0), CL(a.m, b.m, 0x11));
}
// Sums the halves of four accumulator vectors so that their lane sums land side by side in one vector.
AI V s4(V a, V b, V c, V d) {
  V t = _mm512_shuffle_i64x2(a, b, 0x44) ^ _mm512_shuffle_i64x2(a, b, 0xee),
    u = _mm512_shuffle_i64x2(c, d, 0x44) ^ _mm512_shuffle_i64x2(c, d, 0xee);
  return _mm512_shuffle_i64x2(t, u, 0x88) ^ _mm512_shuffle_i64x2(t, u, 0xdd);
}
// Reduces four A3 accumulators, each summed over its lanes, to one vector holding four elements of K.
AI V r4(A3 *a) {
  V l = s4(a[0].l, a[1].l, a[2].l, a[3].l), h = s4(a[0].h, a[1].h, a[2].h, a[3].h);
  return rd(l, h, vx3(l, h, s4(a[0].m, a[1].m, a[2].m, a[3].m)));
}
// Permutes the eight lanes of a, so that lane i receives lane i ^ k.
AI E esw(E a, int k) {
  V i = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) ^ _mm512_set1_epi64(k);
  return {_mm512_permutexvar_epi64(i, a.l), _mm512_permutexvar_epi64(i, a.h)};
}
// Inverts each of the eight lanes of a with a single inversion, using the products of the other seven lanes.
static E ei8(E a) {
  E b = esw(a, 1), p = em(a, b), c = esw(p, 2), q = em(p, c), d = esw(q, 4);
  q = em(q, d);
  return em(em(b, c), em(d, eb(fqi(eg(&q, 0)))));
}
// Batch inversion of n vectors a[0..n), lane by lane, by prefix products and one call of ei8.
static void ein(E *a, int n) {
  E p[40], t = a[0];
  for (int i = 1; i < n; i++) p[i] = t, t = em(t, a[i]);
  t = ei8(t);
  for (int i = n; --i;) {
    E u = a[i];
    a[i] = em(t, p[i]);
    t = em(t, u);
  }
  a[0] = t;
}
// Loads eight elements of K from p into split form (low and high 64-bit halves).
AI E f2e(const F *p) {
  V i = _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14);
  return {_mm512_permutex2var_epi64(VL(p), i, VL(p + 4)), _mm512_permutex2var_epi64(VL(p), i + 1, VL(p + 4))};
}
// SM_: bit matrices, built from the basis BS, that turn a column's packed words into eight elements of K.
static V SM_[8];
// One-time setup of the permutation constants, the Frobenius tables of fq and the matrices SM_.
static void hp_init() {
  u8 b[64];
  for (int i = 0; i < 64; i++) b[i] = i % 8 * 8 + i / 8;
  PM = VL(b);
  IDR = _mm512_set1_epi64(0x0102040810204080);
  for (int i = 0; i < 64; i++) b[i] = 16 * (7 - i % 8) + i / 8;
  PXL = VL(b);
  PXH = _mm512_add_epi8(PXL, _mm512_set1_epi8(8));
  fq_init();
  for (int u = 0; u < 4; u++) m8((F *)BS + 8 * u, SM_ + u, SM_ + 4 + u);
}
// hz_: values that a test build (cheat / 2 == 6) puts in place of the projected quotient m[s].
// GM_: the challenge rho of step 4, which joins the q tests of agreement into one claim.
static F hz_[32], GM_;
// Public rounds of the opening at the q positions. col[s] is the opened column at x_s = xs[s], sw holds pairs
// (xi_j, a_j) of the samples, gm the projection gamma_j, yj the answers y (one table only), and B the claim weights.
// Returns 0 if a refused challenge or a zero weight occurs; PT, QT receive the last small tables of the fold.
static int helpE(u64 (*col)[520], const u32 *xs, const F *sw, const F *gm, const F *yj, E (*B)[128], F *m, const F *zs,
                 F *PT, F *QT) {
  // nb: vectors of eight samples, padded with gamma 0; na: groups of eight rows in a column.
  int n4 = 1 << 2 * nh, in = tq + 3 & ~3, nb = (rho + 15) / 16 * 2, na = MW / 4, dm = 4 >> dm2();
  static E A[32][128], xi[192], a[192], z[192], t[32];
  static E3 *U = (E3 *)aligned_alloc(64, 192 * tq * nb), Z[4][192];
  static F c[32][256];
  F X[32];
  // Spread the samples' points xi_j, bases a_j, gamma_j and answers y_j into vectors of eight.
  for (int j = 0; j < 8 * nb; j++) {
    int k = j < rho ? j : 0;
    ep(xi + j / 8, j % 8, sw[2 * k]);
    ep(a + j / 8, j % 8, sw[2 * k + 1]);
    ep(z + j / 8, j % 8, j < rho ? gm[j] : F0);
    if (OT) ep(A[0] + j / 8, j % 8, yj[k]);
  }
  // Batch-invert x_s + xi_j for every position and sample; U holds 1/(x_s + xi_j).
  for (int s = 0; s < tq; s++) t[s] = ex(xi[0], eb(X[s] = om(xs[s])));
  for (int b = 1; b < nb; b++)
    for (int s = 0; s < tq; s++) *(E *)(U + s * nb + b) = t[s], t[s] = em(t[s], ex(xi[b], eb(X[s])));
  ein(t, tq);
  for (int b = nb; --b;)
    for (int s = 0; s < tq; s++)
      U[s * nb + b] = e3(em(t[s], *(E *)(U + s * nb + b))), t[s] = em(t[s], ex(xi[b], eb(X[s])));
  // r0: the symbol of each column that is solved from z(x_s) when zs is given.
  int r0 = 4;
  // The terms in y: m[s] gains sum_j gamma_j y_j / (x_s + xi_j); X[s] keeps the pair products for Winograd's trick.
  for (int b = 0; b < nb * OT; b++) Z[0][b] = e3(em(z[b], A[0][b]));
  for (int s = 0; s < tq; s++) {
    E3 *u = U + s * nb;
    u[0] = e3(t[s]);
    A3 q = {}, p = {};
    for (int b = 0; b < nb * OT; b++) w3(p, u[b], Z[0][b]);
    m[s] ^= rd3(p);
    for (int b = 0; b < nb; b += 2) w3(q, u[b], u[b + 1]);
    X[s] = rd3(q);
  }
  // Quotient weights c[s][g] for each exponent g, four exponents at a time, with z_j = gamma_j a_j^g.
  for (int g = 0; g < n4 / 16 * dm; g += 4) {
    A3 e[4] = {};
    for (int k = 0; k < 4; k++)
      for (int b = 0; b < nb; b++) {
        Z[k][b] = e3(z[b]);
        z[b] = em(z[b], a[b]);
        if (b & 1) w3(e[k], Z[k][b - 1], Z[k][b]);
      }
    V y = r4(e); // c = (1/(x+xi)) (gam a^g) with half the products (Winograd's pairs)
    for (int s = 0; s < tq; s++) {
      A3 p[4] = {};
      for (int b = 0; b < nb; b += 2) {
        E3 u = U[s * nb + b], w = U[s * nb + b + 1];
        U_ for (int k = 0; k < 4; k++) {
          E3 *q = Z[k] + b;
          w3(p[k], {u.l ^ q[1].l, u.h ^ q[1].h, u.m ^ q[1].m}, {w.l ^ q->l, w.h ^ q->h, w.m ^ q->m});
        }
      }
      VS(c[s] + g, vx3(r4(p), y, bc(X[s])));
    }
  }
  // Per position: the four rows that share an exponent get c times KA[0..3]; these weights are added to B,
  // and m[s] gains B applied to the column's elements, read through SM_.
  V ka = _mm512_setr_epi64(KA[0], KA[1], KA[2], KA[3], KA[0], KA[1], KA[2], KA[3]),
    i0 = _mm512_setr_epi64(0, 0, 0, 0, 2, 2, 2, 2);
  for (int s = 0; s < 32; s++) {
    F u = F1;
    if (s < tq) {
      A3 p = {};
      for (int o = 0; o < n4 / 32 * dm; o++) {
        V x = _mm512_castsi256_si512(*(__m256i_u *)(c[s] + 2 * o)), l = _mm512_permutexvar_epi64(i0, x),
          h = _mm512_permutexvar_epi64(i0 + 1, x), d = CL(l, ka, 0), e = CL(l, ka, 0x11), f = CL(h, ka, 0),
          g = CL(h, ka, 0x11), k = UH(f, g);
        E r = {vx3(UL(d, e), k, vx3(_mm512_slli_epi64(k, 1), _mm512_slli_epi64(k, 2), _mm512_slli_epi64(k, 7))),
               UH(d, e) ^ UL(f, g)};
        if (o < na) {
          V y[4];
          U_ for (int i = 0; i < 4; i++)
            y[i] = _mm512_set1_epi64(col[s][4 * o + i]);
          E q = {PB(vx3(AF(y[0], SM_[0]), AF(y[1], SM_[1]), AF(y[2], SM_[2]) ^ AF(y[3], SM_[3]))),
                 PB(vx3(AF(y[0], SM_[4]), AF(y[1], SM_[5]), AF(y[2], SM_[6]) ^ AF(y[3], SM_[7])))};
          mc3(&p, r = ex(r, B[s][o]), A[s][o] = q);
        }
        B[s][o] = r;
      }
      m[s] ^= rd3(p);
      // The weight on symbol r0 must be nonzero; it is kept in t for the solve below.
      if (OT && fz(u = sv(lm_ap(&CWI, eg(B[s], r0))[0]))) return 0;
      if (cheat / 2 == 6) m[s] ^= hz_[s] ^ sv(lm_ap(&CWI, m[s])[0]);
    }
    ep(t + s / 8, s % 8, u);
  }
  // Solve symbol r0 of each column so that the quotient agrees with z(x_s), and write it into the column.
  if (zs) {
    ein(t, (tq + 7) / 8);
    for (int s = 0; s < tq; s++) {
      F u = fm(eg(t + s / 8, s % 8), zs[s] ^ sv(lm_ap(&CWI, m[s])[0]));
      m[s] ^= fm(eg(B[s], r0), u);
      ep(A[s], r0, u);
      u32 z = lm_ap(&CWI, u)[0];
      for (int i = 0; i < 4; i++) col[s][i] |= u64(z >> 8 * i & 255) << 8 * r0;
    }
  }
  // Absorb the q quotients, ground by gb(tq) bits.
  ST(m, 16 * tq, gb(tq));
  // Draw rho and weight column s by rho^(s+1), which joins the q tests into one inner product.
  {
    F x = GM_ = CI(0), y = x;
    for (int s = 0; s < tq; s++, y = fm(y, x))
      for (int o = 0; o < na; o++) A[s][o] = em(A[s][o], eb(y));
  }
  // Fold the inner product of A (columns) and B (weights) by quarters, a round like H with four parts.
  for (int n = n4 / 4; n; n /= 4) {
    F h[8] = {};
    int k = n / 8;
    // At the last levels the remaining 16 elements per position move to the transposed tables PT and QT.
    if (n == 4) {
      memset(PT, 0, 256 * in);
      memset(QT, 0, 256 * in);
      for (int i = 0; i < 16 * tq; i++)
        PT[i % 16 * in + i / 16] = eg(B[i / 16] + i / 8 % 2, i % 8),
                             QT[i % 16 * in + i / 16] = eg(A[i / 16] + i / 8 % 2, i % 8);
    }
    // The six cross sums <A_e, B_d>, e != d, grouped by e - d.
    if (k) {
      A3 p[8] = {};
      for (int s = 0; s < tq; s++)
        for (int o = 0; o < k; o++) {
          E3 b[4];
          U_ for (int d = 0; d < 4; d++)
            b[d] = e3(d < dm ? B[s][d * k + o] : E0);
          U_ for (int e = 0; e < 4; e++)
            if (e * k + o < na) {
              E3 q = e3(A[s][e * k + o]);
              U_ for (int d = 0; d < 4; d++)
                if (d != e) w3(p[3 + e - d - (e > d)], q, b[d]);
            }
        }
      VS(h, r4(p));
      VS(h + 4, r4(p + 4));
    } else
      for (int d = 0; d < 16; d++)
        if (d % 5) h[3 + d % 4 - d / 4 - (d % 4 > d / 4)] ^= fdot(PT + d / 4 * n * in, QT + d % 4 * n * in, n * in);
    // Absorb the cross sums with gb(6) ground bits, and draw x, which must be nonzero.
    ST(h, 96, gb(6));
    F x = CI(0), y = fqi(x), u[4] = {x, x}, w[4] = {y, y};
    if (fz(x)) return 0;
    if (n < 2) break;
    for (int d = 2; d < 4; d++) u[d] = fm(u[d - 1], x), w[d] = fm(w[d - 1], y);
    // New vectors: A = sum_d x^d A_d and B = sum_d x^-d B_d.
    if (!k)
      for (int d = 1; d < 4; d++) axpy(QT, u[d], QT + d * n * in, n * in), axpy(PT, w[d], PT + d * n * in, n * in);
    for (int s = 0; s < tq; s++)
      for (int o = 0; o < k; o++) {
        Ac p = A0, q = A0;
        for (int d = 1; d < dm; d++) mac(&p, B[s][d * k + o], eb(w[d]));
        B[s][o] = ex(B[s][o], red(p));
        if (k + o < na) {
          for (int d = 1; d < 4 && d * k + o < na; d++) mac(&q, A[s][d * k + o], eb(u[d]));
          A[s][o] = ex(A[s][o], red(q));
        }
      }
    na = std::min(na, k);
    dm = 4;
  }
  return 1;
}
// Norm of a from K = GF(2^128) down to F = GF(2^32).
static F nrm(F a) {
  a = fm(a, fqn(a, 64));
  return fm(a, fqn(a, 32));
}
// Inverts the element of the residue claim's ring given by d, where ze is zeta, by a product tree.
// Returns 0 if it is not a unit, as V refuses.
static int rinv(F *d, F ze) {
  F t[8][256];
  memcpy(t[mb], d, 32 * MU);
  auto rd_ = [&](F *a, int b) {
    ifft(a, b + 1, 0);
    for (int i = 0; i < 1 << b; i++) a[i] ^= fm(ze, a[i + (1 << b)]), a[i + (1 << b)] = F0;
  };
  // Up the tree: products of pairs, reduced at each level with ze.
  for (int b = mb; b--;) {
    for (int i = 0; i < 2 << b; i++) t[b][i] = fm(t[b + 1][2 * i], t[b + 1][2 * i + 1]);
    rd_(t[b], b);
    fft(t[b], b + 1, 0);
  }
  if (fz(t[0][0])) return 0;
  d[0] = d[1] =
      fqi(t[0][0]); // d: values of de on 2 mu points -> 1/de on the basis X*_c, by norms; written to the record
  // Down the tree: multiply the inverse by the sibling products.
  for (int b = 1; b <= mb; b++) {
    for (int i = 2 << b; i--;) d[i] = fm(d[i / 2], t[b][i ^ 1]);
    rd_(d, b);
    if (b < mb) fft(d, b + 1, 0);
  }
  // Change of basis on the result, by butterflies, before it is written to the record.
  for (int b = 1; b < MU; b *= 2)
    for (int i = 0; i < MU; i++)
      if (!(i & b)) {
        F u = d[i + b];
        d[i + b] ^= d[i];
        d[i] = u;
      }
  memcpy(wp, d, 16 * MU);
  wp += 16 * MU;
  return 1;
}
// Wrapper of helpE: loads the claim weights CC of each position into split form, after the one-time setup.
static int helper(u64 (*col)[520], const u32 *xs, const F *sw, const F *gm, const F *yj, F (*CC)[1024], F *m,
                  const F *zs, F *PT, F *QT) {
  static E B[32][128];
  static int f;
  if (!f++) hp_init();
  for (int s = 0; s < tq; s++)
    for (int o = 0; o < MW / 4; o++) B[s][o] = f2e(CC[s] + 8 * o);
  return helpE(col, xs, sw, gm, yj, B, m, zs, PT, QT);
}
