// Step 7: from the coded bits to the rows. Part of LinkProver.
// o[z] = sum of w[k] over the segments k of row whose bit z is set; segments of nb bytes, st bytes apart
static void weigh_bits(E8 *o, const u8 *row, int nb, int st, int n, const F *w) {
  FOR(z, nb) {
    V l = ZV, h = ZV;
    FOR(k, n) {
      __mmask8 m = row[k * st + z];
      l = _mm512_mask_xor_epi64(l, m, l, _mm512_set1_epi64(w[k][0])), h = _mm512_mask_xor_epi64(h, m, h, _mm512_set1_epi64(w[k][1]));
    }
    o[z] = {l, h};
  }
}
struct Flat { // a table that is read at any offset
  std::vector<u64> l, h;
  Flat(const F *e, int n, int z) : l(z), h(z) { FOR(i, z) l[i] = e[i % n][0], h[i] = e[i % n][1]; }
  E8 at(long i) const { return {VL(&l[i]), VL(&h[i])}; }
};
// rounds on the low nl bits of z', for rows of weights and values made by fill(i, om, x); leaves om and x over i in A, B
template <class G> void low_rounds(F *v, int nl, Pt &yz, E8 *A, E8 *B, G fill) {
  E8 *om = tab(a + nl), *x = tab(a + nl);
#pragma omp parallel
  {
    E8 p[8][64], q[8][64];
#pragma omp for schedule(dynamic, 8)
    FOR(g, 1L << (a - 3)) {
      FOR(h, 8) fill(8 * g + h, p[h], q[h]);
      FOR(z, 1 << nl) FOR(h, 8) e8put(om + (z << (a - 3)) + g, h, e8get(p[h], z)), e8put(x + (z << (a - 3)) + g, h, e8get(q[h], z));
    }
  }
  Pt y(a + nl);
  rounds(t, v, om, x, a + nl, nl, 0, y.data());
  FOR(i, nl) yz[i] = y[a + i];
  memcpy(A, om, 16L << a), memcpy(B, x, 16L << a);
  untab(om, a + nl), untab(x, a + nl);
}
void sparse_rounds(F *v, const u8 *T, const Pt &sg, const Pt &z, const Pt &pw_, Pt &yz, E8 *A, E8 *B) {
  const u32 *pos;
  const u8 *ex;
  lb_code(&pos, &ex);
  std::vector<F> es(8L << a), by(8L << a), ew(1 << Y.lp);
  F ez[256] = {};
  geq(sg.data(), a + 3, es.data(), F1), geq(z.data(), 7, ez, F1), geq(pw_.data(), Y.lp, ew.data(), F1);
  FOR(q, 8L << a) by[(q >> a << a) + pos[q]] = pos[q] < Y.s.R ? es[q] : F0;
  Flat E(ez, 256, 520);
  FOR(i, 1L << a) {
    F s = F0;
    FOR(b, 8) s ^= by[(b << a) + i];
    e8put(A, (1L << a) + i, s);
  }
  low_rounds(v, 8, yz, A, B, [&](long i, E8 *om, E8 *x) {
    weigh_bits(x, T + (i << (Y.b + 4)), 16, 16, 1 << Y.lp, ew.data());
    FOR(k, 16) x[16 + k] = e8x(x[k], e8b(F1));
    FOR(k, 32) {
      A8 s = {};
      FOR(b, 8) s = a8x(s, e8p(E.at(8 * k + ex[(b << a) + i]), e8b(by[(b << a) + i])));
      om[k] = g8r(s);
    }
  });
}
// The exact code: z = z' + i j. The top six bits of z' go first, on sums U[s] over the rows that shift them by s.
void exact_rounds(F *v, const u8 *T, const Pt &ro, const Pt &z, const Pt &pw_, const Pt &pj, Pt &yz, E8 *A, E8 *B) {
  int G = 1 << Y.lj, per = 1 << Y.lp;
  std::vector<F> er(1L << a);
  F el[512], eh[64] = {}, ew[32], oj[32], pre[513] = {};
  geq(ro.data(), a, er.data(), F1), geq(z.data(), 9, el, F1), geq(z.data() + 9, 5, eh, F1);
  geq(pw_.data(), Y.lp, ew, F1), geq(pj.data(), Y.lj, oj, F1);
  FOR(i, 512) pre[i + 1] = pre[i] ^ el[i];
  FOR(i, Y.s.R) e8put(A, (1L << a) + i, er[i]);
  Flat E(el, 512, 1032);
  E8 *U = tab(12), *H = tab(12);
#pragma omp parallel
  {
    E8 *x = (E8 *)aligned_alloc(64, 16 << 14);
    std::vector<F> u(4096);
#pragma omp for schedule(dynamic, 16)
    FOR(i, 1L << a) {
      if (i < held()) weigh_bits(x, T + (i << (Y.b + 4)), 2048, 2048, per, ew);
      FOR(j, G) {
        int sl = i * j & 511, sh = i * j >> 9 & 63, cut = 512 - sl; // z' >= cut carries
        F w = gm(er[i], oj[j]), k0 = gm(w, pre[512] ^ pre[sl]), k1 = gm(w, pre[sl]);
        FOR(h, 32) {
          F c0 = F0, c1 = F0;
          if (i < held()) {
            A8 s0 = {}, s1 = {};
            int m = cut / 8;
            FOR(k, m) s0 = a8x(s0, e8p(x[64 * h + k], E.at(8 * k + sl)));
            if (m < 64) {
              __mmask8 lo = (1 << cut % 8) - 1;
              E8 e = E.at(8 * m + sl), y = x[64 * h + m];
              s0 = a8x(s0, e8p(y, {_mm512_maskz_mov_epi64(lo, e.l), _mm512_maskz_mov_epi64(lo, e.h)}));
              s1 = e8p(y, {_mm512_maskz_mov_epi64(~lo, e.l), _mm512_maskz_mov_epi64(~lo, e.h)});
            }
            for (int k = m + 1; k < 64; k++) s1 = a8x(s1, e8p(x[64 * h + k], E.at(8 * k + sl)));
            c0 = gm(w, e8sum(g8r(s0))), c1 = gm(w, e8sum(g8r(s1)));
          }
          F *p = &u[64 * sh + h], *q = &u[64 * ((sh + 1) & 63) + h];
          p[0] ^= c0, p[32] ^= c0 ^ k0, q[0] ^= c1, q[32] ^= c1 ^ k1;
        }
      }
    }
#pragma omp critical
    FOR(i, 4096) e8put(U, i, e8get(U, i) ^ u[i]);
    free(x);
  }
  FOR(i, 4096) e8put(H, i, eh[(i / 64 + i) & 63]);
  for (int m = 6; m; m--) yz[8 + m] = round_rows(t, v, H, U, 6, 64, m, 0, 0);
  F ey[64], w[1024], one = F0, hs[65];
  geq(&yz[9], 6, ey, F1);
  FOR(h, 32) {
    one ^= ey[32 + h];
    FOR(k, per) w[32 * k + h] = gm(ew[k], ey[h] ^ ey[32 + h]);
  }
  FOR(s, 65) hs[s] = e8get(H, 64 * (s & 63));
  low_rounds(v, 9, yz, A, B, [&](long i, E8 *om, E8 *x) {
    if (i < held()) weigh_bits(x, T + (i << (Y.b + 4)), 64, 64, 32 * per, w);
    FOR(k, 64) x[k] = i < held() ? e8x(x[k], e8b(one)) : e8b(one);
    F c[32][2];
    FOR(j, G) FOR(h, 2) c[j][h] = gm(gm(er[i], oj[j]), hs[(i * j >> 9 & 63) + h]);
    FOR(k, 64) {
      A8 s = {};
      FOR(j, G) {
        int sl = i * j & 511, d = 512 - sl - 8 * k;
        __mmask8 lo = d >= 8 ? 255 : d <= 0 ? 0 : (1 << d) - 1;
        E8 p = e8b(c[j][0]), q = e8b(c[j][1]);
        s = a8x(s, e8p(E.at(8 * k + sl), {_mm512_mask_mov_epi64(q.l, lo, p.l), _mm512_mask_mov_epi64(q.h, lo, p.h)}));
      }
      om[k] = g8r(s);
    }
  });
  untab(U, 12), untab(H, 12);
}
